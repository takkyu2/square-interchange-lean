module

public import Toth.Bundle

/-! The gaps in a frozen wall clock list, in chronological order. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots
namespace Cuts

open Real Function

variable {B F : Finset Edge} {c v : Layer} {t u : Tick}

def preceding (B : Finset Edge) (c : Layer) (x : unitInterval) :=
  (ticks B c).filter fun t => time c t ≤ x

abbrev Gap (B : Finset Edge) (c : Layer) := Fin ((ticks B c).card + 1)

def number (B : Finset Edge) (c : Layer) (x : unitInterval) : Gap B c :=
  ⟨(preceding B c x).card,Nat.lt_succ_of_le (Finset.card_filter_le ..)⟩

def region (B : Finset Edge) (c : Layer) (j : Gap B c) := {x | number B c x = j}

theorem region_meas (B : Finset Edge) (c : Layer) (j : Gap B c) :
    MeasurableSet (region B c j) := by
  have h : Measurable fun x => (preceding B c x).card := by
    have v : Measurable (fun x => ∑ t ∈ ticks B c, if time c t ≤ x then (1:ℕ) else 0) :=
      Finset.measurable_fun_sum _ fun t _ => Measurable.ite measurableSet_Ici
        measurable_const measurable_const
    simpa only [Finset.sum_boole,Nat.cast_id,preceding] using v
  have e : region B c j = {x | (preceding B c x).card = j.val} := by
    ext; simp only [region,Set.mem_ofPred_eq,Fin.ext_iff,number]
  rw [e]
  exact (h.eq_const _).setOf

theorem regions_disjoint (B : Finset Edge) (c : Layer) :
    Pairwise (onFun Disjoint (region B c)) :=
  fun _ _ k => Set.disjoint_left.mpr fun _ e l => k (Eq.trans (Eq.symm e) l)

theorem number_mono (B : Finset Edge) (c : Layer) : Monotone (number B c) := by
  intro x y e
  apply Finset.card_le_card
  intro z hz
  exact Finset.mem_filter.mpr ((Finset.mem_filter.mp hz).imp id fun h => h.trans e)

theorem number_lt {x : unitInterval} (m : t ∈ word B c) (h : x < time c t) :
    number B c x < number B c (time c t) := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    exact Finset.mem_filter.mpr ((Finset.mem_filter.mp hz).imp id fun v => v.trans h.le)
  intro e
  have k : t ∈ ticks B c := by simpa [word] using m
  exact h.not_ge (Finset.mem_filter.mp (e (Finset.mem_filter.mpr ⟨k,le_rfl⟩))).2

theorem number_pos (m : t ∈ word B c) : 0 < number B c (time c t) := by
  have k : t ∈ ticks B c := by simpa [word] using m
  exact Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨k,le_rfl⟩⟩

theorem sole (m : t ∈ word B c) (h : Injective (time c)) :
    portion (region B c (number B c (time c t))) B c = [t] := by
  have z := portion_order h (region B c (number B c (time c t))) B
  have z' := z.imp (S := fun a b => a ≠ b) fun l u => (ne_of_lt l) (congrArg _ u)
  apply (List.perm_ext_iff_of_nodup z' (List.nodup_singleton _)).mpr ?_ |>.eq_of_pairwise
    (fun _ _ _ _ a b => (lt_asymm a b).elim) z (List.pairwise_singleton ..)
  intro u
  rw [portion_mem,List.mem_singleton]
  refine ⟨?_,by rintro rfl;exact ⟨m,rfl⟩⟩
  rintro ⟨a,b⟩
  change number B c (time c u) = number B c (time c t) at b
  apply h
  exact le_antisymm (le_of_not_gt fun v => (number_lt a v).ne b.symm)
    (le_of_not_gt fun v => (number_lt m v).ne b)

theorem start_gap (B : Finset Edge) (c : Layer) : portion (region B c 0) B c = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t m
  obtain ⟨l,z⟩ := portion_mem.mp m
  exact (number_pos l).ne' z

def packet (B F : Finset Edge) (c v : Layer) (j : Gap B c) :=
  portion (region B c j) B c ++ portion (region B c j) F v

def Fixed (B : Finset Edge) (c v : Layer) := ∀ e ∈ B, c e = v e

theorem Fixed.time (h : Fixed B c v) (m : t ∈ word B c) : time c t = time v t := by
  unfold Slots.time
  rw [h _ (mem_word.mp m).1]

theorem Fixed.walls (h : Fixed B c v) (t : Tick) : t ∈ word B v ↔ t ∈ word B c := by
  rw [mem_word,mem_word]
  exact and_congr_right fun b => by rw [h _ b]

theorem in_packet (h : Fixed B c v) {j : Gap B c} (m : t ∈ packet B F c v j) :
    number B c (time v t) = j := by
  rcases List.mem_append.mp m with a|a
  · obtain ⟨e,l⟩ := portion_mem.mp a
    rw [← h.time e]
    exact l
  exact (portion_mem.mp a).2


theorem packet_order (h : Fixed B c v) (a : Injective (time c)) (b : Injective (time v))
    (d : Disjoint B F) (j : Gap B c) :
    (packet B F c v j).Pairwise (fun t u => time v t < time v u) := by
  refine List.pairwise_append.mpr ⟨?_,portion_order b _ _,?_⟩
  · have u := portion_order a (region B c j) B
    exact u.imp_of_mem (fun ht hs l => by
      rw [← h.time (portion_mem.mp ht).1,← h.time (portion_mem.mp hs).1];exact l)
  intro t m u l
  obtain ⟨z,g⟩ := portion_mem.mp m
  obtain ⟨k,e⟩ := portion_mem.mp l
  by_contra! r
  rcases r.eq_or_lt with w|w
  · have f := b w
    subst u
    exact Finset.disjoint_left.mp d (mem_word.mp z).1 (mem_word.mp k).1
  rw [← h.time z] at w
  exact (number_lt z w).ne (Eq.trans e (Eq.symm g))

theorem packet_word (h : Fixed B c v) (a : Injective (time c)) (b : Injective (time v))
    (d : Disjoint B F) :
    (List.finRange _).flatMap (packet B F c v) = word (B ∪ F) v := by
  have e : ((List.finRange _).flatMap (packet B F c v)).Pairwise
      (fun t u => time v t < time v u) := by
    refine List.pairwise_flatMap.mpr ⟨fun j _ => packet_order h a b d j,?_⟩
    have l : (List.finRange ((ticks B c).card+1)).Pairwise (· < ·) :=
      (List.sortedLT_finRange _).pairwise
    apply l.imp
    intro i j k t ht u hu
    by_contra! z
    have o := number_mono B c z
    rw [in_packet h ht,in_packet h hu] at o
    exact k.not_ge o
  have f := (strict_order b (nodup_word (B ∪ F) v)).mp (pairwise_word _ _)
  have g := e.imp (S := fun t u => t ≠ u) fun l u => (ne_of_lt l) (congrArg _ u)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ v w => (lt_asymm v w).elim) e f
  apply (List.perm_ext_iff_of_nodup g (nodup_word _ _)).mpr
  intro t
  rw [List.mem_flatMap]
  have t' : t ∈ word (B ∪ F) v ↔ t ∈ word B c ∨ t ∈ word F v := by
    rw [← h.walls,mem_word,mem_word,mem_word,Finset.mem_union,or_and_right]
  rw [t']
  constructor
  · rintro ⟨j,_,k⟩
    exact (List.mem_append.mp k).imp (fun x => (portion_mem.mp x).1)
      (fun x => (portion_mem.mp x).1)
  rintro (l|l)
  · exact ⟨_,List.mem_finRange _,List.mem_append.mpr (.inl (portion_mem.mpr ⟨l,rfl⟩))⟩
  exact ⟨_,List.mem_finRange _,List.mem_append.mpr (.inr (portion_mem.mpr ⟨l,rfl⟩))⟩


end Cuts
end Slots
end Toth
