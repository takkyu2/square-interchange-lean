module

public import Toth.Contract

/-! First hits on retained time-zero sites, including both cut sites. Only one visit to the exterior is needed to identify a cycle. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit

namespace Cover


open Cycles Trace Trace.Room Excursion

variable {p q : Site → Site} {U V : Set Site} {a b x y : Site}
  {W : Finset Site} {s : ℝ} {ω ξ : Sample}

def Same (U : Set Site) (p q : Site → Site) : Prop :=
  ∀ V ⊆ U, ∀ a ∈ V, ∀ b, Arrival (graph p) V a b ↔ Arrival (graph q) V a b

theorem Same.symm (h : Same U p q) : Same U q p :=
  fun V v x hx y => (h V v x hx y).symm

theorem same {C : Set Site} (h : Changed s W C (base x) (base y) ω ξ)
    (e : Skin s W C ω ξ) (hx : x ∈ W) (hy : y ∈ W) (cx : x ∈ C) (cy : y ∈ C)
    (m : ∀ i, Regular (ω i)) (n : ∀ i, Regular (ξ i))
    (k : ∀ a ∈ U, a ∈ W → a ∈ C) :
    Same U (switched (plane s ω) x y) (plane s ξ) := by
  have px : Room.port s ω W C (base x) := .inl ⟨hx,cx,rfl,rfl⟩
  have py : Room.port s ω W C (base y) := .inl ⟨hy,cy,rfl,rfl⟩
  have j (z) (f : Trace.Dial.free W C z) : Equiv.swap (base x) (base y) z = z :=
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact f.2 ⟨rfl,rfl⟩ cx)
      (by rintro rfl; exact f.2 ⟨rfl,rfl⟩ cy)
  intro V v a ha b
  have w : slot V ⊆ border s ω W C := by
    intro z hz
    by_cases u : z.1 ∈ W
    · exact .inr (.inl ⟨u,k _ (v hz.2) u,hz.1⟩)
    refine .inl ⟨u,?_⟩
    rw [eq_base hz.1]
    simp [Valid,base]
  exact (outside_return (natural_swap x y) m (B := V)).symm.trans
    ((h.transfer e px py j w (r := base a) ⟨⟨rfl,rfl⟩,ha⟩ (base b)).trans
      (outside_return natural_plain n))

theorem Same.period (h : Same U p q) (ha : a ∈ U) (hp : 0 < minimalPeriod p a) :
    0 < minimalPeriod q a := by
  obtain ⟨n,e⟩ : ∃ n, minimalPeriod p a = n+1 := ⟨minimalPeriod p a-1,by omega⟩
  obtain ⟨m,u,_⟩ := iterator.mp ((h {a} (Set.singleton_subset_iff.mpr ha) a rfl a).mp
    (iterator.mpr ⟨n,(period_iff.mp e).2,rfl,(period_iff.mp e).1⟩))
  exact (show IsPeriodicPt q (m+1) a from u).minimalPeriod_pos (by omega)

theorem Same.moves (h : Same U p q) (ha : a ∈ U) (hb : b ∈ U) (hp : b ∈ loop p a) :
    b ∈ loop q a := by
  refine (mem_loop ..).mpr ⟨h.period ha ((mem_loop ..).mp hp).1,?_⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  cases i with
  | zero => exact ⟨0,rfl⟩
  | succ n =>
    have inU : {a,p^[n+1] a} ⊆ U := Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
    have inj := iterate_injOn_Iio_minimalPeriod (f := p) (x := a)
    have e := Finset.mem_range.mp hi
    have t : Arrival (graph p) {a,p^[n+1] a} a (p^[n+1] a) := by
      refine iterator.mpr ⟨n,rfl,by simp,fun j hj => ?_⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
      constructor
      · intro u
        have := inj (x₁ := j+1) (x₂ := 0) (by exact show j+1 < minimalPeriod p a by omega)
          (by exact show 0 < minimalPeriod p a by omega) u
        omega
      intro u
      have := inj (by exact show j+1 < minimalPeriod p a by omega) e u
      omega
    obtain ⟨i,g,_⟩ := iterator.mp ((h _ inU a (by simp) _).mp t)
    exact ⟨_,g⟩

structure Keeps (W : Finset Site) (x y : Site) (p q : Site → Site) : Prop where
  retain : Same {z | z ∉ W ∨ z = x ∨ z = y} (switched p x y) q

theorem Same.card (h : Same U p q) (l : ∀ z ∉ W, z ∈ U) (ha : a ∈ U) :
    minimalPeriod q a ≤ minimalPeriod p a + W.card := by
  have t : loop q a ⊆ loop p a ∪ W := by
    intro b hb
    by_cases k : b ∈ W
    · exact Finset.mem_union.mpr (.inr k)
    exact Finset.mem_union.mpr (.inl (h.symm.moves ha (l b k) hb))
  simpa using (Finset.card_le_card t).trans (Finset.card_union_le ..)


variable {η : Mask} {n m : ℕ}

theorem Same.arc (h : Same U p q) (l : ∀ z, η z = true → z ∈ U) (k : Arc p η a n) :
    ∃ m, Arc q η a m := by
  have e : Arrival (graph p) {z | η z = true} a (p^[n+1] a) :=
    iterator.mpr ⟨n,rfl,k.2,fun j hj => Bool.eq_false_iff.mp (k.1.2 _ hj)⟩
  obtain ⟨m,t,r,_s⟩ := iterator.mp ((h _ (fun z => l z) _ k.1.1 _).mp e)
  exact ⟨m,⟨k.1.1,fun j hj => Bool.eq_false_iff.mpr (_s _ hj)⟩,t.symm ▸ k.2⟩

theorem Same.middle (h : Same U p q) (l : ∀ z, η z = true → z ∈ U)
    (inj : Injective p) (k : Arc p η a n) (k' : Arc q η a m)
    (hb : b ∈ U) (v : b ∈ Marks.middle p a n) : b ∈ Marks.middle q a m := by
  obtain ⟨i,hi,rfl⟩ := mem_middle.mp v
  let V := insert (p^[i+1] a) {z | η z = true}
  have av : a ∈ V := Set.mem_insert_of_mem _ k.1.1
  have t : Arrival (graph p) V a (p^[i+1] a) := by
    refine iterator.mpr ⟨i,rfl,Set.mem_insert ..,fun j hj e => ?_⟩
    rcases Set.mem_insert_iff.mp e with e|e
    · have u := long_distinct inj k.1.long
        (x₁ := j+1) (x₂ := i+1) (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e
      omega
    exact Bool.eq_false_iff.mp (k.1.2 j (by omega)) e
  obtain ⟨r,e,_,w⟩ := iterator.mp
    ((h _ (Set.insert_subset hb (fun z => l z)) a av _).mp t)
  refine mem_middle.mpr ⟨r,?_,e⟩
  rcases lt_trichotomy r m with u|rfl|u
  · exact u
  · exact (Bool.false_ne_true ((k.1.2 _ hi).symm.trans ((congrArg η e).symm.trans k'.2))).elim
  exact (w _ u (Set.mem_insert_of_mem _ k'.2)).elim


end Cover
end Bands
end Marks
end Toth
