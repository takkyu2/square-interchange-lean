module

public import Toth.FixedInsert

/-! Stability of spacing flags under a local time stretch and under redrawing the interior clocks. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Account

open Slots Slots.Cuts MeasureTheory Wiring Records Records.Given
open scoped ENNReal

namespace Renewal

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

open Toth.Change Shell

variable {i j h N m n b d : ℕ} {I J : Set U} {q a a' : ℝ} {E : Finset Edge}
  {R B₀ U₀ X₀ : ℝ} {G : Group} {c : Layer} {S : Set Sample}

variable {y : ℝ} {F : Finset Edge} {M : ℕ → Group} {t : ℕ}


theorem gapped_shrink (z : Gapped F a c) (l : y ≤ a) : Gapped F y c := by
  refine ⟨fun e v => ⟨l.trans (z.1 _ v).1,by linarith [(z.1 _ v).2]⟩,
    fun _ x _ y h => l.trans (z.2 _ x _ y h)⟩

theorem separated_shrink (z : Separated s A ω a) (l : y ≤ a) : Separated s A ω y :=
  fun i g => gapped_shrink (z i g) l

theorem gapped_restrict (z : Gapped F a c) (l : E ⊆ F) : Gapped E a c :=
  ⟨fun _ m => z.1 _ (ticks_sub c l m),
    fun _ m _ n => z.2 _ (ticks_sub c l m) _ (ticks_sub c l n)⟩

theorem gapped_fixed {c' : Layer} (z : Gapped F a c) (l : ∀ e ∈ F, c e = c' e) :
    Gapped F a c' := by
  have h : ticks F c' = ticks F c := by
    ext t; rw [mem_ticks,mem_ticks];exact and_congr_right fun x => by rw [l _ x]
  have k (t) (m : t ∈ ticks F c) : Slots.time c' t = Slots.time c t := by
    rw [Slots.time,Slots.time,l _ (mem_ticks.mp m).1]
  rw [Gapped,h]
  exact ⟨fun t m => by rw [k t m];exact z.1 _ m,
    fun t m u n d => by rw [k t m,k u n];exact z.2 _ m _ n d⟩

theorem stretch_gap (z : Stretch I J q) (r : Knob) (t u : U) :
    |t.val-u.val| ≤ 2*|(z.f r t).val-(z.f r u).val| := by
  rcases le_total t u with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show t.val ≤ u.val from h)),
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
        (show (z.f r t).val ≤ (z.f r u).val from (z.strict r).monotone h))]
    exact z.gap r _ _ h
  rw [abs_of_nonneg (sub_nonneg.mpr (show u.val ≤ t.val from h)),
    abs_of_nonneg (sub_nonneg.mpr (show (z.f r u).val ≤ (z.f r t).val from
      (z.strict r).monotone h))]
  exact z.gap r _ _ h

theorem flag_fixed (z : Stretch I J q) (r : Knob) (y₀ : 0 ≤ y)
    (h : untouched A E J c) (f : Gapped (walls A) (2*y) c) :
    Gapped (walls A) y (changeAt E (clock (z.f r)) c) := by
  rw [Gapped,Change.ticks_eq]
  refine ⟨fun t d => ends z _ E (mem_ticks.mp d).2 (f.1 _ d) y₀,?_⟩
  intro t d u l n
  have w := f.2 _ d _ l n
  rcases h with g|g
  · have k : walls A ⊆ E := (Finset.filter_subset ..).trans g
    rw [z.time_eq r (k (mem_ticks.mp d).1) (mem_ticks.mp d).2,
      z.time_eq r (k (mem_ticks.mp l).1) (mem_ticks.mp l).2]
    linarith [stretch_gap z r (Slots.time c t) (Slots.time c u)]
  have a (v : Tick) (h : v ∈ ticks (walls A) c) :
      Slots.time (changeAt E (clock (z.f r)) c) v = Slots.time c v := by
    by_cases b : v.1 ∈ E
    · rw [z.time_eq r b (mem_ticks.mp h).2]
      exact z.away r _ fun e => Finset.disjoint_left.mp g
        (Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨ticks_sub c (Finset.filter_subset ..) h,e⟩,rfl⟩) b
    simp [Slots.time,changeAt,b]
  rw [a t d,a u l];linarith


def barriers (W : Group) := W.biUnion walls

theorem barriers_mono (l : G ⊆ H) : barriers G ⊆ barriers H := by
  intro e h
  obtain ⟨A,z,r⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨A,l z,r⟩

theorem walls_le (u : A ∈ W) : walls A ⊆ barriers W :=
  fun _ h => Finset.mem_biUnion.mpr ⟨A,u,h⟩

theorem barriers_le (W : Group) : barriers W ⊆ footprint W := by
  intro e h
  obtain ⟨A,z,r⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨A,z,(Finset.mem_filter.mp r).1⟩

theorem core_le (l : H ⊆ W) : H.biUnion core ⊆ footprint W := by
  intro e h
  obtain ⟨A,z,r⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨A,l z,(Finset.mem_filter.mp r).1⟩

theorem core_avoid (u : Separate W) (w : A ∈ W) (l : H ⊆ W) :
    Disjoint (walls A) (H.biUnion core) := by
  refine Finset.disjoint_left.mpr ?_
  intro e h m
  obtain ⟨B,i,b⟩ := Finset.mem_biUnion.mp m
  by_cases g : A = B
  · subst B
    exact (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp h).2
  exact Finset.disjoint_left.mp (misses (u w (l i) g)) (Finset.mem_filter.mp h).1 b

def Flags (s : ℝ) (W : Group) (a : ℝ) (ω : Sample) :=
  ∀ A ∈ W, Separated s A ω a

theorem Flags.redraw (h : Flags s W y ω) (u : Separate W) (e : H ⊆ W) (ζ : Sample) :
    Flags s W y (replace (H.biUnion core) ω ζ) :=
  fun _ w _ i => gapped_fixed (h _ w _ i) (fun _ m => by
    simp only [replace,Finset.mem_coe,ite_eq_right (Finset.disjoint_left.mp (core_avoid u w e) m)])

structure Retains (s : ℝ) (W H : Group) (y : ℝ) (ω ξ : Sample) : Prop where
  equal : ∀ i e, e ∉ footprint W → ω i e = ξ i e
  count : ∀ i < pieces s, ∀ e ∉ H.biUnion core, (ω i e).1 = (ξ i e).1
  flag : Flags s W y ξ

def Restricted (W₀ H : Group) (ω ξ : Sample) :=
  ∀ i e, e ∉ footprint W₀ → e ∉ H.biUnion core → ω i e = ξ i e

variable {W₀ : Group}

def Safe (s : ℝ) (W : Group) (C : Set Site) (y X : ℝ) (v : Score) (ω : Sample) (W₀ : Group := W) :=
  ∀ H : Group, H ⊆ W → ∀ ξ, Retains s W H y ω ξ → Restricted W₀ H ω ξ →
    (∀ A ∈ W, book s ξ A C = book s ω A C) → v ω ≤ expFee (H.card*X) * v ξ

theorem Safe.reweight (h : Safe s W C y X₀ v ω W₀) (u : Separate W) (w : A ∈ W)
    (z : Flags s W y ω) : Reweight s A C v X₀ ω := by
  constructor
  intro ζ t
  have e := Finset.singleton_subset_iff.mpr w
  have l := core_le e
  rw [Finset.singleton_biUnion] at l
  have k : Retains s W {A} y ω (replace (core A) ω ζ) := by
    refine ⟨fun _ _ o => by simp [replace,mt (@l _) o],?_,?_⟩
    · simp only [Finset.singleton_biUnion]
      exact fun _ _ _ b => by simp [replace,b]
    simpa using z.redraw u e ζ
  have j := h _ e _ k (by
    intro i x _ a
    rw [Finset.singleton_biUnion] at a
    simp [replace,a])
  simp only [Finset.card_singleton,Nat.cast_one,one_mul] at j
  apply j
  intro B g
  by_cases a : B = A
  · subst B;exact t
  exact local_book s B C _ _ <| fun i x m => by
    rw [replace,ite_eq_right];exact Finset.disjoint_left.mp (misses (u g w a)) m



theorem Retains.after {G : Group} (r : Retains s W ∅ y ω ξ)
    (u : Separate W) (e : G ⊆ W) (ζ : Sample) :
    Retains s W G y ω (replace (G.biUnion core) ξ ζ) := by
  refine ⟨fun i x h => ?_,fun i k x h => ?_,r.flag.redraw u e ζ⟩
  · rw [r.equal _ _ h,replace,ite_eq_right]
    exact fun j => h (core_le e j)
  rw [r.count _ k x (by simp),replace,Finset.mem_coe,ite_eq_right h]

theorem Flags.time (z : Flags s W y ω) (p : Distinct ω) (e : y ≤ a)
    (g : Padded W G H) (f : timed s (barriers G) (barriers H) a ω (replace (barriers G) ω ζ)) :
    Retains s W ∅ y ω (replace (barriers G) ω ζ) := by
  refine ⟨?_,fun i k _ _ => ((f i k).counts _).symm,?_⟩
  · intro i x k
    rw [replace,ite_eq_right]
    exact fun b => k (footprint_mono (g.1.trans g.2.1) (barriers_le _ b))
  intro A w i l
  by_cases k : A ∈ H
  · exact (f i l).gapped (walls_le k) e (p i)
      (gapped_restrict (z _ w i l) Finset.sdiff_subset)
  refine gapped_fixed (z _ w i l) ?_
  exact fun x a => (f i l).fixed _ fun b => Finset.disjoint_left.mp
    (g.2.2 A w k) (Finset.mem_filter.mp a).1 (barriers_le _ b)



theorem Flags.adjust (z : Flags s W y ω) (g : Padded W G H) (y₀ : 0 ≤ y)
    (u : Flags s H (2*y) ω) (f : Stretch I J q) (r : Knob)
    (l : ∀ A ∈ fringe W G J (ω i),
      Separated s A (Change.move i (footprint G) (f.f r) ω) y) :
    Retains s W ∅ y ω (Change.move i (footprint G) (f.f r) ω) := by
  refine ⟨?_,fun _ _ _ _ => (move_count ..).symm,?_⟩
  · intro j e k
    have p : e ∉ footprint G := fun w => k (footprint_mono (g.1.trans g.2.1) w)
    by_cases o : j = i <;> simp [Change.move,oneAt,changeAt,o,p]
  intro A w
  by_cases b : A ∈ fringe W G J (ω i)
  · exact l _ b
  intro j m
  by_cases h : j = i
  · subst j
    simp [Change.move,oneAt]
    by_cases d : A ∈ H
    · exact flag_fixed f r y₀ (elsewhere w b) (u A d i m)
    refine gapped_fixed (z A w i m) fun e v => ?_
    have p : e ∉ footprint G := Finset.disjoint_left.mp (g.2.2 _ w d)
      (Finset.mem_filter.mp v).1
    simp [changeAt,p]
  simpa [Change.move,oneAt,h] using z A w j m

theorem Safe.quiet {B : Group} (k : Safe s W C y X₀ v ω W₀) (u : Separate W)
    (z : Flags s W y ω) (y₀ : 0 ≤ y) (f : Flags s B (2*y) ω)
    (l : ∀ j < t, Padded W (M j) (M (j+1)))
    (g : ∀ j < t, Padded W (M (j+1)) B) (sub : B ⊆ W₀) : Quiet s W C i t M J v ω := by
  intro j p r I q b x ξ a
  have o := fringe_size (J := J) (c := ω i) u (l _ p)
  rw [Nat.sub_eq_zero_of_le r,mul_zero] at o
  have e := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero o)
  have d := z.adjust (g _ p) y₀ f b x (i := i) (by simp [e])
  have l : Restricted W₀ ∅ ω ξ := by
    subst ξ
    intro b e m _
    have j' : e ∉ footprint (M (j+1)) :=
      fun w => m (footprint_mono ((g _ p).1.trans sub) w)
    by_cases o : b = i <;> simp [Change.move,oneAt,changeAt,o,j']
  simpa [expFee] using k ∅ (Finset.empty_subset W) ξ d l a



theorem Safe.stretches (k : Safe s W C y X₀ v ω W₀) (u : Separate W)
    (z : Flags s W y ω) (y₀ : 0 ≤ y) (t : y ≤ a')
    (f : Flags s H (2*y) ω) (g : Padded W G H) (sub : G ⊆ W₀) (w : Stretch I J q)
    (num : 4*q*(ticks (footprint G) (ω i)).card ≤ 1)
    (cost : ∀ A ∈ fringe W G J (ω i), DoorCost s C A ω d n)
    (size : (questions ((fringe W G J (ω i)).image walls) (ω i)).card < N)
    (sep : ∀ A ∈ fringe W G J (ω i), Separated s A ω a) :
    Stretches s W G C i N n d I J q a a' X₀ w v ω := by
  refine ⟨num,cost,size,sep,?_⟩
  intro j ξ Y e ζ η r
  have a := z.adjust g y₀ f w (notch j) (i := i)
    (fun _ l => separated_shrink (e _ l) t)
  refine k Y fringe_sub η (a.after u fringe_sub ζ) ?_ r
  intro b e m t
  have j' : e ∉ footprint G := fun w => m (footprint_mono sub w)
  simp only [η,replace,Finset.mem_coe,ite_eq_right t]
  by_cases o : b = i <;> simp [ξ,Change.move,oneAt,changeAt,o,j']


end Renewal
end Account
end Room
end Trace
end Toth
