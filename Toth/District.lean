module

public import Toth.Dimensions

/-! Local wall, interior and gap costs from deterministic data on nested groups of cells. -/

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
  {C : Set Site} {H W W₀ : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

open Toth.Change Shell

variable {i j h N m n b d : ℕ} {I J : Set U} {q a a' : ℝ} {E : Finset Edge}
  {R B₀ U₀ X₀ : ℝ} {G : Group} {c : Layer} {S : Set Sample}

variable {y : ℝ} {F : Finset Edge} {M : ℕ → Group} {t : ℕ}

variable {L T j₀ : ℕ} {Q P₀ : ℝ} {Y : Group}


structure District (s : ℝ) (W W₀ Y : Group) (C : Set Site) (m d L : ℕ) (a R X : ℝ)
    (v : Score) : Prop where
  pos : 0 < s
  mm : 0 < m
  nonneg : 0 ≤ X
  size : (W.card:ℝ)+1 ≤ exp R
  disjoint : Separate W
  dim : ∀ A ∈ W, Dimensions s m d A
  meas : Measurable v
  shield : ∀ᵐ ω ∂law s, v ω ≠ 0 →
    Flags s W (width a L) ω ∧ Safe s W C (width a L) X v ω W₀ ∧
    ∀ A ∈ Y, Ordinary s C m ω A

def Lit (W Y : Group) (M : ℕ → Group) (j : ℕ) :=
  Padded W (M j) (M (j+1)) ∧ ∀ A ∈ M (j+1), A ∉ M j → A ∈ Y

def QuietArea (s : ℝ) (W W₀ Y : Group) (A : Finset Site) (v : Score)
    (n T t : ℕ) :=
  ∃ M : ℕ → Group, ∃ Z : Finset ℕ, A ∈ M 0 ∧ M t ⊆ W ∧ (M t).card ≤ T ∧
    Monotone M ∧ Z ⊆ Finset.range t ∧ t ≤ 2*Z.card ∧
    (∀ j ∈ Z, Lit W Y M j) ∧ M t ⊆ W₀ ∧
    (∀ᵐ ω ∂law s, v ω ≠ 0 → Bound s (barriers (M t)) n ω)

structure Ample (s : ℝ) (m d L n T t : ℕ) (a R X B U : ℝ) : Prop where
  reference : Reference s m d n T a R
  q : 1 ≤ (m:ℝ)*ceilingCost m d m
  pressure : Renewal.pressure s m d n T L R X B ≤ U
  nn : 0 ≤ U
  growth : (T:ℝ)*L < exp (t/(4*((m:ℝ)*ceilingCost m d m)))

variable {Z : Finset ℕ}

theorem Ample.shells (z : Ample s m d L n T t a R X₀ B₀ U₀)
    (o : Monotone M) (j : Z ⊆ Finset.range t) (k : t ≤ 2*Z.card) (l : (M t).card ≤ T) :
    Shells M Z t m L (ceilingCost m d m) U₀ := by
  refine ⟨o,j,z.q,z.nn,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr l) (by positivity)) (z.growth.trans_le ?_)⟩
  apply exp_le_exp.mpr
  have p : 0 < (m:ℝ)*ceilingCost m d m := zero_lt_one.trans_le z.q
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have u : (t:ℝ) ≤ 2*Z.card := by exact_mod_cast k
  linarith [mul_le_mul_of_nonneg_right u p.le]

theorem District.hazard (h : District s W W₀ Y C m d L a R X₀ v)
    (g : QuietArea s W W₀ Y A v n T t) (z : Ample s m d L n T t a R X₀ B₀ U₀) :
    Rare s v {ω | U₀+1 ≤ (deficit s A a L ω:ℝ)} (t*exp (-B₀)) := by
  obtain ⟨M,Z,ma,e,r,o,u,l,f,sub,g⟩ := g
  have p := z.shells o u l r
  have step (j) (b : j ∈ Z) :
      Mesh s (M j) m n a ∧ (∀ A ∈ M j, walls A ⊆ barriers (M j)) ∧
      reserveLimit s (M j) (M (j+1)) (barriers (M j)) n m L R (ceilingCost m d n)
        (T*X₀) B₀ ≤ U₀ ∧ ∀ᵐ ω ∂law s, ω ∈ (univ : Set Sample) → v ω ≠ 0 →
      Ring s W (M j) (M (j+1)) C (barriers (M j)) (barriers (M (j+1))) d n L a R
        (ceilingCost m d m) (ceilingCost m d n) (T*X₀) v ω := by
    have k := o (show j+1 ≤ t from Finset.mem_range.mp (u b))
    have i := (Finset.card_le_card k).trans r
    obtain ⟨α,β⟩ := f _ b
    refine ⟨z.reference.window h.mm h.disjoint h.dim (α.1.trans α.2.1),
      fun _ w => walls_le w,(reserve_le z.reference h.dim α i).trans z.pressure,?_⟩
    filter_upwards [h.shield,g,Reversal.no_ties s] with ω m u p _ w
    obtain ⟨a,b,c⟩ := m w
    exact b.ring (α.1.trans (k.trans sub)) h.disjoint p a z.reference h.dim α i
      ((u w).mono (barriers_mono k) le_rfl) h.size rfl h.nonneg fun A l m => c _ (β _ l m)
  have i := p.renew (R := R) (B₀ := B₀) (X₀ := T*X₀) (P₀ := ceilingCost m d n)
    (C := C) (a := a) h.pos h.disjoint h.meas MeasurableSet.univ h.mm
    (fun j w => ⟨_,_,n,d,step j w⟩)
  have y : Rare s v (univ ∩ high s (M 0) a L U₀) (Z.card*exp (-B₀)) := by
    apply rare (MeasurableSet.univ.inter (high_meas ..)) (by positivity)
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,mul_assoc]
    exact i
  have e' := (Finset.card_le_card u).trans (Finset.card_range _).le
  refine y.mono ?_ (by gcongr)
  filter_upwards with ω _ b
  exact ⟨mem_univ _,le_trans b (Finset.single_le_sum
    (f := fun A => (deficit s A a L ω:ℝ)) (fun _ _ => by positivity) ma)⟩


def minimum (a U : ℝ) := a*exp (-(U+1))

theorem flags_meas (s : ℝ) (W : Group) (y : ℝ) :
    MeasurableSet {ω | Flags s W y ω} :=
  (Measurable.forall fun A => Measurable.forall fun _ => separated_meas s A y).setOf

theorem District.spread (h : District s W W₀ Y C m d L a R X₀ v)
    (g : ∀ A ∈ H, QuietArea s W W₀ Y A v n T t) (z : Ample s m d L n T t a R X₀ B₀ U₀) :
    Rare s v {ω | ¬Flags s H (minimum a U₀) ω} (H.card*(t*exp (-B₀))) := by
  apply rare_cover H (fun A => {ω | U₀+1 ≤ (deficit s A a L ω:ℝ)}) h.meas
    (fun _ w => h.hazard (g _ w) z)
  filter_upwards [h.shield] with ω f w k
  by_contra! l
  apply k
  intro A o
  have u : A ∈ W := by
    obtain ⟨M,_,b,e,_,j,_⟩ := g _ o
    exact e (j (Nat.zero_le _) b)
  have i : (deficit s A a L ω:ℝ) < U₀+1 := l A o
  exact separated_shrink (deficit_best ((f w).1 A u))
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg i.le)) z.reference.width.le)

theorem District.internal (h : District s W W₀ Y C m d L a R X₀ v)
    (g : QuietArea s W W₀ Y A v n T t) (z : Ample s m d L n T t a R X₀ B₀ U₀)
    (k : pieces s * (m:ℝ) * |Shell.extra s 1| - N +
      ((ceilingCost m d n:ℝ)*(R+(U₀+1))+X₀) ≤ -B₀) :
    Rare s v (busy s (core A) N) (t*exp (-B₀)+exp (-B₀)) := by
  let S := {ω | U₀+1 ≤ (deficit s A a L ω:ℝ)}
  have x := h.hazard g z
  have ms : MeasurableSet S := measurableSet_le measurable_const
    ((measurable_of_countable _).comp (deficit_meas ..))
  obtain ⟨M,_,e,p,_,o,_,_,_,_,b⟩ := g
  have y := o (Nat.zero_le t) e
  have u := h.dim A (p y)
  have r : Rare s v (Sᶜ ∩ busy s (core A) N) (exp (-B₀)) := by
    apply rare (ms.compl.inter (busy_meas ..)) (exp_pos _).le
    have l : (pieces s:ℝ)*(core A).card*Shell.extra s 1 ≤ pieces s * (m:ℝ) * |Shell.extra s 1| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans (by
        have := u.coreSize;gcongr)
    have k' := z.reference
    apply busy_after_wall (d := d) (C := C) (L := L) h.pos h.meas ms.compl
      zero_le_one k'.fee k'.small k'.price
      (show _ + ((ceilingCost m d n:ℝ)*(R+(U₀+1))+X₀) ≤ -B₀ by linarith)
    filter_upwards [h.shield,b] with ω f a e w
    obtain ⟨q,o,_⟩ := f w
    exact ⟨o.reweight h.disjoint (p y) q,
      u.allowance ((a w).mono (walls_le y) le_rfl) k',q _ (p y),le_of_not_ge e⟩
  exact (x.union r h.meas).sub (fun _ a => (Classical.em _).imp id (fun w => ⟨w,a⟩))



theorem bound_of_clear {X : Finset Edge} (h : ω ∉ busy s X N) : Bound s X N ω := by
  intro i u e l
  have x : (ω i e).1 ≤ Pace.sumRings (Finset.range (pieces s) ×ˢ X) ω :=
    Finset.single_le_sum (f := fun x => (ω x.1 x.2).1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr u,l⟩ : (i,e) ∈ _)
  exact x.trans (Nat.cast_le (α := ℝ) |>.mp (le_of_not_ge h))

theorem District.bound (h : District s W W₀ Y C m d L a R X₀ v)
    (g : ∀ A ∈ H, QuietArea s W W₀ Y A v n T t) (z : Ample s m d L n T t a R X₀ B₀ U₀)
    (k : pieces s * (m:ℝ) * |Shell.extra s 1| - N +
      ((ceilingCost m d n:ℝ)*(R+(U₀+1))+X₀) ≤ -B₀) (nn : n ≤ N) :
    Rare s v {ω | ¬Bound s (footprint H) N ω} (H.card*(t*exp (-B₀)+exp (-B₀))) := by
  apply rare_cover H (fun A => busy s (core A) N) h.meas
    (fun _ w => h.internal (g _ w) z k)
  have i : ∀ᵐ ω ∂law s, ∀ A ∈ H, v ω ≠ 0 → Bound s (walls A) n ω := by
    refine ae_all_iff.mpr fun A => ?_
    by_cases a : A ∈ H
    · obtain ⟨M,_,e,_,_,o,_,_,_,_,b⟩ := g _ a
      filter_upwards [b] with ω u _ w
      exact (u w).mono (walls_le (o (Nat.zero_le _) e)) le_rfl
    exact ae_of_all _ fun _ w => (a w).elim
  filter_upwards [i] with ω w e o
  by_contra! f
  apply o
  intro j l x y
  obtain ⟨A,a,m⟩ := Finset.mem_biUnion.mp y
  rw [← parts] at m
  rcases Finset.mem_union.mp m with u|u
  · exact (w A a e j l x u).trans nn
  exact bound_of_clear (f A a) j l x u


end Renewal
end Account
end Room
end Trace
end Toth
