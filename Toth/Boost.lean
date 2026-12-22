module

public import Toth.ClockFactors

/-! Exponential change of rate on any event certified by finitely many clock coordinates. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Trace
namespace Pace

open Real Function

abbrev Key := ℕ × Edge
abbrev Times := ℕ → unitInterval
abbrev Draw := (Key → ℕ) × (Key → Times)

abbrev uniforms := Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)
abbrev countLaw (r : ℝ≥0) := Measure.infinitePi fun _ : Key => poissonMeasure r
abbrev dice := Measure.infinitePi fun _ : Key => uniforms
abbrev tilted (r : ℝ≥0) : Measure Sample :=
  Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Edge =>
    (poissonMeasure r).prod uniforms

def stitch (z : Draw) (i : ℕ) (e : Edge) : Clock := (z.1 (i,e),z.2 (i,e))

theorem stitch_mp (r : ℝ≥0) : MeasurePreserving stitch ((countLaw r).prod dice) (tilted r) := by
  let u := MeasurableEquiv.curry ℕ Edge Clock
  have h : MeasurePreserving u (Measure.infinitePi fun _ : Key =>
      (poissonMeasure r).prod uniforms) (tilted r) :=
    ⟨u.measurable,Measure.infinitePi_map_curry (fun _ _ => (poissonMeasure r).prod uniforms)⟩
  exact h.comp (Slots.measure_zip (poissonMeasure r) uniforms)

def boost (r : ℝ≥0) (a : ℝ) : ℝ≥0 := ⟨r * exp a,by positivity⟩

theorem count_ratio (r : ℝ≥0) (a : ℝ) (n : ℕ) :
    (poissonMeasure r).real {n} =
    exp ((boost r a:ℝ)-r - a*n) * (poissonMeasure (boost r a)).real {n} := by
  rw [poissonMeasure_real_singleton,poissonMeasure_real_singleton]
  have he : ((boost r a:ℝ))^n = (r:ℝ)^n * exp (a*n) := by
    change (r * exp a : ℝ)^n = _
    rw [mul_pow,mul_comm a,exp_nat_mul]
  rw [he,← mul_div_assoc,← mul_assoc,← exp_add]
  rw [show (boost r a:ℝ) - r - a*n + -(boost r a:ℝ) = -(r:ℝ) + -(a*n) by ring]
  rw [exp_add,exp_neg]
  field_simp
  rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

def classOf (F : Finset Key) (n : F → ℕ) : Set (Key → ℕ) :=
  {k | ∀ i : F, k i = n i}

theorem count_class (r : ℝ≥0) (a : ℝ) (F : Finset Key) (n : F → ℕ) :
    (countLaw r).real (classOf F n) =
    exp (F.card * ((boost r a:ℝ)-r) - a * ∑ i, (n i:ℝ)) *
      (countLaw (boost r a)).real (classOf F n) := by
  have eq (t : ℝ≥0) : (countLaw t).real (classOf F n) =
      ∏ i, (poissonMeasure t).real {n i} :=
    Slots.finite_eval (poissonMeasure t) F (fun i => {n i}) (fun i => measurableSet_singleton _)
  rw [eq,eq]
  simp_rw [count_ratio r a]
  rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe]

def sumRings (F : Finset Key) (ω : Sample) : ℕ := ∑ i ∈ F, (ω i.1 i.2).1

def Local (F : Finset Key) (A : Set Sample) : Prop :=
  ∀ ω ∈ A, ∀ ξ : Sample, (∀ i ∈ F, ω i.1 i.2 = ξ i.1 i.2) → ξ ∈ A

theorem change_rate (r : ℝ≥0) (a B : ℝ) {F : Finset Key} {A : Set Sample}
    (m : MeasurableSet A) (loc : Local F A)
    (h : ∀ ω ∈ A, F.card * ((boost r a:ℝ)-r) - a * sumRings F ω ≤ -B) :
    tilted r A ≤ ENNReal.ofReal (exp (-B)) * tilted (boost r a) A := by
  let k (n : F → ℕ) := extend (Subtype.val : F → Key) n (fun _ => 0)
  have val (n : F → ℕ) (i : F) : k n i = n i :=
    Subtype.val_injective.extend_apply _ _ _
  let T (n : F → ℕ) := {u | stitch (k n,u) ∈ A}
  let D (n : F → ℕ) := classOf F n ×ˢ T n
  have eq : stitch ⁻¹' A = ⋃ n, D n := by
    ext ⟨x,u⟩
    rw [mem_preimage,mem_iUnion]
    constructor
    · intro hx
      let n := fun i : F => x i
      refine ⟨n,fun _ => rfl,loc _ hx (stitch (k n,u)) ?_⟩
      intro i hi
      exact Prod.ext (val n ⟨i,hi⟩).symm rfl
    rintro ⟨n,hn,hu⟩
    apply loc (stitch (k n,u)) hu
    intro i hi
    exact Prod.ext ((val n ⟨i,hi⟩).trans (hn ⟨i,hi⟩).symm) rfl
  have md (n : F → ℕ) : MeasurableSet (D n) := by
    have mc : MeasurableSet (classOf F n) := by
      unfold classOf
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply (i:Key)) measurable_const
    exact mc.prod (m.preimage ((stitch_mp r).measurable.comp measurable_prodMk_left))
  have dis : Pairwise (onFun Disjoint D) := by
    intro n n' e
    exact Set.disjoint_left.mpr fun x hx hx' => e (funext fun i => (hx.1 i).symm.trans (hx'.1 i))
  rw [← (stitch_mp r).measure_preimage m.nullMeasurableSet,
    ← (stitch_mp (boost r a)).measure_preimage m.nullMeasurableSet,eq,
    measure_iUnion dis md,measure_iUnion dis md,← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro n
  by_cases e : (T n).Nonempty
  · obtain ⟨u,hu⟩ := e
    have t := h (stitch (k n,u)) hu
    have re : (sumRings F (stitch (k n,u)):ℝ) = ∑ i : F, (n i:ℝ) := by
      unfold sumRings
      rw [← Finset.sum_attach]
      push_cast
      exact Finset.sum_congr rfl fun i _ => congrArg Nat.cast (val n i)
    rw [re] at t
    have le : countLaw r (classOf F n) ≤
        ENNReal.ofReal (exp (-B)) * countLaw (boost r a) (classOf F n) := by
      have aux := ENNReal.ofReal_le_ofReal
        ((count_class r a F n).le.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr t)
          measureReal_nonneg))
      rwa [ENNReal.ofReal_mul (exp_pos _).le,measureReal_def,measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at aux
    simp only [D,Measure.prod_prod,← mul_assoc]
    exact mul_le_mul_left le _
  simp [D,Set.not_nonempty_iff_eq_empty.mp e]

end Pace
end Trace
end Toth
