module

public import Toth.Conditional

/-! Auxiliary choices may depend on the whole clock realization in the finite observation region. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Records
namespace Given

open Marks Function

namespace Selection

open ENNReal

variable {D Ω : Type*} {p x y : D → ℝ≥0∞} {a : D → D → ℝ≥0∞} {B : ℝ≥0∞}

def mix (p : D → ℝ≥0∞) (a : D → D → ℝ≥0∞) (x y : D → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i, x i * ∑' j, factor p a i j * y j

def swapRows (a : D → D → ℝ≥0∞) (i j : D) := a j i

theorem mix_reverse (p : D → ℝ≥0∞) (a : D → D → ℝ≥0∞) (x y : D → ℝ≥0∞) :
    mix p a x y = mix p (swapRows a) y x := by
  unfold mix
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  simp only [factor,swapRows]
  rw [mul_comm (p j)]
  ac_rfl

theorem mix_active (h : mix p a x y ≠ 0) :
    ∃ i j, x i ≠ 0 ∧ y j ≠ 0 ∧ a i j ≠ 0 := by
  by_contra w
  apply h
  rw [mix]
  apply tsum_eq_zero_iff.mpr
  intro i
  by_cases k : x i = 0
  · simp [k]
  rw [show ∑' j, factor p a i j * y j = 0 from ?_,mul_zero]
  apply tsum_eq_zero_iff.mpr
  intro j
  by_cases m : y j = 0
  · simp [m]
  have e : a i j = 0 := by_contra fun f => w ⟨i,j,k,m,f⟩
  simp [factor,e]

theorem mix_mono {b : D → D → ℝ≥0∞} (h : ∀ i j, a i j ≤ b i j) :
    mix p a x y ≤ mix p b x y :=
  tsum_le_tsum fun i => mul_le_mul_right (tsum_le_tsum fun j =>
    mul_le_mul_left (ENNReal.div_le_div_right (h i j) _) _) _

variable [MeasurableSpace Ω] {μ : Measure Ω} {r : Ω → D → ℝ≥0∞}

def marginal (μ : Measure Ω) (r : Ω → D → ℝ≥0∞) (i : D) := ∫⁻ z, r z i ∂μ

theorem marginal_le [IsProbabilityMeasure μ] (hr : ∀ w, ∑' i, r w i ≤ 1) (i : D) :
    marginal μ r i ≤ 1 := by
  have k (w) : r w i ≤ 1 := (le_tsum (r w) i).trans (hr w)
  exact (lintegral_mono k).trans (by simp)

variable [Countable D]

theorem mix_meas {P : Ω → D → ℝ≥0∞} {M : Ω → D → D → ℝ≥0∞} {X Y : Ω → D → ℝ≥0∞}
    (h : ∀ i, Measurable fun z => P z i) (m : ∀ i j, Measurable fun z => M z i j)
    (f : ∀ i, Measurable fun z => X z i) (g : ∀ i, Measurable fun z => Y z i) :
    Measurable fun z => mix (P z) (M z) (X z) (Y z) := by
  refine Measurable.tsum fun i => (f i).mul (Measurable.tsum fun j => ?_)
  exact ((m i j).div ((h i).mul (h j))).mul (g j)

theorem mix_mean (mr : ∀ i, Measurable fun z => r z i)
    (a : D → D → ℝ≥0∞) (x : D → ℝ≥0∞) :
    (∫⁻ z, mix p a x (r z) ∂μ) = mix p a x (marginal μ r) := by
  have m (i j) : Measurable fun z => factor p a i j * r z j :=
    measurable_const.mul (mr j)
  unfold mix
  have k (i) : Measurable fun z => x i * ∑' j, factor p a i j * r z j :=
    measurable_const.mul (Measurable.tsum (m i))
  rw [lintegral_tsum (fun i => (k i).aemeasurable)]
  refine tsum_congr fun i => ?_
  have k' : Measurable fun z => ∑' j, factor p a i j * r z j := Measurable.tsum (m i)
  rw [lintegral_const_mul _ k',lintegral_tsum
    (fun j => (m i j).aemeasurable)]
  exact congrArg (x i * ·) (tsum_congr fun j => lintegral_const_mul _ (mr j))

omit [Countable D] in
theorem mix_full (h : Table p a B) (hp : ∀ i, p i ≠ ∞) :
    mix p a p p = ∑' i, ∑' j, a i j := by
  refine tsum_congr fun i => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun j => by rw [mul_comm (p i),h.mass hp]

omit [Countable D] in
theorem mix_input (h : Table p a B) (hp : ∀ i, p i ≠ ∞) (u : ∑' i, x i ≤ 1) :
    mix p a x p ≤ 1 := by
  apply le_trans _ u
  exact tsum_le_tsum fun i => (mul_le_mul_right (h.row hp i) _).trans (mul_one _).le

omit [Countable D] in
theorem mix_output (h : Table p a B) (hp : ∀ i, p i ≠ ∞) (u : ∑' i, x i ≤ 1) :
    mix p (swapRows a) x p ≤ B := by
  have e (i j) : factor p (swapRows a) i j = factor p a j i := by
    simp only [factor,swapRows,mul_comm (p i)]
  unfold mix
  simp_rw [e]
  apply (tsum_le_tsum fun i => mul_le_mul_right (h.column hp i) (x i)).trans
  rw [ENNReal.tsum_mul_right]
  exact (mul_le_mul_left u _).trans (one_mul _).le

end Selection
end Given
end Records
end Toth
