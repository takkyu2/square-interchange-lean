module

public import Toth.PairBounds
import Mathlib.Tactic.Linarith

/-! An integral second-moment estimate with its integrability certificate. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


structure Squared {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (v : ℝ) : Prop where
  mem : MemLp X 2 μ
  bound : (∫ w, X w ^ 2 ∂μ) ≤ v

namespace Squared

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
  {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X Y Z : Ω → ℝ} {a b d : ℝ}

omit [IsProbabilityMeasure μ] in
theorem mul (h : Squared μ X a) (r : ℝ) :
    Squared μ (fun w => r * X w) (r^2 * a) := by
  refine ⟨h.mem.const_mul r,?_⟩
  simp only [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem dominate (h : Squared μ X a) (k : Squared μ Y b)
    (m : MemLp Z 2 μ) (e : ∀ᵐ w ∂μ, |Z w| ≤ |X w| + |Y w|) :
    Squared μ Z (2*(a+b)) := by
  refine ⟨m,?_⟩
  have j : Integrable (fun w => X w^2 + Y w^2) μ :=
    h.mem.integrable_sq.add k.mem.integrable_sq
  refine (integral_mono_ae m.integrable_sq (j.const_mul 2) ?_).trans ?_
  swap
  · rw [integral_const_mul,integral_add h.mem.integrable_sq k.mem.integrable_sq]
    linarith only [h.bound,k.bound]
  filter_upwards [e] with w hw
  have v := pow_le_pow_left₀ (abs_nonneg _) hw 2
  nlinarith only [v,sq_nonneg (|X w|-|Y w|),sq_abs (X w),sq_abs (Y w),sq_abs (Z w)]

omit [IsProbabilityMeasure μ] in
theorem sub (h : Squared μ X a) (k : Squared μ Y b) :
    Squared μ (fun w => X w - Y w) (2*(a+b)) :=
  h.dominate k (h.mem.sub k.mem) (ae_of_all _ fun _ => abs_sub ..)

omit [IsProbabilityMeasure μ] in
theorem relax (h : Squared μ X a) (e : a ≤ b) : Squared μ X b := ⟨h.mem,h.bound.trans e⟩

theorem const (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) :
    Squared μ (fun _ => a) (a^2) := ⟨memLp_const _,by simp⟩

theorem bounded (m : Measurable X) (h : ∀ w, |X w| ≤ a) : Squared μ X (a^2) := by
  have e (w : Ω) : X w^2 ≤ a^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h w) _
  have u := mem_sq_mono (μ := μ) m (integrable_const _) e
  exact ⟨u,by simpa using integral_mono u.integrable_sq (integrable_const _) e⟩

theorem center (h : Squared μ (fun w => X w - d) a) (m : MemLp X 2 μ) :
    Squared μ (fun w => X w - ∫ x, X x ∂μ) a := by
  let r := ∫ x, X x ∂μ
  have eq (c : ℝ) : (∫ w, (X w-c)^2 ∂μ) = (∫ w, X w^2 ∂μ) - 2*c*r+c^2 := by
    have j := (m.integrable (by norm_num)).const_mul (2*c)
    have k : Integrable (fun w => X w^2-2*c*X w) μ := m.integrable_sq.sub j
    simp_rw [show ∀ w, (X w-c)^2 = X w^2-2*c*X w+c^2 by intro; ring]
    rw [integral_add k (integrable_const _),integral_sub m.integrable_sq j,integral_const_mul]
    simp [r]
  refine ⟨m.sub (memLp_const _),le_trans ?_ h.bound⟩
  change (∫ w, (X w-r)^2 ∂μ) ≤ _
  rw [eq,eq]
  nlinarith [sq_nonneg (d-r)]

theorem fst (h : Squared μ X a) : Squared (μ.prod ν) (fun w => X w.1) a := by
  refine ⟨h.mem.comp_measurePreserving measurePreserving_fst,?_⟩
  rw [integral_fun_fst (fun w => X w ^ 2),probReal_univ,one_smul]
  exact h.bound

end Squared

end Toth
