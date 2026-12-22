module

public import Toth.Measurability
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite sample averages and second-moment bounds, with no assumed independence between samples. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

open Finset

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Finset I} {u : I → Ω → ℝ} {f g : Ω → ℝ} {a b : ℝ}

def avg (F : Finset I) (u : I → Ω → ℝ) (w : Ω) := F.expect fun i => u i w

theorem avg_integrable (hu : ∀ i ∈ F, Integrable (u i) μ) : Integrable (avg F u) μ := by
  unfold avg
  simp only [Finset.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ hu).div_const _

theorem avg_integral (hu : ∀ i ∈ F, Integrable (u i) μ) :
    ∫ w, avg F u w ∂μ = F.expect fun i => ∫ w, u i w ∂μ := by
  unfold avg
  simp only [Finset.expect_eq_sum_div_card,integral_div,integral_finsetSum _ hu]

theorem avg_lp {p : ℝ≥0∞} (hu : ∀ i ∈ F, MemLp (u i) p μ) : MemLp (avg F u) p μ := by
  unfold avg
  simp only [Finset.expect_eq_sum_div_card,div_eq_mul_inv]
  exact (memLp_finsetSum _ hu).mul_const _

theorem avg_sq (F : Finset I) (r : I → ℝ) :
    F.expect r ^ 2 ≤ F.expect fun i => r i ^ 2 := by
  rcases F.eq_empty_or_nonempty with h|h
  · simp [h]
  let m := F.expect r
  have z : 0 ≤ F.expect fun i => r i ^ 2 - (2*m)*r i + m^2 :=
    expect_nonneg (fun i _ => by nlinarith [sq_nonneg (r i - m)])
  rw [expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const h] at z
  unfold m at z
  linarith

theorem avg_sq_integral (h : F.Nonempty) (hu : ∀ i ∈ F, MemLp (u i) 2 μ)
    (hb : ∀ i ∈ F, ∫ w, u i w ^ 2 ∂μ ≤ b) :
    ∫ w, avg F u w ^ 2 ∂μ ≤ b := by
  have hi (i : I) (e : i ∈ F) := (hu i e).integrable_sq
  apply (integral_mono (avg_lp hu).integrable_sq (avg_integrable hi) (fun w => avg_sq _ _)).trans
  rw [avg_integral hi]
  exact expect_le h hb

theorem cs_integral (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ w, f w * g w ∂μ| ≤ Real.sqrt (∫ w, f w ^ 2 ∂μ) * Real.sqrt (∫ w, g w ^ 2 ∂μ) := by
  have e := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ (fun w => abs_nonneg (f w))) (ae_of_all μ (fun w => abs_nonneg (g w)))
    (by simp only [ENNReal.ofReal_ofNat]; exact hf.abs)
    (by simp only [ENNReal.ofReal_ofNat]; exact hg.abs)
  refine abs_integral_le_integral_abs.trans ?_
  simp only [abs_mul,Real.sqrt_eq_rpow]
  simpa only [Real.rpow_two,sq_abs] using e

theorem cs_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (ha : ∫ w, f w^2 ∂μ ≤ a^2) (hb : ∫ w, g w^2 ∂μ ≤ b^2) :
    |∫ w, f w*g w ∂μ| ≤ a*b := by
  apply (cs_integral hf hg).trans
  exact mul_le_mul (by simpa [Real.sqrt_sq a₀] using Real.sqrt_le_sqrt ha)
    (by simpa [Real.sqrt_sq b₀] using Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) a₀

theorem mem_sq_mono {h : Ω → ℝ} (hf : Measurable f)
    (hi : Integrable h μ) (he : ∀ w, f w^2 ≤ h w) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    (hi.mono' (hf.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact he w))

end Toth
