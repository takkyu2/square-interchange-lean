module

public import Toth.PairBounds
public import Toth.MarkAQ
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Project binary counts off the auxiliary marks before any spatial selection. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory Real Set Function

namespace Toth
namespace Concentrated


variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem marginal {X : Ω × Ξ → ℝ} (h : Concentrated (μ.prod ν) X) :
    Concentrated μ (fun ω => ∫ ξ, X (ω,ξ) ∂ν) := by
  let Y := fun ω => ∫ ξ, X (ω,ξ) ∂ν
  have he : Measurable Y := h.meas.stronglyMeasurable.integral_prod_right'.measurable
  have nn (ω) : 0 ≤ Y ω := integral_nonneg fun ξ => h.nonneg _
  have hi : Integrable Y μ := h.finite.integral_prod_left
  have hm : (∫ ω, Y ω ∂μ) = ∫ w, X w ∂(μ.prod ν) := (integral_prod _ h.finite).symm
  have js (z : ℝ) :
      (fun ω => exp (z*Y ω)) ≤ᵐ[μ] (fun ω => ∫ ξ, exp (z * X (ω,ξ)) ∂ν) := by
    filter_upwards [h.finite.prod_right_ae,(h.exp_finite z).prod_right_ae] with ω hx hx'
    simp only [Y,← integral_const_mul]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) (hx.const_mul z) hx'
  have finite (z : ℝ) : Integrable (fun ω => exp (z * Y ω)) μ := by
    apply (h.exp_finite z).integral_prod_left.mono'
      (measurable_const.mul he).exp.aestronglyMeasurable
    exact (js z).mono fun ω hz => by rwa [norm_eq_abs,abs_exp]
  have sq : (fun ω => Y ω ^ 2) ≤ᵐ[μ] (fun ω => ∫ ξ, X (ω,ξ)^2 ∂ν) := by
    filter_upwards [h.finite.prod_right_ae,h.lp.integrable_sq.prod_right_ae] with ω hx hx'
    exact (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le
      (continuous_id.pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _) hx hx'
  have i2 : Integrable (fun ω => Y ω ^ 2) μ := by
    apply h.lp.integrable_sq.integral_prod_left.mono'
      (he.pow_const _).aestronglyMeasurable
    exact sq.mono fun ω hz => by rwa [norm_of_nonneg (sq_nonneg _)]
  refine ⟨he,nn,hi,finite,?_,fun z => ?_⟩
  · apply (integral_mono_ae i2 h.lp.integrable_sq.integral_prod_left sq).trans
    rw [hm,← integral_prod _ h.lp.integrable_sq]
    exact h.second
  apply (integral_mono_ae (finite z) (h.exp_finite z).integral_prod_left (js z)).trans
  rw [hm,← integral_prod _ (h.exp_finite z)]
  exact h.mgf z

theorem of_bits {I : Type*} [Fintype I] {X : I → Ω → ℝ} (m : ∀ i, Measurable (X i))
    (b : ∀ i w, X i w = 0 ∨ X i w = 1) (h : Readers.Bounds μ X) :
    Concentrated μ (fun w => ∑ i, X i w) := by
  let Y := fun w => ∑ i, X i w
  have n (i : I) (w : Ω) : 0 ≤ X i w := by rcases b i w with e|e <;> simp [e]
  have hl (i : I) (w : Ω) : X i w ≤ 1 := by rcases b i w with e|e <;> simp [e]
  have ix (i : I) : Integrable (X i) μ := by
    apply (integrable_const (1:ℝ)).mono' (m i).aestronglyMeasurable
    exact ae_of_all _ fun w => by rw [norm_of_nonneg (n i w)]; exact hl i w
  have hm : Measurable Y := Finset.measurable_fun_sum _ fun i _ => m i
  have hn (w : Ω) : 0 ≤ Y w := Finset.sum_nonneg fun i _ => n i w
  have hi (w : Ω) : Y w ≤ Fintype.card I := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i w))
  have hy : Integrable Y μ := integrable_finsetSum _ fun i _ => ix i
  refine ⟨hm,hn,hy,exp_dom hm hn hi (fun _ => integrable_const _),?_,fun z => ?_⟩
  · have e i w : X i w ^ 2 = X i w := by rcases b i w with t|t <;> simp [t]
    have eq := h.second
    simp only [e,Readers.Var] at eq
    rw [← integral_finsetSum _ (fun i _ => ix i)] at eq
    linarith only [eq]
  have eq (w : Ω) (i : I) :
      exp (16 * (z * X i w)) - 1 = (exp (16*z)-1) * X i w := by
    rcases b i w with t|t <;> simp [t]
  have u := h.exp_sum z
  simp only [eq,← Finset.mul_sum,integral_const_mul] at u
  exact u

end Concentrated
end Toth
