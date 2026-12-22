module

public import Toth.Concentrated
public import Toth.Averages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Product estimates without any independence between the two counts. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory Filter Set

namespace Toth
namespace Concentrated


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y U V : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem lp (h : Concentrated μ X) : MemLp X 2 μ :=
  (memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable).mpr (h.pow_finite 2)

theorem centered (h : Concentrated μ X) :
    (∫ x, (X x - ∫ w, X w ∂μ)^2 ∂μ) ≤ 16 * (∫ w, X w ∂μ) := by
  let m := ∫ w, X w ∂μ
  have j := h.finite.const_mul (2*m)
  have k : Integrable (fun w => X w ^ 2 - 2*m*X w) μ := h.lp.integrable_sq.sub j
  change (∫ x, (X x - m)^2 ∂μ) ≤ 16 * m
  simp_rw [show ∀ w, (X w-m)^2 = X w^2-2*m*X w+m^2 by intro; ring]
  rw [integral_add k (integrable_const _),integral_sub h.lp.integrable_sq j,integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul,m]
  linarith only [h.second]

theorem product (h : Concentrated μ X) (k : Concentrated μ Y) :
    |(∫ w, X w * Y w ∂μ) - (∫ w, X w ∂μ) * (∫ w, Y w ∂μ)| ≤
      8 * ((∫ w, X w ∂μ) + (∫ w, Y w ∂μ)) := by
  let m := ∫ w, X w ∂μ
  let n := ∫ w, Y w ∂μ
  have hx : MemLp (fun w => X w - m) 2 μ := h.lp.sub (memLp_const m)
  have hy : MemLp (fun w => Y w - n) 2 μ := k.lp.sub (memLp_const n)
  have c := cs_le hx hy (Real.sqrt_nonneg (16*m)) (Real.sqrt_nonneg (16*n))
    (by rw [Real.sq_sqrt (mul_nonneg (by norm_num) h.mean_nonneg)]; exact h.centered)
    (by rw [Real.sq_sqrt (mul_nonneg (by norm_num) k.mean_nonneg)]; exact k.centered)
  have g : Integrable (fun w => X w * (Y w - n)) μ := h.lp.integrable_mul hy
  have yn : Integrable (fun w => Y w - n) μ := k.finite.sub (integrable_const _)
  have z : (∫ w, (Y w - n) ∂μ) = 0 := by
    rw [integral_sub k.finite (integrable_const _)]
    simp [n]
  simp only [sub_mul] at c
  rw [integral_sub g (yn.const_mul _),integral_const_mul,z,mul_zero,sub_zero] at c
  simp only [mul_sub] at c
  have hxy : Integrable (fun w => X w * Y w) μ := h.lp.integrable_mul k.lp
  rw [integral_sub hxy (h.finite.mul_const n),integral_mul_const] at c
  apply c.trans
  have a : Real.sqrt (16*m) ^ 2 = 16*m := Real.sq_sqrt (mul_nonneg (by norm_num) h.mean_nonneg)
  have b : Real.sqrt (16*n) ^ 2 = 16*n := Real.sq_sqrt (mul_nonneg (by norm_num) k.mean_nonneg)
  change _ ≤ 8 * (m+n)
  linarith only [a,b,sq_nonneg (Real.sqrt (16*m) - Real.sqrt (16*n))]

theorem lower_product (h : Concentrated μ X) (k : Concentrated μ Y)
    (hx : 32 ≤ ∫ w, X w ∂μ) (hy : 32 ≤ ∫ w, Y w ∂μ) :
    (∫ w, X w ∂μ) * (∫ w, Y w ∂μ) / 2 ≤ ∫ w, X w * Y w ∂μ := by
  linarith only [(abs_le.mp (h.product k)).1,mul_le_mul_of_nonneg_right hx k.mean_nonneg,
    mul_le_mul_of_nonneg_left hy h.mean_nonneg]

theorem upper_product (h : Concentrated μ X) (k : Concentrated μ Y) :
    (∫ w, X w * Y w ∂μ) ≤ ((∫ w, X w ∂μ)+8)*((∫ w, Y w ∂μ)+8) := by
  linarith only [(abs_le.mp (h.product k)).2]

theorem short_product (h : Concentrated μ X) (k : Concentrated μ Y)
    {m : ℝ} (hx : (∫ w, X w ∂μ) ≤ m) (hy : (∫ w, Y w ∂μ) ≤ m) :
    (∫ w, X w * Y w ∂μ) ≤ m * (m+16) := by
  linarith only [(abs_le.mp (h.product k)).2,hx,hy,
    mul_le_mul hx hy k.mean_nonneg (h.mean_nonneg.trans hx)]

/-- A two-path comparison with a small exceptional fraction and one additive unit.
The lost mean of the second output costs only the linear bound D. -/
theorem transfer (hx : Concentrated μ X) (hy : Concentrated μ Y)
    (hu : Concentrated μ U) (hv : Concentrated μ V)
    {a b c d z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (hz : 1 ≤ z) (za : 32 ≤ a*z) (zb : 32 ≤ b*z)
    (zt : 128*c*(d+8) ≤ a*b*z)
    (x : a*z ≤ ∫ w, X w ∂μ) (y : b*z ≤ ∫ w, Y w ∂μ)
    (v : (∫ w, V w ∂μ) ≤ d*z)
    (compare : (∫ w, X w*Y w ∂μ) / 2 ≤ c * (∫ w, U w*V w ∂μ) + 1) :
    (a*b / (16*c*(d+8))) * z ≤ ∫ w, U w ∂μ := by
  have zp : 0 < z := one_pos.trans_le hz
  have hxy := hx.lower_product hy (za.trans x) (zb.trans y)
  have lo := mul_le_mul x y (mul_nonneg hb.le zp.le) hx.mean_nonneg
  have h1 := mul_le_mul za zb (by norm_num) (mul_nonneg ha.le zp.le)
  have hi := hu.upper_product hv
  have hv' : (∫ w, V w ∂μ)+8 ≤ (d+8)*z := by linarith
  have h2 := hi.trans (mul_le_mul_of_nonneg_left hv'
    (add_nonneg hu.mean_nonneg (by norm_num)))
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  have hh : a*b*z*z/8 ≤ c*((∫ w, U w ∂μ)+8)*((d+8)*z) := by
    linarith only [h3,h1,lo,hxy,compare]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ zp
  linarith only [hh,mul_le_mul_of_nonneg_right zt zp.le]


end Concentrated
end Toth
