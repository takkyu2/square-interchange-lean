module

public import Toth.Series
import Mathlib.Tactic.FieldSimp

/-! Uniform geometric smoothing of stopped moments, above and below. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Transit

open Real

theorem geom_weight {t : ℝ} (ht : 2 ≤ t) (i : ℕ) :
    exp (-2 * i / t) ≤ (1 - t⁻¹)^i := by
  have hp : 0 < t := by linarith
  have hil : t⁻¹ ≤ 1/2 := by rw [← one_div]; gcongr
  have hq : 0 < 1 - t⁻¹ := by linarith
  have e := log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [log_inv] at e
  have h : -2 / t ≤ log (1 - t⁻¹) := by
    have : (1 - t⁻¹)⁻¹ ≤ 1 + 2/t := by
      rw [inv_le_iff_one_le_mul₀ hq]
      field_simp
      linarith
    rw [neg_div]
    linarith
  rw [← exp_log (pow_pos hq i),exp_le_exp,log_pow]
  convert mul_le_mul_of_nonneg_left h (Nat.cast_nonneg i) using 1
  ring

theorem stopped_prefix (s : ℝ) (hs : 0 < s) {j : ℕ} {t C : ℝ} (ht : 2 ≤ t)
    (hj : t ≤ 2^j) {N : ℕ} (hN : (N:ℝ) ≤ C * t) :
    ∑ i ∈ Finset.range N, stoppedMoment s 1 (i+1) ≤ exp (2*C) * t^2 * peak s j := by
  have ht' : 1 ≤ t := by linarith
  have hp : 0 < t := by linarith
  have hD := (peak_envelope s hs).bound j t ⟨ht',hj⟩
  have hm : moment s 1 t ≤ t * peak s j := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (by unfold diffusion at hD; linarith)
  have hq := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht')
  calc
    _ ≤ ∑ i ∈ Finset.range N, (exp (2*C) * t) *
        (t⁻¹ * (1-t⁻¹)^i * stoppedMoment s 1 (i+1)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : (i:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hi).le
      have hl : exp (-(2*C)) ≤ (1-t⁻¹)^i :=
        (exp_le_exp.mpr ((le_div_iff₀ hp).mpr (by linarith))).trans (geom_weight ht i)
      have hh : 1 ≤ exp (2*C) * (1-t⁻¹)^i := by
        rw [exp_neg] at hl
        rw [mul_comm]
        exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mp hl
      convert mul_le_mul_of_nonneg_right hh (stoppedMoment_nonneg s 1 (i+1)) using 1
      · simp
      field_simp
    _ = exp (2*C) * t * ∑ i ∈ Finset.range N, t⁻¹ * (1-t⁻¹)^i * stoppedMoment s 1 (i+1) :=
      (Finset.mul_sum ..).symm
    _ ≤ exp (2*C) * t * (t * peak s j) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ((summable_moment s hs 1 le_rfl ht').sum_le_tsum _
        (fun i _ => mul_nonneg (by positivity) (stoppedMoment_nonneg ..))).trans hm
    _ = _ := by ring

def geomFactor (k : ℕ) : ℝ := 2 * exp 1 * (1 + 2^k * (k.factorial:ℝ))

theorem geomFactor_pos (k : ℕ) : 0 < geomFactor k := by unfold geomFactor; positivity

theorem lighter {p : ℝ} (hp : 0 < p) (h : p ≤ 1) :
    (1 - p) * exp (p/2) ≤ 1 - p/2 := by
  have hl := exp_bound_div_one_sub_of_interval (by positivity : 0 ≤ p/2) (by linarith)
  apply (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1-p)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-p/2)]
  nlinarith

theorem geom_term {p : ℝ} (hp : 0 < p) (h : p ≤ 1) (k i : ℕ) :
    p * (1-p)^i * (1 + ((i+1 : ℝ)*p)^k) ≤
      geomFactor k * (p/2 * (1-p/2)^i) := by
  have he : 1 + ((i+1 : ℝ)*p)^k ≤
      (1 + 2^k * (k.factorial:ℝ)) * exp 1 * exp (p/2)^i := by
    let u := ((i+1 : ℝ)*p)/2
    have hu : 0 ≤ u := by unfold u; positivity
    have hv : u ≤ 1 + i * (p/2) := by unfold u; linarith
    have hf := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
      (pow_div_factorial_le_exp u hu k)
    calc
      _ = 1 + 2^k * u^k := by rw [← mul_pow]; unfold u; ring
      _ ≤ exp u + 2^k * (exp u * (k.factorial:ℝ)) :=
        add_le_add (one_le_exp_iff.mpr hu) (mul_le_mul_of_nonneg_left hf (by positivity))
      _ = (1 + 2^k * (k.factorial:ℝ)) * exp u := by ring
      _ ≤ (1 + 2^k * (k.factorial:ℝ)) * exp (1+i*(p/2)) := by gcongr
      _ = _ := by rw [exp_add,exp_nat_mul,mul_assoc]
  have hq : 0 ≤ 1-p := by linarith
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ p * (1-p)^i)).trans
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (1-p) * exp (p/2)) (lighter hp h) i
  unfold geomFactor
  rw [mul_pow] at hpow
  convert mul_le_mul_of_nonneg_left hpow
    (by positivity : 0 ≤ p * exp 1 * (1+2^k * (k.factorial:ℝ))) using 1 <;> ring

theorem geom_average (s : ℝ) (hs : 0 < s) {t : ℝ} (ht : 1 ≤ t) (k : ℕ)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ i : ℕ, stoppedMoment s 2 (i+1) ≤ C * (1+((i+1:ℝ)/t)^k)) :
    moment s 2 t ≤ C * geomFactor k := by
  let p := t⁻¹
  have hp : 0 < p := inv_pos.mpr (by linarith)
  have hp' : p ≤ 1 := inv_le_one_of_one_le₀ ht
  have hq : 0 ≤ 1-p := by linarith
  have hg := ((hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1-p/2)
    (by linarith)).mul_left (p/2)).mul_left (C * geomFactor k)
  rw [sub_sub_cancel,mul_inv_cancel₀ (by positivity),mul_one] at hg
  rw [← hg.tsum_eq]
  refine (summable_moment s hs _ (by decide : 1 ≤ 2) ht).tsum_le_tsum (fun i => ?_) hg.summable
  apply (mul_le_mul_of_nonneg_left (h i) (by positivity : 0 ≤ p * (1-p)^i)).trans
  rw [div_eq_mul_inv]
  change p * (1-p)^i * (C * (1+((i+1:ℝ)*p)^k)) ≤ _
  convert mul_le_mul_of_nonneg_left (geom_term hp hp' k i) hc using 1 <;> ring

end Transit
end Toth
