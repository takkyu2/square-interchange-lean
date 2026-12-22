module

public import Toth.Knobs
public import Toth.Majority
public import Toth.Accounting

/-! A finite sum of conditional redraws. The set of cells charged may be chosen on the input. -/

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

abbrev Group := Finset (Finset Site)
abbrev Score := Sample → ℝ≥0∞

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}


def refresh (s : ℝ) (X : Finset Edge) (v : Score) (ω : Sample) :=
  ∫⁻ ζ, v (replace X ω ζ) ∂law s

theorem refresh_meas (m : Measurable v) (s : ℝ) (X : Finset Edge) :
    Measurable (refresh s X v) :=
  Measurable.lintegral_prod_right (m.comp (measure_replace s X).measurable)

theorem refresh_law (m : Measurable v) (s : ℝ) (X : Finset Edge) :
    (∫⁻ ω, refresh s X v ω ∂law s) = ∫⁻ ω, v ω ∂law s := by
  have t := measure_replace s X
  exact (lintegral_prod _ (m.comp t.measurable).aemeasurable).symm.trans (t.lintegral_comp m)

def size (W : Group) : ℝ≥0∞ := ↑(W.card+1 : ℕ)

def pool (s : ℝ) (W : Group) (v : Score) (ω : Sample) : ℝ≥0∞ :=
  ∑ H ∈ W.powerset, (size W)⁻¹^H.card * refresh s (H.biUnion core) v ω

theorem pool_meas (m : Measurable v) (s : ℝ) (W : Group) :
    Measurable (pool s W v) := Finset.measurable_fun_sum _ fun _ _ =>
  measurable_const.mul (refresh_meas m _ _)

theorem pool_const (W : Group) :
    (∑ H ∈ W.powerset, (size W)⁻¹^H.card) ≤ ENNReal.ofReal (exp 1) := by
  have t := Finset.prod_add_one (f := fun _ => (size W)⁻¹) W
  simp only [Finset.prod_const] at t
  let a := ((W.card:ℝ)+1)⁻¹
  have ha : 0 < a := by unfold a;positivity
  have j : (size W)⁻¹ = ENNReal.ofReal a := by
    unfold a size
    rw [ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_add (by positivity) zero_le_one]
    simp
  rw [← t,j,← ENNReal.ofReal_one,← ENNReal.ofReal_add ha.le zero_le_one,
    ← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans ?_
  unfold a
  rw [← exp_nat_mul,exp_le_exp,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

theorem pool_law (m : Measurable v) (s : ℝ) (W : Group) :
    (∫⁻ ω, pool s W v ω ∂law s) ≤ ENNReal.ofReal (exp 1) * ∫⁻ ω, v ω ∂law s := by
  unfold pool
  rw [lintegral_finsetSum W.powerset fun H _ =>
    (show Measurable (fun ω => (size W)⁻¹^H.card * refresh s (H.biUnion core) v ω) from
      measurable_const.mul (refresh_meas m _ _))]
  simp_rw [lintegral_const_mul _ (refresh_meas m s _),refresh_law m]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (pool_const _) bot_le

theorem pool_select (h : H ⊆ W) (s : ℝ) (v : Score) (ω : Sample) :
    refresh s (H.biUnion core) v ω ≤ size W ^ H.card * pool s W v ω := by
  have a : size W ≠ 0 := by unfold size;positivity
  have e : size W ≠ ∞ := ENNReal.natCast_ne_top _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun H : Group =>
      (size W)⁻¹^H.card * refresh s (H.biUnion core) v ω) (fun _ _ => bot_le)
      (Finset.mem_powerset.mpr h)) bot_le)
  rw [← mul_assoc,← mul_pow,ENNReal.mul_inv_cancel a e,one_pow,one_mul]
end Renewal
end Account
end Room
end Trace
end Toth
