module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! A scalar entropy bound for the second change of density in the reader inequality. -/

@[expose] public section

namespace Toth

namespace Readers

open Finset Function Real

noncomputable section

def entropy (x : ℝ) := x * log x - x + 1

theorem entropy_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt entropy (log x) x := by
  have h := (((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')).sub
    (hasDerivAt_id' x)).add_const 1
  change HasDerivAt (fun y => y * log y - y + 1) (log x) x
  simpa [mul_inv_cancel₀ hx.ne'] using h

theorem entropy_small {x : ℝ} (hx : 0 < x) (h : x ≤ 1) :
    (1-x)^2 ≤ 2 * entropy x := by
  let f (y : ℝ) := 2 * entropy y - (1-y)^2
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt f (2 * log y - 2 * (y-1)) y := by
    have ht := ((entropy_deriv hy).const_mul 2).sub
      (((hasDerivAt_id' y).const_sub 1).pow 2)
    convert ht using 1
    simp
    ring
  have hm : AntitoneOn f (Set.Ioc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    · exact fun y hy => (hd y hy.1).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y (interior_subset hy).1).differentiableAt.differentiableWithinAt
    intro y hy
    have hp := (interior_subset hy).1
    rw [(hd y hp).deriv]
    linarith [log_le_sub_one_of_pos hp]
  have h1 : f 1 = 0 := by simp [f,entropy]
  exact sub_nonneg.mp (h1 ▸ hm ⟨hx,h⟩ ⟨one_pos,le_rfl⟩ h)

theorem entropy_large {x : ℝ} (h : 1 ≤ x) :
    x⁻¹ + x - 2 ≤ 2 * entropy x := by
  let f (y : ℝ) := 2 * entropy y - (y⁻¹ + y - 2)
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt f (2 * log y + (y⁻¹)^2 - 1) y := by
    have ht := ((entropy_deriv hy).const_mul 2).sub
      ((((hasDerivAt_id' y).inv hy.ne').add (hasDerivAt_id' y)).sub_const 2)
    convert ht using 1
    simp only [inv_pow,div_eq_mul_inv]
    ring
  have hm : MonotoneOn f (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    intro y hy
    have hp : 0 < y := interior_subset hy
    rw [(hd y hp).deriv]
    linarith [one_sub_inv_le_log_of_pos hp,sq_nonneg (1-y⁻¹)]
  have h1 : f 1 = 0 := by norm_num [f,entropy]
  exact sub_nonneg.mp (h1 ▸ hm one_pos (zero_lt_one.trans_le h) h)

/-- Reciprocal above one and its tangent below one. -/
def tilt (x : ℝ) : ℝ := if x ≤ 1 then 2 - x else x⁻¹

theorem tilt_pos {x : ℝ} (hx : 0 < x) : 0 < tilt x := by
  unfold tilt
  split
  · linarith
  exact inv_pos.mpr hx

theorem tilt_lower {x : ℝ} (hx : 0 < x) : 2 ≤ tilt x + x := by
  unfold tilt
  split
  · linarith
  apply (mul_le_mul_iff_right₀ hx).mp
  rw [mul_add,mul_inv_cancel₀ hx.ne']
  nlinarith [sq_nonneg (1-x)]

theorem loss_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ -log (x * tilt x) := by
  apply neg_nonneg.mpr
  apply log_nonpos (mul_pos hx (tilt_pos hx)).le
  unfold tilt
  split
  · nlinarith [sq_nonneg (1-x)]
  rw [mul_inv_cancel₀ hx.ne']

theorem tilt_bound {x : ℝ} (hx : 0 < x) :
    x * -log (x * tilt x) + (tilt x + x - 2) ≤ 2 * entropy x := by
  unfold tilt
  split
  next h =>
    apply le_trans _ (entropy_small hx h)
    have p : 0 < 2 - x := by linarith
    have e := one_sub_inv_le_log_of_pos (mul_pos hx p)
    have z := mul_le_mul_of_nonneg_left e (mul_pos hx p).le
    rw [mul_sub,mul_one,mul_inv_cancel₀ (mul_pos hx p).ne'] at z
    have y := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1-x))
    apply (mul_le_mul_iff_right₀ p).mp
    linarith only [z,y]
  next h =>
    rw [mul_inv_cancel₀ hx.ne',Real.log_one,neg_zero,mul_zero,zero_add]
    exact entropy_large (le_of_not_ge h)

end

end Readers
end Toth
