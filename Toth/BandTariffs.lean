module

public import Toth.SetPoint

/-! The time-stretch balance holds with a polynomial number of parameters and an exponentially small conditional error. -/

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
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

namespace Budgeting

open Shell
variable {m n i j t ℓ : ℕ} {x y : ℝ}


def bank (m : ℕ) := denomination ((m:ℝ)^259) 0
def blockStart (m j : ℕ) := (j+1)*m^1600
def bandBase (m : ℕ) := ((m:ℝ)^600000)⁻¹
def bandError (m : ℕ) := ((m:ℝ)^2000000)⁻¹

theorem Base.bank_lower (z : Base s m d) : exp m ≤ (bank m:ℝ) :=
  (exp_le_exp.mpr (z.large (i := 259) (by decide))).trans (denom_low _ le_rfl)

theorem Base.bank_upper (z : Base s m d) : (bank m:ℝ) ≤ exp ((m:ℝ)^260) := by
  apply (denom_cap (R := (m:ℝ)^259) (by positivity) (le_refl 0)).trans
  rw [add_zero,exp_le_exp]
  exact ((z.power 259).add z.c1).up (by decide)

theorem Base.notch (z : Base s m d) :
    4*↑(m^48000 : ℕ)*notchStep m ≤ outerStep m := by
  unfold notchStep outerStep minimum
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ z.step_pos.le
  have u := (z.c4.mul (z.nPower 48000)).exponential z (by decide)
  refine (mul_le_mul_of_nonneg_right u (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith [(z.M.add (z.power 250)).up (j := 255) (by decide)]

theorem Base.rate_budget (z : Base s m d) :
    1 ≤ (bank m:ℝ)*((rate s:ℝ)*notchStep m) := by
  have p := (z.ref (i := 0) (j := 0) (by decide) (by decide)).price
  have l : exp ((m:ℝ)+((m:ℝ)^255+1)) ≤ bank m :=
    (exp_le_exp.mpr ((z.M.add ((z.power 255).add z.c1)).up (j := 259) (by decide))).trans
      (denom_low _ le_rfl)
  have y : 0 < gridStep m := z.step_pos
  unfold notchStep minimum
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (by positivity))
  rw [exp_add,exp_neg]
  convert p using 1
  field_simp

theorem Base.tariff (z : Base s m d) :
    Tariffs s (outerStep m) (notchStep m) (m^48000) (bank m) d := by
  have a : (m:ℝ) ≤ bank m := (z.M.exponential z (by decide)).trans z.bank_lower
  have b : 0 < notchStep m := mul_pos z.step_pos (exp_pos _)
  refine ⟨z.pos,?_,b.le,?_,z.notch,by linarith [z.low],z.exp₁.trans a,z.size,
    z.diam.trans (Nat.cast_le.mp a),z.rate_budget⟩
  · refine (mul_le_of_le_one_right z.step_pos.le ?_).trans z.step_le
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have l := z.le 48000
  refine le_trans (mul_le_mul_of_nonneg_right ?_ b.le) z.notch
  rw [Nat.cast_pow];linarith

theorem log_budget (p : 0 ≤ y) (h : 4*x ≤ y) : x ≤ y*log 2/2 := by
  have g : 1/2 ≤ log 2 := by
    have k := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at k
    linarith
  linarith [mul_le_mul_of_nonneg_left g p]

theorem Base.shift (z : Base s m d) :
    ShiftBudget s m d (m^23500) (m^48000) (bank m) (m^270)
      (outerStep m) (notchStep m) (extreme m) ((m:ℝ)^260) (threshold m) := by
  have a : (m:ℝ) ≤ bank m := (z.M.exponential z (by decide)).trans z.bank_lower
  refine ⟨z.tariff,?_,?_,Nat.cast_le.mp a,by positivity,z.bank_upper,?_⟩
  · rw [← pow_add]
    exact pow_lt_pow_right₀ z.nat (by decide)
  · have e := z.gap_extreme (i := 255) (by decide)
    have : 0 < extreme m := mul_pos z.step_pos (exp_pos _)
    exact (show extreme m ≤ 2*extreme m by linarith).trans e
  apply log_budget (by positivity)
  rw [Nat.cast_pow]
  exact (z.c4.mul (((((z.c89.mul z.dia).mul z.M).add z.c1).mul (z.power 260)).add
    (z.power 8))).up (by decide)


theorem Base.lengths (z : Base s m d) : Lengths (m^23500) 24 (bandBase m) := by
  have u := z.mp
  refine ⟨le_trans z.nat.le (by simpa only [pow_one] using pow_le_pow_right₀ z.nat.le (show 1 ≤ (23500 : ℕ) by decide)),by unfold bandBase;positivity,?_⟩
  rw [windowsWide,bandBase,inv_mul_le_iff₀ (by positivity)]
  have h := (z.c2.mul (((z.c4.mul (z.nPower 23500)).add z.c1).pow 24)).up
    (j := 600000) (by decide)
  linarith

theorem Base.heat (z : Base s m d) : Heat (m^23500) (m^48000) (m^400) 24 (m^1000)
    (m^270) (blockStart m 24) (threshold m) (bandError m) := by
  have a := z.nat
  have b := z.mp
  refine ⟨?_,by positivity,?_,by unfold bandError;positivity,?_⟩
  · rw [← pow_mul,← pow_add]
    exact pow_lt_pow_right₀ a (by decide)
  · apply log_budget (by positivity)
    rw [Nat.cast_pow]
    have k : Level m 1 (log 2) := z.tiny (log_nonneg (by norm_num))
      (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
    exact (z.c4.mul ((z.power 8).add k)).up (by decide)
  rw [bandError,le_mul_inv_iff₀ (by positivity)]
  have r : Level m (1+1600) (blockStart m 24) := by
    change Level m (1+1600) ((↑(25*m^1600 : ℕ)):ℝ)
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact z.c25.mul (z.nPower _)
  apply le_trans _ (exp_le_exp.mpr (show (m:ℝ) ≤ threshold m from z.large (by decide)))
  norm_num only [Nat.cast_ofNat]
  exact (((z.c24.mul r).mul ((z.nPower 48000).mul z.E)).mul
    (z.power 2000000)).exponential z (by decide)


end Budgeting
end Renewal
end Account
end Room
end Trace
end Toth
