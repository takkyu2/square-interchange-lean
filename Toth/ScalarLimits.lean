module

public import Toth.FeePowers

/-! Remove integer divisions using the lower powers of the free index and bound the combined truncation price. -/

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
namespace Layout

open Budgeting Billing

variable {k i j l m r : ℕ} {s : ℝ} {u v w a b : ℤ} {D A B : Finset Site}
  {x y z p q : Site} {C : Set Site} {ω ξ : Sample}

variable {L : Lattice k D} {σ τ : Site → Fin (k+1)}

open Real
variable {e : Edge} {a₀ a₁ : Fin (k+1)}

variable {h : ℕ} {t : ℝ} {F J : Finset Edge}
open Pace

variable {W H Y G Z : Group} {X : Set Sample} {d : ℕ} {a' : ℝ} {I : Type*} {f : Site → I}


variable {g : Garden.Gauge} {U V I₀ B₀ : Finset Site} {R N : ℕ}

open Garden


open Filter
variable {u₀ M n : ℕ} {c₁ c₂ : ℝ}

namespace Family

variable {a : ℕ}


theorem allow_mul (x : Family s g a k N M) (n : ℕ) :
    allowance g n * a^73 ≤ n := by
  have z : 102401 ≤ a := le_trans (by decide) x.big
  have t : 0 < a := Nat.zero_lt_of_lt x.basic.nat
  have h : allowance g n * g.b ≤ 102401*g.l^2*n := Nat.div_mul_le_self _ _
  rw [x.seeds,x.scale] at h
  apply le_of_mul_le_mul_right _ (show 0 < a^11 by positivity)
  calc
    _ = allowance g n * a^84 := by ring
    _ ≤ _ := h
    _ ≤ a*(a^5)^2*n := by gcongr
    _ = n*a^11 := by ring

theorem allow_le (x : Family s g a k N M) (n : ℕ) : allowance g n ≤ n :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.zero_lt_of_lt x.basic.nat))).trans (x.allow_mul n)

theorem exit_mul (x : Family s g a k N M) (n : ℕ) :
    exitLimit g n * a^5 ≤ 2*n := by rw [← x.scale];exact Nat.div_mul_le_self _ _

theorem exit_le (_x : Family s g a k N M) (n : ℕ) : exitLimit g n ≤ 2*n := Nat.div_le_self ..

theorem space_le (x : Family s g a k N M) (n : ℕ) :
    (spaceCost g n:ℝ) ≤ ((4*(g.w:ℝ)+17)^2+2) * n := by
  have e : spaceCost g n ≤ ((4*g.w+17)^2+2)*n := by
    rw [spaceCost,add_mul,mul_comm _ n]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (x.allow_le _)) (x.exit_le n)
  exact_mod_cast e

theorem trim_power (x : Family s g a k N M) (n : ℕ) :
    (totalKeys g s k:ℝ) * (spaceCost g n:ℝ) * (exp (-(N:ℝ)) * a) ≤ n := by
  have e := ((x.local_count.mul x.space_factor).mul x.basic.M).exponential x.basic (by decide)
  have v : a ≤ N := by rw [x.cap];exact Nat.le_self_pow (by decide) _
  have l := e.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr v))
  rw [Real.exp_neg]
  calc
    _ ≤ (totalKeys g s k:ℝ) * (((4*(g.w:ℝ)+17)^2+2) * n) * ((exp (N:ℝ))⁻¹ * a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (x.space_le n) (by positivity)) (by positivity)
    _ = ((totalKeys g s k:ℝ) * ((4*(g.w:ℝ)+17)^2+2) * a) * (exp (N:ℝ))⁻¹ * n := by ring
    _ ≤ 1 * (n:ℝ) := mul_le_mul_of_nonneg_right ((mul_inv_le_iff₀ (exp_pos _)).mpr
      (by rw [one_mul];exact l)) (by positivity)
    _ = _ := one_mul _

theorem one_plus (x : Family s g a k N M) :
    1 + KeyEdit.price s N 6 ≤ expFee (exp (-(N:ℝ)) * a) := by
  rw [KeyEdit.price]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left x.factor bot_le)).trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (exp_pos _).le,add_comm,
    ← ENNReal.ofReal_one,← ENNReal.ofReal_add (by positivity) zero_le_one]
  exact ENNReal.ofReal_le_ofReal (Real.add_one_le_exp _)

theorem trim_bound (x : Family s g a k N M) (n : ℕ) : trimFee s g k N n ≤ expFee n := by
  rw [trimFee,exteriorFactor,← pow_mul]
  refine (pow_le_pow_left₀ bot_le x.one_plus _).trans ?_
  rw [expFee_pow,Nat.cast_mul]
  exact expFee_mono (x.trim_power n)

theorem exterior_le (x : Family s g a k N M) : exteriorFactor s g k N ≤ expFee 1 := by
  have e := (x.local_count.mul x.basic.M).exponential x.basic (by decide)
  have v : a ≤ N := by rw [x.cap];exact Nat.le_self_pow (by decide) _
  have l := e.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr v))
  refine (pow_le_pow_left₀ bot_le x.one_plus _).trans ?_
  rw [expFee_pow,Real.exp_neg,← mul_assoc,mul_right_comm]
  exact expFee_mono ((mul_inv_le_iff₀ (exp_pos _)).mpr (by rw [one_mul];exact l))

theorem ordinary_le (x : Family s g a k N M) :
    ordinaryFactor s g k N ≤ expFee ((a:ℝ)^52) := by
  rw [ordinaryFactor,payment_eq (le_trans (by decide) x.regular.level)]
  refine (mul_le_mul_of_nonneg_right x.exterior_le bot_le).trans ?_
  rw [← expFee_add]
  exact expFee_mono (x.basic.c1.add x.gates).cap

theorem switch_le (x : Family s g a k N M) :
    switchFee s g k N ≤ expFee ((a:ℝ)^53) := by
  have t : expFee (-(g.b:ℝ)) ≤ expFee ((a:ℝ)^52) :=
    expFee_mono (le_trans (neg_nonpos.mpr (by positivity)) (by positivity))
  exact (add_le_add x.ordinary_le t).trans ((expFee_factor _).trans
    (expFee_mono ((x.basic.power 52).add x.basic.c1).cap))

theorem finish_eq (x : Family s g a k N M) (d : ℕ) :
    closingFee g.m k d = expFee (d*(log ((g.m:ℝ)+2)+gateCharge g.m k)) := by
  have h : ((g.m+2:ℕ):ℝ≥0∞) = expFee (log ((g.m:ℝ)+2)) := by
    rw [expFee,Real.exp_log (by positivity),ENNReal.ofReal_add (by positivity) (by positivity)]
    simp
  rw [closingFee,Nat.cast_pow,h,payment_eq (le_trans (by decide) x.regular.level),
    expFee_pow,expFee_pow,← expFee_add,mul_add]

end Family

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
