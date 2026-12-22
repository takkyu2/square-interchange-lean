module

public import Toth.ScalarLimits

/-! Separate the allowance, the charges per boundary crossing and the single activation cost. -/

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


def perRoom (s : ℝ) (g : Gauge) (k N M : ℕ) : ℝ :=
  ((3*M*(1+2*log (4*(g.w:ℝ)+17)) + (M:ℝ)*33*log 2) +
    (((patchSize k:ℝ)+M*33)*Staging.edgeRate s g.m N + k*(25+(M:ℝ)*33*(8*M)))) +
  ((overhead s k + (M:ℝ)*66*commandCharge g.m k) + log (alphabet g.w))

theorem perRoom_bound (x : Family s g a k N M) : Level a 113 (perRoom s g k N M) := by
  have y := x.basic
  have c := y.tiny (x := 33) (by norm_num) (by norm_num)
  have z := y.tiny (x := 66) (by norm_num) (by norm_num)
  have t := x.log_level y.c2 (by norm_num) (by decide)
  have r := x.ML.mul c
  have d := ((y.c3.mul x.ML).mul (y.c1.add (y.c2.mul x.log_pad))).add (r.mul t)
  have g₁ := (x.patch_level.add r).mul x.edge
  have g₂ := x.kL.mul (y.c25.add (r.mul (y.c8.mul x.ML)))
  have g₃ := x.extra.add ((x.ML.mul z).mul x.commands)
  exact (d.add (g₁.add g₂)).add (g₃.add x.log_shape)

def perTail (s : ℝ) (g : Gauge) (k : ℕ) : ℝ := 25*k + overhead s k + log (alphabet g.w)

theorem perTail_bound (x : Family s g a k N M) : Level a 113 (perTail s g k) :=
  ((((x.basic.c25.mul x.kL).add x.extra).add x.log_shape)).raise (by decide)

theorem decompose (s : ℝ) (g : Gauge) (k N M n : ℕ) :
    workCost s g k N M n + shapeCost g n =
      perRoom s g k N M * allowance g n + (k:ℝ)*(n/g.l:ℕ) +
        M*commandCharge g.m k + 2 - discount k n := by
  unfold workCost lineFee regionFee setupFee fieldPrice inputPrice labelFee shapeCost perRoom
  push_cast
  ring

theorem decompose_tail (s : ℝ) (g : Gauge) (k n : ℕ) :
    shapeCost g n + tailPrice s k (allowance g n) n =
      perTail s g k * allowance g n + 2 - discount k n := by
  unfold shapeCost tailPrice inputPrice perTail
  ring

theorem scaled (x : Family s g a k N M) (d : Level a 113 c₁) (n : ℕ) :
    c₁ * allowance g n ≤ (a:ℝ)^40 * n := by
  have p := mul_le_mul_of_nonneg_right d.cap (Nat.cast_nonneg (α := ℝ) (allowance g n))
  refine p.trans ?_
  rw [show (a:ℝ)^113 = (a:ℝ)^40*a^73 by ring,mul_assoc,mul_comm _ (allowance g n:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast x.allow_mul n) (by positivity)

theorem scaled_exit (x : Family s g a k N M) (n : ℕ) :
    exitLimit g n * (log ((g.m:ℝ)+2)+gateCharge g.m k) ≤ 2 * ((a:ℝ)^47*n) := by
  refine (mul_le_mul_of_nonneg_left x.finishing.cap (Nat.cast_nonneg _)).trans ?_
  have l : (exitLimit g n:ℝ)*a^5 ≤ 2*n := by exact_mod_cast x.exit_mul n
  linarith only [mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ (a:ℝ)^47 by positivity)]

theorem scaled_floor (x : Family s g a k N M) (n : ℕ) :
    (k:ℝ) * (n/g.l:ℕ) ≤ (a:ℝ)^43*n := by
  have l : ((n/g.l:ℕ):ℝ)*a^5 ≤ n := by
    exact_mod_cast (show (n/g.l)*a^5 ≤ n from by rw [← x.scale];exact Nat.div_mul_le_self _ _)
  rw [x.width,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ (a:ℝ)^43 by positivity)]

theorem fixed_bound (x : Family s g a k N M) (v : g.b ≤ n) :
    M * commandCharge g.m k ≤ n := by
  rw [x.seeds] at v
  exact ((x.ML.mul x.commands).up (j := 84) (by decide)).trans (by exact_mod_cast v)

theorem dominates (x : Family s g a k N M) (n : ℕ) :
    20 * ((a:ℝ)^47*n) ≤ discount k n := by
  have b : (5120:ℝ) ≤ a := by exact_mod_cast le_trans (by decide) x.big
  rw [discount,x.width,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ (a:ℝ)^47*n by positivity)]

theorem combined (x : Family s g a k N M) (v : g.b ≤ n) :
    n + workCost s g k N M n + exitLimit g n*(log ((g.m:ℝ)+2)+gateCharge g.m k) +
      shapeCost g n ≤ -2*(n:ℝ) := by
  have z := x.basic
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast x.regular.start.trans_le v
  have t := Nat.cast_nonneg (α := ℝ) n
  linarith only [decompose s g k N M n,x.scaled x.perRoom_bound n,x.scaled_floor n,
    x.scaled_exit n,x.fixed_bound v,x.dominates n,p,mul_le_mul_of_nonneg_right (z.le 47) t,
    mul_le_mul_of_nonneg_right (z.increasing (show 40 ≤ 47 by decide)) t,
    mul_le_mul_of_nonneg_right (z.increasing (show 43 ≤ 47 by decide)) t]

theorem decay (x : Family s g a k N M) : Decay g s k := by
  intro n v
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast x.regular.start.trans_le v
  have t := Nat.cast_nonneg (α := ℝ) n
  rw [decompose_tail]
  linarith only [x.dominates n,p,x.scaled x.perTail_bound n,
    mul_le_mul_of_nonneg_right (x.basic.le 47) t,
    mul_le_mul_of_nonneg_right (x.basic.increasing (show 40 ≤ 47 by decide)) t]

theorem drops (x : Family s g a k N M) : Drops s g k N M := by
  intro n v
  rw [fileFee,x.finish_eq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (x.trim_bound n) bot_le)
    bot_le).trans ?_
  rw [← expFee_add,← expFee_add,← expFee_add,← add_assoc]
  exact expFee_mono (x.combined v)

end Family

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
