module

public import Toth.RateFamily

/-! Bound all log factors and local costs by explicit powers of the free index. -/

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


theorem log_level (x : Family s g a k N M) (b : Level a i c₁) (p : 1 ≤ c₁) (d : i ≤ 4000000) :
    Level a 1 (log c₁) := by
  refine ⟨x.basic.two,log_nonneg p,?_⟩
  rw [pow_one,← exp_le_exp,exp_log (zero_lt_one.trans_le p)]
  exact b.exponential x.basic d

theorem log_m (x : Family s g a k N M) : Level a 1 (log g.m) :=
  x.log_level x.mL (x.basic.one.trans (Nat.cast_le.mpr x.a_m)) (by decide)

theorem log_more (x : Family s g a k N M) : Level a 1 (log ((g.m:ℝ)+2)) :=
  x.log_level (x.mL.add x.basic.c2) (by linarith [Nat.cast_nonneg (α := ℝ) g.m]) (by decide)

theorem wide (x : Family s g a k N M) : Level a 614402 g.w := by
  rw [x.distance,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  exact (x.basic.c100.mul (x.mL.pow 1600)).add x.basic.c2

theorem pad (x : Family s g a k N M) : Level a 614404 (4*(g.w:ℝ)+17) :=
  (x.basic.c4.mul x.wide).add (x.basic.tiny (by norm_num) (by norm_num))

theorem log_pad (x : Family s g a k N M) : Level a 1 (log (4*(g.w:ℝ)+17)) :=
  x.log_level x.pad (by linarith [Nat.cast_nonneg (α := ℝ) g.w]) (by decide)

theorem log_shape (x : Family s g a k N M) : Level a 1 (log (alphabet g.w)) := by
  have y := x.basic
  have u : (1:ℝ) ≤ alphabet g.w := by exact_mod_cast alphabet_pos g.w
  refine x.log_level (i := 3686443) ?_ u ?_
  · simp only [alphabet,Garden.letters,Garden.reach,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
      Nat.cast_one,Nat.cast_ofNat]
    have l := (y.c4.mul x.wide).add (y.tiny (x := 16) (by norm_num) (by norm_num))
    exact ((((y.c2.mul (y.c3.mul l)).add y.c1).pow 2).pow 3).mul y.c2
  decide

theorem patch_level (x : Family s g a k N M) : Level a 102 (patchSize k) := by
  have y := x.basic
  simp only [patchSize,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  have z := ((y.tiny (x := 28) (by norm_num) (by norm_num)).mul x.kL).add y.c1
  exact (y.tiny (by norm_num) (by norm_num)).mul ((z.pow 2).mul y.c4)

theorem extra (x : Family s g a k N M) : Level a 105 (overhead s k) := by
  have h : Level a 1 |Shell.extra s 1| := ⟨x.basic.two,abs_nonneg _,by rw [pow_one];exact x.basic.tilt⟩
  exact ((x.basic.P.mul x.patch_level).mul h).add x.basic.c1

theorem edge (x : Family s g a k N M) : Level a 7 (Staging.edgeRate s g.m N) := by
  have z : Level a 1 20001 := by exact_mod_cast x.level (i := 20001) (by decide)
  exact x.basic.P.mul (((x.basic.c2.mul x.NL).add x.basic.c1).mul (z.mul x.log_m))

theorem gates (x : Family s g a k N M) : Level a 51 (gateCharge g.m k) := by
  have h := x.level (i := 12000000) (by decide)
  simp only [gateCharge,Nat.cast_mul]
  exact (h.mul ((x.level (i := 56) (by decide)).mul x.kL)).mul x.log_m

theorem commands (x : Family s g a k N M) : Level a 52 (commandCharge g.m k) :=
  (x.basic.c2.mul x.log_m).add x.gates

theorem finishing (x : Family s g a k N M) : Level a 52 (log ((g.m:ℝ)+2)+gateCharge g.m k) :=
  x.log_more.add x.gates

theorem local_count (x : Family s g a k N M) : Level a 1228861 (totalKeys g s k) := by
  have z := ((x.basic.c2.mul (x.basic.c100.mul (x.mL.pow 1600))).add x.basic.c1).pow 2
  have r := z.mul (x.basic.P.mul x.rim)
  simp only [totalKeys,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  exact r.raise (by decide)

theorem space_factor (x : Family s g a k N M) :
    Level a 1228809 ((4*(g.w:ℝ)+17)^2+2) := (x.pad.pow 2).add x.basic.c2

end Family

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
