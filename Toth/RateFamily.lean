module

public import Toth.BridgeCost

/-! A polynomial family of parameters. The free index tends to infinity independently of the observation window. -/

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


def patternGauge (a : ℕ) : Gauge :=
  let m := (a^48)^8
  ⟨m,100*m^1600+2,m^1600/1000000,a^84,a^94,a^5⟩

structure Family (s : ℝ) (g : Gauge) (a k N M : ℕ) : Prop where
  big : 1000000000000 ≤ a
  basic : Base s a 1
  fixed : M ≤ a
  factor : KeyEdit.allowance s 6 ≤ a
  width : k = a^48
  cap : N = a^2
  count : g.m = k^8
  distance : g.w = 100*g.m^1600+2
  cells : g.K = g.m^1600/1000000
  seeds : g.b = a^84
  heavy : g.h = a^94
  scale : g.l = a^5
  norm : Normal s k k g.h g.m

namespace Family

set_option exponentiation.threshold 4000

variable {a : ℕ}

theorem level (x : Family s g a k N M) {i : ℕ} (h : i ≤ 1000000000000) :
    Level a 1 i := ⟨x.basic.two,by positivity,by rw [pow_one];exact Nat.cast_le.mpr (h.trans x.big)⟩

theorem kL (x : Family s g a k N M) : Level a 48 k := by
  rw [x.width];exact x.basic.nPower _

theorem mL (x : Family s g a k N M) : Level a 384 g.m := by
  rw [x.count,Nat.cast_pow]
  exact x.kL.pow 8

theorem NL (x : Family s g a k N M) : Level a 2 N := by
  rw [x.cap];exact x.basic.nPower _

theorem ML (x : Family s g a k N M) : Level a 1 M :=
  ⟨x.basic.two,by positivity,by rw [pow_one];exact Nat.cast_le.mpr x.fixed⟩

theorem a_k (x : Family s g a k N M) : a ≤ k := by
  rw [x.width];exact Nat.le_self_pow (by decide) _

theorem k_m (x : Family s g a k N M) : k ≤ g.m := by
  rw [x.count];exact Nat.le_self_pow (by decide) _

theorem a_m (x : Family s g a k N M) : a ≤ g.m := x.a_k.trans x.k_m

theorem budget (x : Family s g a k N M) : 160*g.w ≤ a*g.K := by
  have t : 1000000 ≤ g.m^1600 := (le_trans (by decide) x.big).trans
    (x.a_m.trans (Nat.le_self_pow (Nat.succ_ne_zero 1599) g.m))
  have y := x.cells
  have b : g.m^1600 ≤ 2000000*g.K := by omega
  have z : 1 ≤ g.K := by omega
  have w := Nat.mul_le_mul_right g.K x.big
  rw [x.distance]
  omega

theorem regular (x : Family s g a k N M) : Garden.Regular g := by
  have j := x.big
  have h : 2 ≤ a := by omega
  have o : 0 < a := by omega
  have i := x.a_m
  have b : a ≤ g.m^1600 := i.trans (Nat.le_self_pow (Nat.succ_ne_zero 1599) g.m)
  refine ⟨h.trans i,x.distance.ge,by rw [x.cells];exact Nat.mul_div_le _ _,
    by rw [x.cells];omega,by rw [x.seeds];positivity,?_,?_,by rw [x.scale];positivity,?_⟩
  · rw [x.seeds,x.heavy]
    exact (Nat.mul_le_mul_right _ h).trans (by
      rw [← pow_succ'];exact Nat.pow_le_pow_right o (by decide))
  · rw [x.heavy,x.count,x.width,← pow_mul]
    exact Nat.pow_le_pow_right o (by decide)
  rw [x.scale,x.seeds,x.heavy]
  calc
    _ ≤ a^5 * (a*g.K) * a^84 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ x.budget)
    _ = a^90 * g.K := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right o (by decide))

theorem rim (x : Family s g a k N M) : Level a 51 (4*(28*(k:ℝ)+1)) := by
  have t := x.basic
  exact t.c4.mul (((t.tiny (by norm_num) (by norm_num) (x := 28)).mul x.kL).add t.c1)

theorem ext (x : Family s g a k N M) : exteriorLoad s k N ≤ a^54 := by
  have y := ((x.basic.P.mul x.rim).mul x.NL).cap
  unfold exteriorLoad
  exact_mod_cast y

theorem tuning (x : Family s g a k N M) : FitsGauge g s k N := by
  have z := x.basic
  have o := x.basic.nat.le
  have t : exteriorLoad s k N + 9*g.h ≤ k^2 := by
    have i : Level a 54 (exteriorLoad s k N) :=
      ⟨z.two,by positivity,by exact_mod_cast x.ext⟩
    have y := (i.add ((z.tiny (x := 9) (by norm_num) (by norm_num)).mul (z.nPower 94))).cap
    rw [x.heavy,show k^2 = a^96 by rw [x.width,← pow_mul]]
    exact_mod_cast y
  have l : exteriorLoad s k N ≤ g.m := (Nat.le_add_right _ _).trans (t.trans x.norm.sq)
  have m := x.regular.level
  have b : 10 ≤ g.m := (le_trans (by decide) x.big).trans x.a_m
  have u (r : ℕ) (j : r ≠ 0) : exteriorLoad s k N + 9*g.m^r ≤ g.m^(r+1) := by
    have h := l.trans (Nat.le_self_pow j _)
    rw [pow_succ']
    exact le_trans (by omega : _ ≤ 10*g.m^r) (Nat.mul_le_mul_right _ b)
  exact ⟨x.regular,t,x.norm.sq,u 59 (by decide),
    (u 2900 (by decide)).trans (Nat.pow_le_pow_right (by omega) (by decide))⟩

theorem ready (x : Family s g a k N M) : ReadyRates s g k N M := by
  have j := x.big
  have o := x.basic.nat.le
  have u : a ≤ N := by rw [x.cap];exact Nat.le_self_pow (by decide) _
  have e : N ≤ k := by rw [x.cap,x.width];exact Nat.pow_le_pow_right o (by decide)
  refine ⟨x.basic.pos,x.norm,x.tuning,by omega,e.trans x.k_m,x.fixed.trans u,?_⟩
  rw [x.seeds]
  exact_mod_cast (x.rim.mul x.ML).up (j := 84) (by decide)

end Family

set_option exponentiation.threshold 4000 in
theorem family_eventually (s : ℝ) (hs : 0 < s) (M : ℕ) :
    ∀ᶠ a : ℕ in atTop, Family s (patternGauge a) a (a^48) (a^2) M := by
  have v := (tendsto_pow_atTop (show 48 ≠ (0:ℕ) by decide) :
    Tendsto (fun a : ℕ => a^48) atTop atTop)
  obtain ⟨n,w⟩ := exists_nat_gt (KeyEdit.allowance s 6).toReal
  have l : KeyEdit.allowance s 6 ≤ n := by
    rw [← ENNReal.ofReal_toReal (KeyEdit.allowance_ne_top s hs 6)]
    exact (ENNReal.ofReal_le_ofReal w.le).trans (ENNReal.ofReal_natCast _).le
  filter_upwards [v.eventually (normal_exists s hs),bases s hs,eventually_ge_atTop M,
    eventually_ge_atTop n,eventually_ge_atTop 1000000000000] with a b u m p y
  have x := u 1 le_rfl (by omega)
  have j : a^94 ≤ (a^48)^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right x.nat.le (by decide)
  have f := b _ j
  have d : 1 ≤ log ((a^48:ℕ):ℝ) := by
    rw [← exp_le_exp,Real.exp_log (by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt x.nat))]
    exact x.exp₁.trans (Nat.cast_le.mpr (Nat.le_self_pow (by decide) _))
  refine ⟨y,x,m,l.trans (Nat.cast_le.mpr p),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨by positivity,f.base,f.size,?_⟩⟩
  change (↑((a^48)^8:ℕ):ℝ) * 4 * (↑(a^48:ℕ) + ↑(a^48:ℕ)*↑(a^94:ℕ)) ≤ _
  refine le_trans ?_ f.guard
  have e := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (a^48)) d
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right e
    (Nat.cast_nonneg _))) (by positivity)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
