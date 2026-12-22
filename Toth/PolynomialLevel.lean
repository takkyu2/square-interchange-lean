module

public import Toth.Canopy

/-! Polynomial estimates used to choose one set of wall and interior scales. All exponents are fixed independently of the observation domain. -/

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


structure Base (s : ℝ) (m d : ℕ) : Prop where
  pos : 0 < s
  low : 128 ≤ (m:ℝ)
  size : 1 ≤ d
  diam : d ≤ m
  parts : Toth.pieces s ≤ m
  time : 1 ≤ (m:ℝ)*Toth.rate s
  tilt : |Shell.extra s 1| ≤ m
  exp₁ : exp 1 ≤ m
  enough : ∀ i : ℕ, i ≤ 4000000 → (m:ℝ)^i < exp m

/-- Keep the exponent symbolic in the limit and the ordered-field calculation. -/
theorem power_below_exp (i : ℕ) : ∀ᶠ m : ℕ in atTop, (m:ℝ)^i < exp m := by
  have r : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [r.eventually (eventually_gt_atTop 0),
    ((Real.tendsto_exp_div_pow_atTop i).comp r).eventually (eventually_gt_atTop 1)]
    with m a g
  have o := (lt_div_iff₀ (pow_pos (show (0:ℝ) < m from a) i)).mp g
  rwa [one_mul] at o

theorem all_powers_below_exp (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ i : ℕ, i ≤ N → (m:ℝ)^i < exp m := by
  filter_upwards [power_below_exp N,eventually_ge_atTop 1] with m h hm i hi
  exact lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hm : (1:ℝ) ≤ m) hi) h

theorem bases (s : ℝ) (hs : 0 < s) : ∀ᶠ m : ℕ in atTop, ∀ d, 1 ≤ d → d ≤ m → Base s m d := by
  have h : 0 < (rate s:ℝ) := by rw [rate_eq s hs];unfold pieces;positivity
  have r : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [r.eventually (eventually_ge_atTop 128),eventually_ge_atTop (pieces s),
    r.eventually (eventually_ge_atTop (1/(rate s:ℝ))),
    r.eventually (eventually_ge_atTop |Shell.extra s 1|),
    r.eventually (eventually_ge_atTop (exp 1)),
    all_powers_below_exp 4000000] with m k p a b f g
  exact fun _ i j => ⟨hs,k,i,j,p,(div_le_iff₀ h).mp a,b,f,g⟩

structure Level (m i : ℕ) (x : ℝ) : Prop where
  two : 2 ≤ (m:ℝ)
  nn : 0 ≤ x
  cap : x ≤ (m:ℝ)^i

theorem Level.raise (u : Level m i x) (g : i ≤ j) : Level m j x :=
  ⟨u.two,u.nn,u.cap.trans (pow_le_pow_right₀ (by linarith [u.two]) g)⟩

theorem Level.up (u : Level m i x) (g : i ≤ j) : x ≤ (m:ℝ)^j := (u.raise g).cap

theorem Level.mul (u : Level m i x) (v : Level m j y) : Level m (i+j) (x*y) :=
  ⟨u.two,mul_nonneg u.nn v.nn,by
    rw [pow_add]
    exact mul_le_mul u.cap v.cap v.nn (by positivity)⟩

theorem Level.add (u : Level m i x) (v : Level m j y) : Level m (max i j+1) (x+y) := by
  refine ⟨u.two,add_nonneg u.nn v.nn,?_⟩
  rw [pow_succ]
  exact (add_le_add (u.up (le_max_left ..)) (v.up (le_max_right ..))).trans
    (by rw [← mul_two];gcongr;exact u.two)

theorem Level.pow (u : Level m i x) (n : ℕ) : Level m (i*n) (x^n) :=
  ⟨u.two,pow_nonneg u.nn _,by rw [pow_mul];exact pow_le_pow_left₀ u.nn u.cap _⟩

theorem Level.exponential (q : Base s m d) (v : Level m i x) (g : i ≤ 4000000) : x ≤ exp m :=
  v.cap.trans (q.enough i g).le

theorem Base.two (z : Base s m d) : 2 ≤ (m:ℝ) := by linarith [z.low]
theorem Base.one (z : Base s m d) : 1 ≤ (m:ℝ) := by linarith [z.low]
theorem Base.mp (z : Base s m d) : 0 < (m:ℝ) := zero_lt_one.trans_le z.one
theorem Base.nat (z : Base s m d) : 1 < m := Nat.one_lt_cast (α := ℝ) |>.mp (by linarith [z.low])

theorem Base.power (z : Base s m d) (i : ℕ) : Level m i ((m:ℝ)^i) :=
  ⟨z.two,by positivity,le_rfl⟩

theorem Base.tiny (z : Base s m d) (a : 0 ≤ x) (b : x ≤ 128) : Level m 1 x :=
  ⟨z.two,a,by rw [pow_one];exact b.trans z.low⟩

theorem Base.M (z : Base s m d) : Level m 1 m := ⟨z.two,by positivity,by simp⟩
theorem Base.dia (z : Base s m d) : Level m 1 d :=
  ⟨z.two,by positivity,by rw [pow_one];exact Nat.cast_le.mpr z.diam⟩
theorem Base.P (z : Base s m d) : Level m 1 (pieces s) :=
  ⟨z.two,by positivity,by rw [pow_one];exact Nat.cast_le.mpr z.parts⟩
theorem Base.E (z : Base s m d) : Level m 1 (exp 1) :=
  ⟨z.two,by positivity,by simpa using z.exp₁⟩

theorem Base.c1 (z : Base s m d) : Level m 1 1 :=
  z.tiny (by norm_num) (by norm_num)
theorem Base.c2 (z : Base s m d) : Level m 1 2 :=
  z.tiny (by norm_num) (by norm_num)
theorem Base.c3 (z : Base s m d) : Level m 1 3 :=
  z.tiny (by norm_num) (by norm_num)
theorem Base.c4 (z : Base s m d) : Level m 1 4 :=
  z.tiny (by norm_num) (by norm_num)
theorem Base.c6 (z : Base s m d) : Level m 1 6 :=
  z.tiny (by norm_num) (by norm_num)
theorem Base.c8 (z : Base s m d) : Level m 1 8 :=
  z.tiny (by norm_num) (by norm_num)
theorem Base.c24 (z : Base s m d) : Level m 1 24 :=
  z.tiny (by norm_num) (by norm_num)
theorem Base.c25 (z : Base s m d) : Level m 1 25 :=
  z.tiny (by norm_num) (by norm_num)
theorem Base.c89 (z : Base s m d) : Level m 1 89 :=
  z.tiny (by norm_num) (by norm_num)
theorem Base.c100 (z : Base s m d) : Level m 1 100 :=
  z.tiny (by norm_num) (by norm_num)

theorem Base.nPower (z : Base s m d) (i : ℕ) : Level m i ((↑(m^i : ℕ)):ℝ) :=
  by rw [Nat.cast_pow];exact z.power _

theorem Base.le (z : Base s m d) (i : ℕ) : 1 ≤ (m:ℝ)^i := one_le_pow₀ z.one

theorem Base.increasing (z : Base s m d) (e : i ≤ j) : (m:ℝ)^i ≤ (m:ℝ)^j :=
  pow_le_pow_right₀ z.one e

theorem Base.large (z : Base s m d) (e : 1 ≤ i) : (m:ℝ) ≤ (m:ℝ)^i := z.M.up e

theorem Base.work (z : Base s m d) (i : ℕ) :
    Level m (i+6) (labor m d (m^i)) := by
  simp only [labor,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  exact ((z.c2.mul z.dia).mul
    (z.M.add (z.M.add ((z.M.mul z.M).mul (z.power i))))).raise (by omega)

theorem Base.cost (z : Base s m d) (i : ℕ) :
    Level m (2*i+12) (ceilingCost m d (m^i)) := by
  have v := ((((z.c89.mul z.dia).mul z.M).add (z.M.mul z.M))).add
    ((z.M.mul ((z.M.mul (z.nPower i)).add z.c1)).mul (z.c2.mul (z.work i)))
  simp only [ceilingCost,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact v.raise (by omega)


end Budgeting
end Renewal
end Account
end Room
end Trace
end Toth
