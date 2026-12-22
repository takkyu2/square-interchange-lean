module

public import Toth.Profiles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! §4. A linear upper bound on K i already contradicts finite resistance. -/

public section

open Filter Set

namespace Toth

variable {D B : ℝ → ℝ} {K U a : ℕ → ℝ} {C : ℝ}

theorem Envelope.step (h : Envelope D U) (hC : 1 ≤ C)
    (hb : ∀ j : ℕ, ∀ t ∈ Icc (2^j : ℝ) (2^(j+1)), B t ≤ C * U j)
    (ha : ∀ j, 0 ≤ a j)
    (hd : ∀ j, ∀ t ∈ Icc (2^(j+1) : ℝ) (2^(j+2)),
      DifferentiableAt ℝ D t ∧ |t * deriv D t| ≤ a j * B t) (j : ℕ) :
    U (j+2) ≤ (1 + C * a j) * U (j+1) := by
  have hc : 0 < C := by linarith
  have hu : 0 < U (j+1) := lt_of_lt_of_le zero_lt_one (h.one _)
  have hj := ha j
  let x := (2 : ℝ)^(j+1)
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have xp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have he : (2 : ℝ)^(j+2) = x * 2 := pow_succ _ _
  have base : U (j+1) ≤ (1 + C * a j) * U (j+1) :=
    le_mul_of_one_le_left hu.le (by simpa using mul_nonneg hc.le hj)
  refine h.least _ _ ((h.one _).trans base) ?_
  intro t ht
  rcases le_total t x with htx | hxt
  · exact (h.bound _ _ ⟨ht.1, htx⟩).trans base
  have diff : ∀ y ∈ Icc x (2^(j+2) : ℝ), DifferentiableAt ℝ D y :=
    fun y hy => (hd j y hy).1
  have bd : ∀ y ∈ Icc x (2^(j+2) : ℝ), ‖deriv D y‖ ≤ a j * (C * U (j+1)) / x := by
    intro y hy
    have y0 := xp.trans_le hy.1
    rw [Real.norm_eq_abs, le_div_iff₀ xp, mul_comm]
    calc
      _ ≤ y * |deriv D y| := mul_le_mul_of_nonneg_right hy.1 (abs_nonneg _)
      _ = |y * deriv D y| := by rw [abs_mul, abs_of_pos y0]
      _ ≤ a j * B y := (hd j y hy).2
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb _ y hy) hj
  have h₁ : 1 + D x ≤ U (j+1) := h.bound _ _ ⟨hx, le_rfl⟩
  have tx : ‖t - x‖ ≤ x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxt)]
    linarith [ht.2]
  have change := (convex_Icc x (2^(j+2) : ℝ)).norm_image_sub_le_of_norm_deriv_le
    diff bd (left_mem_Icc.mpr (hxt.trans ht.2)) ⟨hxt, ht.2⟩
  have h₂ : D t - D x ≤ a j * (C * U (j+1)) := calc
    _ ≤ ‖D t - D x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ _ := change
    _ ≤ a j * (C * U (j+1)) / x * x := mul_le_mul_of_nonneg_left tx (by positivity)
    _ = _ := div_mul_cancel₀ _ xp.ne'
  linarith

theorem Envelope.log_bound (h : Envelope D U) (hC : 1 ≤ C)
    (ha : ∀ j, 0 ≤ a j)
    (step : ∀ j, U (j+2) ≤ (1 + C * a j) * U (j+1)) (j : ℕ) :
    Real.log (U (j+1)) ≤ Real.log (U 1) + C * ∑ k ∈ Finset.range j, a k := by
  have hc : 0 < C := by linarith
  have hu : ∀ i, 0 < U i := fun i => zero_lt_one.trans_le (h.one i)
  induction j with
  | zero => simp
  | succ j ih =>
    have aj := ha j
    have p : 0 < 1 + C * a j := by positivity
    have inc := Real.log_le_log (hu _) (step j)
    rw [Real.log_mul p.ne' (hu _).ne'] at inc
    rw [Finset.sum_range_succ]
    linarith [Real.log_le_sub_one_of_pos p]

theorem Resistance.no_linear (h : Resistance K) (A : ℝ)
    (bound : ∀ i : ℕ, K i ≤ A * (i + 1)) : False := by
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine (h.finite.mul_left A).of_nonneg_of_le (fun i => by positivity) ?_
  intro i
  push_cast
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (h.pos i), one_mul]
  exact bound i

theorem incompatible (hr : Resistance K) (hf : Speed K D B)
    (hv : Variation K D B) : False := by
  obtain ⟨U, h, C, hC, hk, hb⟩ := hf
  obtain ⟨a, ha, hd, little⟩ := hv
  have hc : 0 < C := by linarith
  have hu : ∀ i, 0 < U i := fun i => zero_lt_one.trans_le (h.one i)
  have lg := h.log_bound hC ha (h.step hC hb ha hd)
  obtain ⟨b, sum⟩ := little (1 / (2*C)) (by positivity)
  let M := 2 * (Real.log C + Real.log (U 1) + C * b)
  apply hr.no_linear (Real.exp M)
  intro i
  let R := C * U (2*i+1)
  have r : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC (h.one _)
  have ub : ∀ k ≤ i, K k ≤ R := fun k hki => hk _ _ (by omega)
  have s := mul_le_mul_of_nonneg_left (sum i R r ub) hc.le
  have he : C * (1 / (2*C)) = 1/2 := by field_simp
  rw [mul_add, ← mul_assoc, he] at s
  have lr : Real.log R = Real.log C + Real.log (U (2*i+1)) :=
    Real.log_mul hc.ne' (hu _).ne'
  have q : Real.log R ≤ M + Real.log (i + 1) := by
    dsimp [M]
    linarith [lg (2*i)]
  apply (ub i le_rfl).trans
  rw [← Real.exp_log (zero_lt_one.trans_le r)]
  calc
    _ ≤ _ := Real.exp_le_exp.mpr q
    _ = _ := by rw [Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < i+1)]

/-- Conditional composition only. Each input refers to the same strip and
the same stopped moments. -/
theorem zero_of_estimates (s : ℝ) (K : ℕ → ℝ)
    (lower : 0 < theta s → Resistance K)
    (fast : 0 < theta s → Resistance K → Speed K (diffusion s) (fourth s))
    (bands : 0 < theta s → Resistance K → Variation K (diffusion s) (fourth s)) :
    theta s = 0 := by
  apply le_antisymm _ ENNReal.toReal_nonneg
  by_contra! hp
  have hr := lower hp
  exact incompatible hr (fast hp hr) (bands hp hr)

end Toth
