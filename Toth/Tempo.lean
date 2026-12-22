module

public import Toth.Divergence
import Mathlib.Tactic.FieldSimp

/-! Dyadic record widths and their characteristic times. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Transit

theorem scale_eq (s : ℝ) (i : ℕ) : scale s i = (2:ℝ)^i * flux s (2^i) := by
  simp [scale,conductance]

theorem scale_nonneg (s : ℝ) (i : ℕ) : 0 ≤ scale s i := by
  rw [scale_eq]
  exact mul_nonneg (by positivity) (flux_nonneg _ _)

theorem scale_le (s : ℝ) (hs : 0 < s) (i : ℕ) : scale s i ≤ 2^i * s := by
  rw [scale_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (flux_antitone s (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))).trans_eq (flux_one s hs)

theorem scale_succ (s : ℝ) (i : ℕ) : scale s (i+1) ≤ 2 * scale s i := by
  rw [scale_eq,scale_eq,pow_succ',mul_assoc]
  gcongr
  exact flux_antitone s (pow_le_pow_right₀ (by decide) (Nat.le_succ i))

def record (s : ℝ) : ℕ → ℝ
  | 0 => max 1 (scale s 0)
  | i+1 => max (record s i) (scale s (i+1))

theorem record_inc (s : ℝ) : Monotone (record s) :=
  monotone_nat_of_le_succ fun i => by rw [record]; exact le_max_left ..

theorem one_record (s : ℝ) (i : ℕ) : 1 ≤ record s i :=
  (show 1 ≤ record s 0 from le_max_left ..).trans (record_inc s (Nat.zero_le i))

theorem record_pos (s : ℝ) (i : ℕ) : 0 < record s i := one_pos.trans_le (one_record s i)

theorem le_record (s : ℝ) (i : ℕ) : scale s i ≤ record s i := by
  cases i <;> rw [record] <;> exact le_max_right ..

theorem record_succ (s : ℝ) (i : ℕ) : record s (i+1) ≤ 2 * record s i := by
  rw [record]
  exact max_le (by linarith [record_pos s i]) ((scale_succ s i).trans
    (mul_le_mul_of_nonneg_left (le_record s i) (by norm_num)))

theorem record_attained (s : ℝ) (i : ℕ) :
    record s i = 1 ∨ ∃ k ≤ i, record s i = scale s k ∧ record s k = scale s k := by
  induction i with
  | zero =>
    rw [record]
    rcases max_choice (1:ℝ) (scale s 0) with h|h
    · exact .inl h
    exact .inr ⟨0,le_rfl,h,h⟩
  | succ i ih =>
    rcases max_choice (record s i) (scale s (i+1)) with h|h
    · rw [record,h]
      exact ih.imp_right fun ⟨k,hk,he⟩ => ⟨k,by omega,he⟩
    exact .inr ⟨i+1,le_rfl,h,h⟩

def time (s : ℝ) (i : ℕ) := ((2:ℝ)^i)^2 / record s i

theorem time_pos (s : ℝ) (i : ℕ) : 0 < time s i := div_pos (by positivity) (record_pos ..)

theorem record_time (s : ℝ) (i : ℕ) : record s i * time s i = ((2:ℝ)^i)^2 :=
  mul_div_cancel₀ _ (record_pos s i).ne'

theorem time_succ (s : ℝ) (i : ℕ) :
    2 * time s i ≤ time s (i+1) ∧ time s (i+1) ≤ 4 * time s i := by
  have h := record_succ s i
  have hl := record_inc s (Nat.le_succ i)
  have hp := record_pos s i
  have hp' := record_pos s (i+1)
  unfold time
  rw [pow_succ']
  constructor
  · field_simp
    rw [pow_succ' (2:ℝ) i]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ((2:ℝ)^i))]
  field_simp
  rw [pow_succ' (2:ℝ) i]
  nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg ((2:ℝ)^i))]

theorem time_mul (s : ℝ) (i k : ℕ) : 2^k * time s i ≤ time s (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (time_succ _ _).1

theorem time_inc (s : ℝ) : Monotone (time s) :=
  monotone_nat_of_le_succ fun i => (show time s i ≤ 2*time s i by
    linarith [time_pos s i]).trans (time_succ s i).1

theorem time_tendsto (s : ℝ) : Tendsto (time s) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).atTop_mul_const (time_pos s 0))
  simpa using time_mul s 0 n

theorem time_upper (s : ℝ) (i : ℕ) : time s i ≤ 2^(2*i) := by
  rw [mul_comm,pow_mul]
  exact div_le_self (by positivity) (one_record ..)

theorem time_large (s C : ℝ) : ∀ᶠ i in atTop, C * 2^i ≤ (time s i)^2 := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
    (pow_pos (time_pos s 0) 2)
  filter_upwards [h.eventually (eventually_ge_atTop C)] with i hi
  have hm : 2^i * time s 0 ≤ time s i := by simpa using time_mul s 0 i
  calc
    _ ≤ (2^i * time s 0 ^ 2) * 2^i := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = (2^i * time s 0)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by positivity) (time_pos _ _).le) hm _

theorem front_exists (s : ℝ) (j : ℕ) :
    ∃ i, time s i ≤ 2^j ∧ 2^j < time s (i+1) := by
  obtain ⟨k,hk⟩ := ((time_tendsto s).eventually (eventually_gt_atTop ((2:ℝ)^j))).exists
  have e : time s 0 ≤ 2^j := (time_upper s 0).trans (pow_le_pow_right₀ (by norm_num) (by simp))
  obtain ⟨i,hi⟩ : ∃ i, i = Nat.findGreatest (fun i => time s i ≤ 2^j) k := ⟨_,rfl⟩
  have hi' : time s i ≤ 2^j := hi.symm ▸ Nat.findGreatest_spec (P := fun i => time s i ≤ 2^j) (Nat.zero_le k) e
  have lt : i < k := lt_of_not_ge fun h => hk.not_ge ((time_inc s h).trans hi')
  exact ⟨i,hi',lt_of_not_ge (Nat.findGreatest_is_greatest (by omega :
    Nat.findGreatest (fun i => time s i ≤ 2^j) k < i+1) lt)⟩

def front (s : ℝ) (j : ℕ) : ℕ := (front_exists s j).choose

theorem front_le (s : ℝ) (j : ℕ) : time s (front s j) ≤ 2^j :=
  (front_exists s j).choose_spec.1

theorem lt_front_succ (s : ℝ) (j : ℕ) : 2^j < time s (front s j+1) :=
  (front_exists s j).choose_spec.2

theorem le_front {s : ℝ} {j i : ℕ} (h : time s i ≤ 2^j) : i ≤ front s j :=
  le_of_not_gt fun e => (lt_front_succ s j).not_ge ((time_inc s e).trans h)

theorem front_lower (s : ℝ) {j i : ℕ} (hi : 2*i ≤ j) : i ≤ front s j :=
  le_front ((time_upper s i).trans (pow_le_pow_right₀ (by norm_num) hi))

theorem front_succ (s : ℝ) (j : ℕ) : front s (j+1) ≤ front s j+1 := by
  by_contra! h
  have e := (time_succ s (front s j+1)).1.trans ((time_inc s h).trans (front_le s (j+1)))
  rw [pow_succ'] at e
  linarith [lt_front_succ s j]

end Transit
end Toth
