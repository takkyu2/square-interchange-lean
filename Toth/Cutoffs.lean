module

public import Toth.Ladder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Time, volume, period and mark cutoffs on each rung. The external clock time is fixed. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


def vol (r : ℕ) := (2:ℝ)^(2*r)
def slack (j : ℕ) := ((2:ℝ)^(6*span j))⁻¹
def start (j : ℕ) := 2^(j+9*span j)
def ceiling (j : ℕ) := 2^(j+12*span j)

variable {s t : ℝ} {A M L j r i b : ℕ} {w : ℕ → ℝ}

theorem vol_pos (r : ℕ) : 0 < vol r := by unfold vol; positivity
theorem vol_mono : Monotone vol :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.mul_le_mul_left _ h)

theorem slack_pos (j : ℕ) : 0 < slack j := by unfold slack; positivity
theorem slack_one (j : ℕ) : slack j ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem slack_cube (j : ℕ) : slack j = tinyCost j ^ 3 := by
  rw [slack,tinyCost,inv_pow,← pow_mul]
  congr 2
  omega

theorem slack_sq (j : ℕ) : slack j ≤ tinyCost j ^ 2 := by
  rw [slack,tinyCost,inv_pow,← pow_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

theorem Room.min_scale (h : Room s A M j r) : 18*span j ≤ r := by
  have t := h.small
  rw [radius_add] at t
  have g := h.large
  omega

theorem Room.aux (h : Room s A M j r) : 1 ≤ slack j * vol r := by
  rw [slack,inv_mul_eq_div,one_le_div (by positivity),vol]
  exact pow_le_pow_right₀ (by norm_num) (by have := h.min_scale; omega)

theorem Room.vol_le (h : Room s A M j r) : vol r ≤ (2:ℝ)^j :=
  pow_le_pow_right₀ (by norm_num) (by have := h.right; omega)

theorem Room.time (h : Room s A M j r) (hm : 4 ≤ M) (ht : (2:ℝ)^(j+1) ≤ t) :
    vol r/t ≤ slack j := by
  have h0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  rw [slack,← one_div,div_le_div_iff₀ h0 (by positivity),one_mul,vol,← pow_add]
  have e : 8*span j ≤ 2*M*span j := Nat.mul_le_mul_right _ (by omega)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 2*r+6*span j ≤ j+1 from by have := h.right; omega)).trans ht

theorem Room.outlay (h : Room s A M j r) (hw : ∀ n, 0 ≤ w n) (hs : Summable w) :
    w r ≤ Bands.outlay s (A+12) w j := outlay_scale hw hs h.near

theorem Room.period (h : Room s A M j r) (hw : ∀ n, 0 ≤ w n) (hb : b ≤ ceiling j) :
    Cycles.lengths s (Cycles.band (slack j^2*vol r) b) ≤ Bands.outlay s (A+12) w j := by
  refine outlay_length hw fun n hn => ?_
  obtain ⟨hp,ha,hb'⟩ := hn
  have e : 2*r ≤ Nat.log 2 n + 12*span j := by
    have g : 12*span j ≤ 2*r := by have := h.min_scale; omega
    have hq : (2:ℝ)^(2*r-12*span j) ≤ n := by
      rw [pow_sub₀ _ (by norm_num) g]
      rw [slack,vol,inv_pow,← pow_mul,inv_mul_eq_div,
        show 6*span j*2 = 12*span j by omega] at ha
      exact ha
    have := Nat.le_log_of_pow_le (by decide : 1 < 2)
      (show 2^(2*r-12*span j) ≤ n by exact_mod_cast hq)
    omega
  have f : Nat.log 2 n ≤ j+12*span j := by
    have u := (Nat.pow_log_le_self 2 hp.ne').trans (hb'.trans hb)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp u
  have k := h.small
  rw [radius_add] at k
  have a := h.left
  unfold Bands.near
  rw [radius_add]
  omega


theorem mark_power (ht : 1 ≤ t) (hb : 0 < b) :
    (1-t⁻¹)^b ≤ t/b := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  have hk : 0 ≤ 1-t⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)
  have h : 1-t⁻¹ ≤ (1+t⁻¹)⁻¹ := by
    rw [← one_div (1+t⁻¹),le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg t⁻¹]
  refine (pow_le_pow_left₀ hk h _).trans ?_
  rw [inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have e := one_add_mul_le_pow (show -2 ≤ t⁻¹ by have := inv_pos.mpr hp; linarith) b
  have := mul_le_mul_of_nonneg_left e hp.le
  have g : t*(1+b*t⁻¹) = t+b := by field_simp
  linarith

theorem start_pos (j : ℕ) : 0 < start j := by unfold start; positivity

theorem wait_le (ht : t ≤ (2:ℝ)^(j+2)) (hb : start j ≤ b) :
    2*t/b ≤ slack j := by
  have h0 := (start_pos j).trans_le hb
  rw [slack,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
    (by positivity)).trans (le_trans ?_ (Nat.cast_le.mpr hb))
  rw [← pow_succ',← pow_add,start,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) (by have := span_pos j; omega)

theorem no_mark_le (ht : 1 ≤ t) (ht' : t ≤ (2:ℝ)^(j+2)) (hb : start j ≤ b) :
    (1-t⁻¹)^b ≤ slack j :=
  (mark_power ht ((start_pos _).trans_le hb)).trans
    ((div_le_div_of_nonneg_right (show t ≤ 2*t by linarith) (Nat.cast_nonneg _)).trans
      (wait_le ht' hb))

def allot (j C i : ℕ) := start j + i*C*2^j

theorem allot_mono (j C : ℕ) : Monotone (allot j C) :=
  fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) _

theorem allot_grow (h : Room s A M j r) (C i : ℕ) :
    allot j C i + C*2^(2*r) ≤ allot j C (i+1) := by
  unfold allot
  rw [Nat.succ_mul i C,Nat.add_mul,Nat.add_assoc]
  have := h.right
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*r ≤ j by omega))) _) _

theorem allot_bound (P C : ℕ) : ∀ᶠ j in atTop, allot j C (depth P j+1) ≤ ceiling j := by
  filter_upwards [span_small ((P+1)*C)] with j hj
  have hsp := span_pos j
  have g : (depth P j+1)*C ≤ j+1 := by
    unfold depth
    nlinarith [Nat.mul_le_mul_right C hsp]
  have f : (depth P j+1)*C ≤ 2^(9*span j) :=
    g.trans ((span_above j).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right (2^j) f) (start j)).trans ?_
  unfold start ceiling
  rw [← pow_add,Nat.add_comm (9*span j),← two_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Bands
end Marks
end Toth
