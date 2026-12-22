module

public import Toth.Budget
public import Toth.Bridge
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

/-! Logarithmic windows in the time exponent with a correction from the observed conductance. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


def span (j : ℕ) := Nat.log 2 (j+1)+1
def extra (s : ℝ) (j : ℕ) := ⌈log (record s (j/2))/1000⌉₊
def radius (s : ℝ) (A j : ℕ) := A * span j + extra s j
def near (s : ℝ) (A j n : ℕ) :=
  j ≤ 2*n ∧ j ≤ n+2*radius s A j ∧ n ≤ j+2*radius s A j

variable {i j k n A : ℕ} {s R : ℝ}

theorem span_pos (j : ℕ) : 1 ≤ span j := Nat.succ_pos _
theorem span_mono : Monotone span :=
  fun _ _ h => Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right h _)) _

theorem span_above (j : ℕ) : j+1 < 2^(span j) := Nat.lt_pow_succ_log_self (by decide) _

theorem span_below (j : ℕ) : 2^(span j) ≤ 2*(j+1) := by
  rw [span,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

theorem span_top : Tendsto span atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k)] with j hj
  by_contra! e
  have := (span_above j).trans_le (Nat.pow_le_pow_right (by decide) e.le)
  omega

theorem log_lb : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem span_log (j : ℕ) : (span j:ℝ) ≤ 1 + 2*log (j+1) := by
  let k := Nat.log 2 (j+1)
  have h := log_le_log (by positivity : (0:ℝ) < 2^k)
    (show (2:ℝ)^k ≤ j+1 by exact_mod_cast Nat.pow_log_le_self 2 (by omega : j+1 ≠ 0))
  rw [log_pow] at h
  change ((k+1:ℕ):ℝ) ≤ _
  push_cast
  nlinarith only [h,mul_le_mul_of_nonneg_left log_lb (Nat.cast_nonneg k)]

theorem square_pow (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ' 2 n]
    nlinarith

theorem span_small (A : ℕ) : ∀ᶠ j in atTop, A * span j ≤ j := by
  filter_upwards [span_top.eventually (eventually_ge_atTop (2*A+4))] with j hj
  have := (square_pow (span j) (by omega)).trans (span_below j)
  nlinarith

theorem record_log (s : ℝ) (k : ℕ) :
    log (record s k) ≤ k + log (record s 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := log_le_log (record_pos s (k+1)) (record_succ s k)
    rw [log_mul (by norm_num) (record_pos ..).ne'] at h
    push_cast
    linarith [Dyadic.log_two_le]

theorem extra_small (s : ℝ) : ∀ᶠ j in atTop, 100 * extra s j ≤ j := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1000+log (record s 0)))] with j hj
  have h := Nat.ceil_lt_add_one
    (div_nonneg (log_nonneg (one_record s (j/2))) (by norm_num : (0:ℝ) ≤ 1000))
  have e := record_log s (j/2)
  have je : (↑(j/2):ℝ) ≤ (j:ℝ) := by exact_mod_cast (show j/2 ≤ j by omega)
  exact_mod_cast (show (100:ℝ)*(extra s j:ℝ) ≤ j by unfold extra; linarith)

theorem radius_small (s : ℝ) (A : ℕ) : ∀ᶠ j in atTop, 50 * radius s A j ≤ j := by
  filter_upwards [span_small (100*A),extra_small s] with j h k
  rw [Nat.mul_assoc] at h
  unfold radius
  omega

theorem recorded (hR : 1 ≤ R) (h : ∀ k ≤ i, scale s k ≤ R) : record s i ≤ R := by
  rcases record_attained s i with e|⟨k,hk,e,_⟩
  · exact e.le.trans hR
  exact e.le.trans (h _ hk)

theorem radius_mono (s : ℝ) (A : ℕ) : Monotone (radius s A) := by
  intro i j hij
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (span_mono hij)) (Nat.ceil_mono ?_)
  exact div_le_div_of_nonneg_right (log_le_log (record_pos ..) (record_inc s
    (Nat.div_le_div_right hij))) (by norm_num)


theorem span_twice (i : ℕ) : (span (2*i) : ℝ) ≤ 3 + 2*log (i+1) := by
  have h := log_le_log (by positivity : (0:ℝ) < 2*i+1)
    (by linarith : 2*(i:ℝ)+1 ≤ 2*(i+1))
  rw [log_mul (by norm_num) (by positivity)] at h
  have e := span_log (2*i)
  push_cast at e
  linarith [Dyadic.log_two_le]

def multiple (A : ℕ) : ℝ := 16*(A+1:ℝ)

theorem multiple_pos (A : ℕ) : 0 < multiple A := by unfold multiple; positivity

theorem count_prefix (A n : ℕ) (hR : 1 ≤ R) (h : ∀ k ≤ i, scale s k ≤ R) :
    (↑((range (2*i)).filter (fun j => near s A j n)).card:ℝ) ≤
      multiple A * (1+(log (i+1)+log R)) := by
  let D := radius s A (2*i)
  have sub : (range (2*i)).filter (fun j => near s A j n) ⊆ Finset.Icc (n-2*D) (n+2*D) := by
    intro j hj
    obtain ⟨hj,_,a,b⟩ := mem_filter.mp hj
    have hv : radius s A j ≤ D := radius_mono s A (mem_range.mp hj).le
    exact Finset.mem_Icc.mpr (by omega)
  have u : ((range (2*i)).filter (fun j => near s A j n)).card ≤ 4*D+1 := by
    apply (Finset.card_le_card sub).trans
    rw [Nat.card_Icc]
    omega
  have hk : (extra s (2*i):ℝ) ≤ log R + 1 := by
    unfold extra
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hh := Nat.ceil_lt_add_one
      (div_nonneg (log_nonneg (one_record s i)) (by norm_num : (0:ℝ) ≤ 1000))
    linarith [log_le_log (record_pos ..) (recorded hR h),log_nonneg hR]
  refine le_trans (Nat.cast_le.mpr u) ?_
  unfold D radius multiple
  push_cast
  have a := log_nonneg hR
  have b := log_nonneg (show 1 ≤ (i:ℝ)+1 by simp)
  nlinarith only [a,b,Nat.cast_nonneg (α := ℝ) A,hk,
    mul_le_mul_of_nonneg_left (span_twice i) (Nat.cast_nonneg A),
    mul_nonneg (Nat.cast_nonneg A) a,mul_nonneg (Nat.cast_nonneg A) b]

theorem count_finite (s : ℝ) (A i n : ℕ) :
    ((range (2*i)).filter (fun j => near s A j n)).card ≤ 2*n+1 := by
  rw [← card_range (2*n+1)]
  exact Finset.card_le_card fun j hj => mem_range.mpr
    (Nat.lt_succ_of_le (mem_filter.mp hj).2.1)

end Bands
end Marks
end Toth
