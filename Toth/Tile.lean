module

public import Toth.Cutoffs
public import Toth.ShortVariance
public import Toth.Realization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Normalized closed and open cubic profiles on dyadic squares. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


def cell (i : ℕ) : Finset Site :=
  Finset.Ico (0:ℤ) (2^i) ×ˢ Finset.Ico (0:ℤ) (2^i)

def S (s : ℝ) (i b : ℕ) := Cycles.closed s (cell i) b / vol i ^ 3
def T (s t : ℝ) (i : ℕ) := cubic s t (cell i)

variable {s t d e : ℝ} {A M j r i b : ℕ} {x : Site}

theorem cell_mem : x ∈ cell i ↔ 0 ≤ x.1 ∧ x.1 < 2^i ∧ 0 ≤ x.2 ∧ x.2 < 2^i := by
  simp only [cell,Finset.mem_product,Finset.mem_Ico,and_assoc]

theorem cell_ne (i : ℕ) : (cell i).Nonempty :=
  ⟨0,cell_mem.mpr ⟨le_rfl,pow_pos (by norm_num) _,le_rfl,pow_pos (by norm_num) _⟩⟩

theorem cell_card (i : ℕ) : (cell i).card = 2^(2*i) := by
  rw [cell,card_product,Int.card_Ico,sub_zero,mul_comm 2 i,pow_mul,pow_two]
  rw [show (2:ℤ)^i = ↑(2^i:ℕ) by norm_cast,Int.toNat_natCast]

theorem cell_vol (i : ℕ) : ((cell i).card:ℝ) = vol i := by
  rw [cell_card,vol]
  push_cast
  rfl

theorem cell_dist (h : x ∈ cell i) : sqDist 0 x ≤ 2*vol i := by
  obtain ⟨a,b,c,d⟩ := cell_mem.mp h
  have u (m : ℤ) (hm : 0 ≤ m) (hmi : m < 2^i) : (m:ℝ)^2 ≤ vol i := by
    rw [vol,mul_comm 2 i,pow_mul]
    exact pow_le_pow_left₀ (by exact_mod_cast hm) (by exact_mod_cast hmi.le) _
  simpa [sqDist,two_mul] using add_le_add (u _ a b) (u _ c d)

theorem S_nn (s : ℝ) (i b : ℕ) : 0 ≤ S s i b :=
  div_nonneg (Cycles.closed_nn ..) (pow_nonneg (vol_pos _).le _)

theorem S_one (s : ℝ) (i b : ℕ) : S s i b ≤ 1 := by
  rw [S,← cell_vol]
  exact div_le_one_of_le₀ (Cycles.closed_bound ..) (by positivity)

theorem S_le : S s i b ≤ d^3 ↔ Cycles.closed s (cell i) b ≤ ((cell i).card * d)^3 := by
  rw [S,div_le_iff₀ (pow_pos (vol_pos _) _),cell_vol,mul_pow,mul_comm]

theorem S_length {l : ℕ} (h : b ≤ l) (s : ℝ) (i : ℕ) : S s i b ≤ S s i l :=
  div_le_div_of_nonneg_right (Cycles.closed_mono h ..) (pow_nonneg (vol_pos i).le _)

theorem T_nn (s t : ℝ) (i : ℕ) : 0 ≤ T s t i :=
  integral_nonneg fun w => expect_nonneg fun x _ => (portion_range s _ x w).1

theorem T_one (s t : ℝ) (i : ℕ) : T s t i ≤ 1 := by
  let u := avg (cell i) (portion s (cell i))
  have h : Integrable u (joint s t) := avg_integrable fun x _ => portion_integrable ..
  have u1 (w) : u w ≤ 1 := Finset.expect_le (cell_ne i) fun x _ => (portion_range ..).2
  simpa only [integral_const,probReal_univ,one_smul,T,cubic,u] using
    integral_mono h (integrable_const 1) u1

theorem Room.points (h : Room s A M j r) (ht : (2:ℝ)^(j+1) ≤ t)
    (hx : x ∈ cell r) : sqDist 0 x ≤ t := by
  refine (cell_dist hx).trans ?_
  rw [pow_succ'] at ht
  exact (mul_le_mul_of_nonneg_left h.vol_le (by norm_num : (0:ℝ) ≤ 2)).trans ht

theorem Room.occupation (h : Room s A M j r) (hs : 0 < s) (hm : 4 ≤ M)
    (ht : t ∈ Set.Icc (2^(j+1):ℝ) (2^(j+2))) (hd : 0 < d)
    (h1 : tinyCost j ≤ d) (h2 : 2*d ≤ e) (h3 : Cycles.price*d^2 ≤ e^2)
    (h4 : T s t r ≤ e^2) (h5 : S s r (start j) ≤ d^3)
    (h6 : Cycles.lengths s (Cycles.band (slack j ^ 2 * vol r) (start j)) ≤ d) :
    Occupation s t (cell r) e := by
  have ht' := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans ht.1
  have hp := h.time hm ht.1
  have hv : vol r ≤ d*t := by
    have g : slack j ≤ tinyCost j := by
      unfold slack tinyCost
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (div_le_iff₀ (zero_lt_one.trans_le ht')).mp (hp.trans (g.trans h1))
  refine ⟨by linarith,cell_ne r,fun _ => h.points ht.1,Finset.expect_le (cell_ne r) (fun x hx => ?_),
    ?_,h4⟩
  · refine (cell_dist hx).trans ?_
    have u := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans ht')
    exact le_trans (by linarith : 2*vol r ≤ e*t)
      (mul_le_mul_of_nonneg_left (scale4_ge s ht') (by linarith))
  refine le_trans (Cycles.frequency_scale hs ht' (cell_ne r) (slack_pos j) (slack_one j)
    (by rw [cell_vol]; exact h.aux) (by rw [cell_vol]; exact hp)
    (no_mark_le ht' ht.2 le_rfl) hd ((slack_sq _).trans
      (pow_le_pow_left₀ (tiny_pos _).le h1 _))
    (by rw [cell_vol]; exact h6) (S_le.mp h5)) h3
end Bands
end Marks
end Toth
