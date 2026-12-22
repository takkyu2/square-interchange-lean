module

public import Toth.Dyadic
import Mathlib.Tactic.FieldSimp

/-! Extending inverse summability from comparable widths to every dyadic scale. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Dyadic

open Real

def toll (s : ℝ) (i : ℕ) := 1 / scale s i

def selected (s : ℝ) (u w i : ℕ) := if good s u w i then toll s i else 0

variable {s : ℝ} {u w i j n : ℕ}

theorem toll_pos (h : Growing s) (i : ℕ) : 0 < toll s i :=
  one_div_pos.mpr (h.scale_pos _)

theorem selected_nonneg (h : Growing s) (u w i : ℕ) : 0 ≤ selected s u w i :=
  ite_nonneg (toll_pos h _).le le_rfl

theorem toll_shift (h : Growing s) (i k : ℕ) : toll s i ≤ 2^k * toll s (i+k) := by
  have e : scale s (i+k) ≤ 2^k * scale s i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact (Transit.scale_succ _ _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  rw [toll,toll,← mul_div_assoc,div_le_div_iff₀ (h.scale_pos _) (h.scale_pos _),
    one_mul,mul_one]
  exact e

theorem charge_next (h : Growing s) (u w i : ℕ) (hn : 1 ≤ n) (he : u+w ≤ n) :
    toll s i ≤ (1/2) * toll s (i+4*n) +
      2^(4*n) * ∑ k ∈ Finset.range (4*n+1), selected s u w (i+k) := by
  have ha := toll_pos h (i+4*n)
  have hb : 0 ≤ ∑ k ∈ Finset.range (4*n+1), selected s u w (i+k) :=
    Finset.sum_nonneg fun _ _ => selected_nonneg h ..
  rcases le_or_gt (toll s i) (1/2 * toll s (i+4*n)) with hx|hx
  · exact hx.trans (le_add_of_nonneg_right (by positivity))
  have hv : scale s i ≤ 2 * scale s (i+4*n) := by
    rw [toll,toll,← mul_div_assoc,div_lt_div_iff₀ (h.scale_pos _) (h.scale_pos _)] at hx
    linarith
  have loge := log_le_log (h.scale_pos _) hv
  rw [log_mul (by norm_num) (h.scale_pos _).ne'] at loge
  have e := h.loss_le (show i ≤ i+4*n by omega)
  push_cast at e
  have small : loss s (i+4*n) - loss s i ≤ 100000*(n:ℝ) := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      show (1:ℝ) ≤ n by exact_mod_cast hn]
  obtain ⟨k,hk,hg⟩ := get_good h u w i hn he small
  have hi := Finset.single_le_sum (f := fun k => selected s u w (i+k))
    (fun _ _ => selected_nonneg h ..) hk
  rw [selected,ite_eq_left hg] at hi
  apply le_add_of_nonneg_of_le (by positivity)
  apply (toll_shift h i k).trans
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    hi (toll_pos h _).le (by positivity)

theorem contract_sum {f g : ℕ → ℝ} {L : ℕ} (hf : ∀ i, 0 ≤ f i)
    (hb : BddAbove (range f)) (hg : Summable g) (hn : ∀ i, 0 ≤ g i)
    (e : ∀ i, f i ≤ 1/2 * f (i+L) + g i) : Summable f := by
  obtain ⟨C,hC⟩ := hb
  refine summable_of_sum_range_le (c := L*C + 2*∑' i, g i) hf fun n => ?_
  have h := Finset.sum_le_sum (s := Finset.range n) fun i _ => e i
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at h
  have sh := shifts f 0 n L
  simp only [zero_add,Finset.sum_sub_distrib] at sh
  have hc : ∑ k ∈ Finset.range L, f (n+k) ≤ L * C := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range L) (fun k _ => hC (mem_range_self (n+k)))
  linarith only [h,sh,hc,hg.sum_le_tsum (Finset.range n) (fun i _ => hn i),
    Finset.sum_nonneg (s := Finset.range L) (f := f) (fun i _ => hf i)]

theorem resistance_of_selected (h : Growing s) (H : Summable (selected s u w)) :
    Resistance (scale s) := by
  let n := u+w+1
  have htop : Tendsto (toll s) atTop (𝓝 0) := by
    unfold toll
    simpa only [one_div,Pi.inv_def] using h.top.inv_tendsto_atTop
  have hs : Summable fun i => ∑ k ∈ Finset.range (4*n+1), selected s u w (i+k) :=
    summable_sum fun k _ => (summable_nat_add_iff k).mpr H
  refine ⟨h.scale_pos,contract_sum (f := toll s) (L := 4*n) (fun _ => (toll_pos h _).le)
    htop.bddAbove_range (hs.mul_left (2^(4*n))) (fun _ => ?_)
    (fun i => charge_next h u w i (by unfold n; omega) (by unfold n; omega))⟩
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => selected_nonneg h ..)

theorem tails_summable {q : ℕ → ℝ} (hq : Antitone q) (hn : ∀ i, 0 ≤ q i) (b : ℕ) :
    Summable fun i => q i - q (i+b) := by
  refine summable_of_sum_range_le (c := ∑ i ∈ Finset.range b, q i)
    (fun i => sub_nonneg.mpr (hq (by omega))) (fun n => ?_)
  have eq := shifts q 0 n b
  simp only [zero_add,Finset.sum_sub_distrib] at eq ⊢
  linarith only [eq,Finset.sum_nonneg (s := Finset.range b) (f := fun i => q (n+i))
    (fun _ _ => hn _)]

theorem compare_eventually {f g : ℕ → ℝ} (hg : Summable g)
    (hn : ∀ i, 0 ≤ f i) (h : ∀ᶠ i in atTop, f i ≤ g i) : Summable f := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  exact (summable_nat_add_iff m).mp (((summable_nat_add_iff m).mpr hg).of_nonneg_of_le
    (fun _ => hn _) (fun _ => hm _ (by omega)))

end Dyadic
end Toth
