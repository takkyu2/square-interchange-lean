module

public import Toth.Resistance
import Mathlib.Tactic.FieldSimp

/-! Finding comparison scales for the fast traversal recursion. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Dyadic

open Real

/-- A definite fraction returns before reaching a fixed multiple of the width. -/
def Fold (s : ℝ) (u w : ℕ) : Prop :=
  ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, good s u w i →
    loss s i + c ≤ loss s (i+d)

variable {s : ℝ} {u w i m n : ℕ}

theorem Fold.gap (h : Growing s) (f : Fold s u w) (B : ℝ) :
    ∃ L : ℕ, ∀ᶠ a in atTop, loss s a + B ≤ loss s (a+L) := by
  obtain ⟨d,c,hc,hf⟩ := f
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  let n := u+w+1
  let b := 4*n+d
  have step (a : ℕ) (ha : N ≤ a) : loss s a + min c 1 ≤ loss s (a+b) := by
    rcases le_or_gt (loss s (a+4*n)-loss s a) (100000*(n:ℝ)) with he|he
    · obtain ⟨k,hk,hg⟩ := get_good h u w a (n := n) (by unfold n;omega) (by unfold n;omega) he
      rw [Finset.mem_range] at hk
      exact (add_le_add (h.mono (Nat.le_add_right a k)) (min_le_left c (1:ℝ))).trans
        ((hN _ (by omega) hg).trans (h.mono (by unfold b;omega)))
    apply le_trans _ (h.mono (show a+4*n ≤ a+b by unfold b;omega))
    linarith [min_le_right c (1:ℝ),show (1:ℝ) ≤ n by
      exact_mod_cast (show 1 ≤ n by unfold n;omega)]
  obtain ⟨k,hk⟩ := exists_nat_gt (B / min c 1)
  refine ⟨k*b,eventually_atTop.mpr ⟨N,fun a ha => ?_⟩⟩
  have reps (j : ℕ) : loss s a + j*min c 1 ≤ loss s (a+j*b) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,Nat.cast_succ]
      linarith [step (a+j*b) (by omega)]
  exact (add_le_add_right ((div_lt_iff₀ (lt_min hc one_pos)).mp hk).le _).trans (reps k)

theorem Fold.small (h : Growing s) (f : Fold s u w) {ε : ℝ} (he : 0 < ε) :
    ∃ L M : ℕ, ∀ a b : ℕ, M ≤ a → a+L ≤ b →
      flux s (2^b) / flux s (2^a) ≤ ε := by
  obtain ⟨L,hL⟩ := f.gap h (-log ε)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hL
  refine ⟨L,M,fun a b ha hb => ?_⟩
  have e := (hM a ha).trans (h.mono hb)
  rw [← log_le_log_iff (div_pos (h.pos _) (h.pos _)) he,log_div (h.pos _).ne' (h.pos _).ne']
  unfold loss at e
  linarith

theorem many_large (h : Growing s) (res : Resistance (scale s)) (u w : ℕ)
    {C : ℝ} (hc : 0 < C) :
    ∀ᶠ q : ℕ in atTop, ∀ i : ℕ, 4*q ≤ i →
      loss s i - loss s (i-3*q) ≤ 100000 * (q:ℝ) →
      ∃ m : ℕ, i ≤ m+2*q ∧ m+q ≤ i ∧ good s u w m ∧ C*q ≤ scale s m := by
  have lim := tendsto_sum_nat_add (toll s)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (lim.eventually
    (gt_mem_nhds (by positivity : 0 < 1/(2*C))))
  filter_upwards [eventually_ge_atTop (M+u+w+1)] with q hq
  intro i hi he
  let a := i-2*q
  let G := group s u w a q
  have many : q ≤ 2*G.card := enough h (by unfold a;omega) (by unfold a;omega) he
  by_contra! no
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have low (k : ℕ) (hk : k ∈ G) : 1/(C*q) ≤ toll s (k+a) := by
    obtain ⟨hf,hg⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_range] at hf
    rw [Nat.add_comm k,toll]
    exact one_div_le_one_div_of_le (h.scale_pos _) (no (a+k)
      (by unfold a;omega) (by unfold a;omega) hg).le
  have hs : Summable (toll s) := res.finite
  have tot := ((summable_nat_add_iff a).mpr hs).sum_le_tsum G (fun _ _ => (toll_pos h _).le)
  have strict : (∑ k ∈ G, (1 : ℝ)/(C*q)) < 1/(2*C) :=
    lt_of_le_of_lt ((Finset.sum_le_sum low).trans tot) (hM a (by unfold a;omega))
  rw [Finset.sum_const,nsmul_eq_mul] at strict
  field_simp at strict
  linarith [show (q:ℝ) ≤ 2*G.card by exact_mod_cast many]

theorem log_two_le : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem loss_four (h : Growing s) {q : ℕ} (hq : 1 ≤ q) (hi : 4*q ≤ i)
    (he : Transit.record s i * exp (-32*((q:ℝ)+1)) ≤ scale s i) :
    loss s i - loss s (i-3*q) ≤ 100000 * (q:ℝ) := by
  have hr := Transit.record_pos s i
  have h1 := Real.log_le_log (mul_pos hr (exp_pos _)) he
  rw [log_mul hr.ne' (exp_pos _).ne',log_exp] at h1
  have h2 := log_le_log (h.scale_pos (i-3*q))
    ((Transit.le_record s _).trans (Transit.record_inc s (Nat.sub_le _ _)))
  have h3 := h.loss_le (Nat.sub_le i (3*q))
  rw [Nat.cast_sub (by omega)] at h3
  push_cast at h3
  linarith [show (1:ℝ) ≤ q by exact_mod_cast hq]

end Dyadic
end Toth
