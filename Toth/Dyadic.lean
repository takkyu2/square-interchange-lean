module

public import Toth.Tempo
public import Toth.Profiles
import Mathlib.Tactic.FieldSimp

/-! The two scale tests use fixed thresholds and share a common counting estimate. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Dyadic

open Real

structure Growing (s : ℝ) : Prop where
  pos : ∀ n, 0 < flux s n
  top : Tendsto (scale s) atTop atTop

theorem growing (s : ℝ) (hs : 0 < s) (ht : 0 < theta s) : Growing s :=
  ⟨flux_pos s hs ht,scale_diverges s hs ht⟩

def loss (s : ℝ) (i : ℕ) := -log (flux s (2^i))

def steady (s : ℝ) (u i : ℕ) : Prop :=
  loss s (i+u) - loss s (i-u) ≤ 1000000 * (u+1:ℝ)

def good (s : ℝ) (u w i : ℕ) : Prop := steady s u i ∧ steady s w i

def group (s : ℝ) (u w a n : ℕ) := (Finset.range n).filter fun j => good s u w (a+j)

variable {s : ℝ} {u w i j a n b : ℕ}

theorem Growing.scale_pos (h : Growing s) (i : ℕ) : 0 < scale s i := by
  rw [Transit.scale_eq]
  exact mul_pos (by positivity) (h.pos _)

theorem Growing.mono (h : Growing s) : Monotone (loss s) :=
  fun _ _ hi => neg_le_neg (log_le_log (h.pos _) (flux_antitone s
    (pow_le_pow_right₀ (by decide) hi)))

theorem Growing.scale_log (h : Growing s) (i : ℕ) :
    log (scale s i) = (i:ℝ) * log 2 - loss s i := by
  rw [Transit.scale_eq,log_mul (by positivity) (h.pos _).ne',log_pow,loss,sub_neg_eq_add]

theorem Growing.loss_le (h : Growing s) (ha : a ≤ b) :
    loss s b - loss s a ≤ (b:ℝ)-a + log (scale s a) - log (scale s b) := by
  rw [h.scale_log,h.scale_log]
  have e : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [show (a:ℝ) ≤ b by exact_mod_cast ha]

theorem Growing.compare (h : Growing s) (hu : steady s u i) {m n : ℕ}
    (hm : 2^(i-u) ≤ m) (hn : n ≤ 2^(i+u)) :
    flux s m ≤ exp (1000000 * (u+1:ℝ)) * flux s n := by
  apply (flux_antitone s hm).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (flux_antitone s hn)
    (exp_pos (1000000 * (u+1:ℝ))).le)
  rw [← log_le_log_iff (h.pos _) (mul_pos (exp_pos _) (h.pos _)),
    log_mul (exp_pos _).ne' (h.pos _).ne',log_exp]
  unfold steady loss at hu
  linarith

theorem shifts (f : ℕ → ℝ) (a n u : ℕ) :
    ∑ k ∈ Finset.range n, (f (a+k+u) - f (a+k)) =
      ∑ k ∈ Finset.range u, (f (a+n+k) - f (a+k)) := by
  have e := Finset.sum_range_add (fun i => f (a+i)) n u
  have g := Finset.sum_range_add (fun i => f (a+i)) u n
  rw [Nat.add_comm u n] at g
  simp only [Finset.sum_sub_distrib,← Nat.add_assoc] at e g ⊢
  simp_rw [show ∀ k, a+k+u = a+u+k from fun _ => by omega]
  linarith

theorem shift_loss (h : Growing s) (u : ℕ) (hl : j+u ≤ a) (hr : a+n+u ≤ b) :
    ∑ k ∈ Finset.range n, (loss s (a+k+u) - loss s (a+k-u)) ≤
      2 * u * (loss s b - loss s j) := by
  have e (k : ℕ) : a+k+u = a-u+k+2*u := by omega
  have e' (k : ℕ) : a+k-u = a-u+k := by omega
  simp_rw [e,e']
  rw [shifts]
  calc
    _ ≤ ∑ _ ∈ Finset.range (2*u), (loss s b - loss s j) := by
      refine Finset.sum_le_sum fun k hk => sub_le_sub (h.mono ?_) (h.mono ?_)
      all_goals rw [Finset.mem_range] at hk; omega
    _ = _ := by simp [mul_sub]

def fee (s : ℝ) (u i : ℕ) := (loss s (i+u) - loss s (i-u)) / (u+1:ℝ)

theorem sum_fee (h : Growing s) (u : ℕ) (hl : j+u ≤ a) (hr : a+n+u ≤ b) :
    ∑ k ∈ Finset.range n, fee s u (a+k) ≤ 2 * (loss s b - loss s j) := by
  simp only [fee,← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  apply (shift_loss h u hl hr).trans
  linarith [h.mono (show j ≤ b by omega)]

theorem fee_nonneg (h : Growing s) (u i : ℕ) : 0 ≤ fee s u i :=
  div_nonneg (sub_nonneg.mpr (h.mono (by omega))) (by positivity)

theorem enough (h : Growing s) (hl : j+u+w ≤ a) (hr : a+n+u+w ≤ b)
    (he : loss s b - loss s j ≤ 100000 * (n:ℝ)) :
    n ≤ 2*(group s u w a n).card := by
  have pay (k : ℕ) :
      (1000000:ℝ) ≤ (if good s u w (a+k) then 1 else 0)*1000000 +
        (fee s u (a+k) + fee s w (a+k)) := by
    have no (r : ℕ) (e : ¬ steady s r (a+k)) : 1000000 ≤ fee s r (a+k) :=
      (le_div_iff₀ (by positivity)).mpr (lt_of_not_ge e).le
    have a1 := fee_nonneg h u (a+k)
    have a2 := fee_nonneg h w (a+k)
    split
    · linarith
    · rename_i e
      rcases not_and_or.mp e with e|e <;> linarith [no _ e]
  have cost := Finset.sum_le_sum (s := Finset.range n) fun i _ => pay i
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib,
    ← Finset.sum_mul,Finset.sum_boole,Finset.sum_add_distrib] at cost
  have hu := sum_fee (n := n) (a := a) (j := j) (b := b) h u (by omega) (by omega)
  have hw := sum_fee (n := n) (a := a) (j := j) (b := b) h w (by omega) (by omega)
  change _ ≤ ((group s u w a n).card:ℝ) * 1000000 + _ at cost
  exact_mod_cast (show (n:ℝ) ≤ 2*((group s u w a n).card:ℝ) by
    linarith [Nat.cast_nonneg (α := ℝ) n])

theorem get_good (h : Growing s) (u w : ℕ) (a : ℕ) (hn : 1 ≤ n) (he : u+w ≤ n)
    (e : loss s (a+4*n) - loss s a ≤ 100000*(n:ℝ)) :
    ∃ k ∈ Finset.range (4*n+1), good s u w (a+k) := by
  have H := enough (u := u) (w := w) (a := a+n) (n := n) h (by omega) (by omega) e
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (group s u w (a+n) n).card by omega)
  obtain ⟨hk,hg⟩ := Finset.mem_filter.mp hk
  rw [Finset.mem_range] at hk
  exact ⟨n+k,Finset.mem_range.mpr (by omega),by rwa [← Nat.add_assoc]⟩

end Dyadic
end Toth
