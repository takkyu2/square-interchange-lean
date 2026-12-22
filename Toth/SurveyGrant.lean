module

public import Toth.RepairWidth

/-! Uniformly summing survey comparisons when excluding repairs of excessive diameter. -/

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


open KeyEdit
variable {S : Finset Site} {n M a₀ : ℕ} {R₀ R₁ R₂ : Event} {μ : Measure Sample}

open Filter

theorem grant_bound (L : Lattice k D) (v : Family s g a₀ k N M)
    (e : 2*h+1 ≤ i) (u : g.b ≤ 100*i) (d : D ⊆ square (h*2^i)) :
    1 ≤ (granted L g s (100*i)).real univ + exp (-64*(i:ℝ)) := by
  have hi : 2*(h:ℝ)+1 ≤ exp i := by
    have z : 2*(h:ℝ)+1 ≤ i := by exact_mod_cast e
    linarith [add_one_le_exp i]
  have j : (2:ℝ)^i ≤ exp i := by
    have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) i
    rwa [← exp_nat_mul,mul_one] at t
  have a : (D.card:ℝ) ≤ exp (4*i) := by
    have r := Finset.card_le_card d
    rw [square_card] at r
    apply (Nat.cast_le.mpr r).trans
    push_cast
    rw [show 4*(i:ℝ) = ((i:ℝ)+i)+(i+i) by ring,exp_add,exp_add,← sq]
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (mul_le_mul hi j (by positivity)
      (by positivity))) _
    rw [add_mul,mul_assoc,one_mul]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i)]
  have b : granted L g s (100*i) univ ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) (granted_le L g s (100*i) _)
  have t := ENNReal.toReal_mono (by unfold expFee;finiteness) (total_grant L v u)
  rw [ENNReal.toReal_one,ENNReal.toReal_add b (by unfold expFee;finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_natCast,expFee,ENNReal.toReal_ofReal (exp_pos _).le] at t
  refine t.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right a (exp_pos _).le).trans ?_))
  rw [← exp_add,exp_le_exp]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem small_grant (L : Lattice k D) (v : Family s g a₀ k N M)
    (e : 2*h+1 ≤ i) (u : g.b ≤ 100*i) (d : D ⊆ square (h*2^i)) :
    3/4 ≤ (granted L g s (100*i)).real univ := by
  have a : exp (-64*(i:ℝ)) ≤ 1/4 := by
    rw [neg_mul,exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have y : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    linarith [add_one_le_exp (64*i)]
  linarith [grant_bound L v e u d]

theorem thin_enough (k h : ℕ) :
    ∀ᶠ i : ℕ in atTop, h * reachCap k (100*i) ≤ 2^i := by
  let C := h * (56*k + (56*k+1) * (33*100))
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)).const_mul (C:ℝ)
  rw [mul_zero] at t
  filter_upwards [eventually_ge_atTop 1,t.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1))]
    with i u w
  rw [pow_one,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at w
  refine le_trans (b := C*i) ?_ (by exact_mod_cast w)
  unfold C reachCap
  rw [Nat.mul_assoc h _ i,Nat.add_mul (56*k) _ i,Nat.mul_assoc (56*k+1),Nat.mul_assoc 33]
  exact Nat.mul_le_mul_left h (Nat.add_le_add (Nat.le_mul_of_pos_right _ u) le_rfl)

theorem grant_pair (L : Lattice k D) (g : Gauge) (s : ℝ) (m : ℕ)
    {K δ : ℝ≥0∞} (a : Known R₀) (b : Known R₁) (d : Known R₂)
    (j : ∀ σ : Survey L, let ν := weighted s (selection L (extend σ) s g)
      KeyEdit.weight ν (restrictTo (withinCap L (extend σ) g s m) R₀) ≤
        δ * KeyEdit.weight ν R₁ + K * KeyEdit.weight ν R₂) :
    KeyEdit.weight (granted L g s m) R₀ ≤ δ * KeyEdit.weight (law s) R₁ +
      K * KeyEdit.weight (law s) R₂ := by
  rw [grant_weight L g s m a,weighted_law L s k g.h b,weighted_law L s k g.h d,
    ← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add]
  exact tsum_le_tsum j

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
