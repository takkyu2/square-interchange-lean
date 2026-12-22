module

public import Toth.Destinations

/-! Choose the repair scale so that the leakage is square-summable after taking its square root. -/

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

namespace Tube

open Planar Grid

namespace Passage

open Ear Pace Renewal Renewal.Layout Renewal.KeyEdit Real Filter Course.Bars
variable {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {C A W : Set Site}
  {lab : Site → Site} {p q z : Point} {x y w : Site} {l m n j k i r h d a N M : ℕ}
  {P Q F G R : Route} {H U V : Finset Site} {u t b e : List Point}
  {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {z₀ : Point × Point} {R₀ R₁ : Event} {τ : Survey L}
  {E Y S : Set Sample} {ρ : Measure Sample}

open Marks Marks.Bands Selection
variable {c B d r : ℝ} {K w₀ : ℕ}


def reserve (s : ℝ) (i : ℕ) := 1/scale s i + tinyCost i

theorem reserve_nn (s : ℝ) (i : ℕ) : 0 ≤ reserve s i :=
  add_nonneg (div_nonneg zero_le_one (Transit.scale_nonneg ..)) (tiny_pos i).le

theorem reserve_sum (r : Resistance (scale s)) : Summable (reserve s) := r.finite.add tiny_sum

theorem polynomial (K k : ℕ) : ∀ᶠ i : ℕ in atTop, K * i^k ≤ 2^i := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).const_mul (K:ℝ)
  rw [mul_zero] at t
  filter_upwards [t.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1))] with i w
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at w
  exact_mod_cast w

theorem grade (h : (K:ℝ)^84 ≤ r) (p : 1 ≤ K) :
    ∃ a : ℕ, K ≤ a ∧ (a:ℝ)^84 ≤ r ∧ r ≤ 2^84 * (a:ℝ)^84 := by
  obtain ⟨m,w⟩ := exists_nat_gt r
  have b (n : ℕ) : (n:ℝ) ≤ (n:ℝ)^84 := by
    exact_mod_cast Nat.le_self_pow (by decide : (84:ℕ) ≠ 0) n
  have t : K ≤ m := Nat.cast_le.mp (((b K).trans h).trans w.le)
  let P := fun n : ℕ => (n:ℝ)^84 ≤ r
  let a := Nat.findGreatest P m
  have l : K ≤ a := le_of_not_gt fun j => (Nat.findGreatest_is_greatest j t) h
  have u : (a:ℝ)^84 ≤ r := Nat.findGreatest_spec (P := P) t h
  have e : a < m := Nat.cast_lt.mp (((b a).trans u).trans_lt w)
  have f : ¬P (a+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self a) e
  refine ⟨a,l,u,(lt_of_not_ge f).le.trans ?_⟩
  rw [← mul_pow]
  have t₁ : 1 ≤ (a:ℝ) := by exact_mod_cast p.trans l
  exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _

def budget (s c : ℝ) (i : ℕ) :=
  min (c * scale s i / 64) (2^88 * (Bands.span i:ℝ))

theorem large_budget (h : Dyadic.Growing s) (p : 0 < c) (K : ℕ) :
    ∀ᶠ i in atTop, (K:ℝ)^84 ≤ budget s c i := by
  filter_upwards [h.top.eventually (eventually_ge_atTop (64*K^84/c)),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp span_top).eventually
      (eventually_ge_atTop ((K:ℝ)^84))] with i u t
  have v := (div_le_iff₀ p).mp u
  change (K:ℝ)^84 ≤ Bands.span i at t
  exact le_min (by linarith) (t.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

theorem size_rate (h : (a:ℝ)^84 ≤ budget s c i) :
    a^84 ≤ 2^88 * Bands.span i := by
  exact_mod_cast h.trans (min_le_right ..)

theorem shrink (b : 1 ≤ B) :
    ∀ᶠ a : ℕ in atTop, 2 * margin B a (patternGauge a) ≤ exp (-((a:ℝ)^84)/2) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (28*B)),
    eventually_ge_atTop 8] with a e h
  have w : (8:ℝ) ≤ a := by exact_mod_cast h
  have t : 28 * B ≤ exp a := by linarith [add_one_le_exp (a:ℝ)]
  have v : (a:ℝ) ≤ (a:ℝ)^53 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ (a:ℝ) by linarith) (show 1 ≤ (53:ℕ) by decide)
  have u : 8*(a:ℝ)^53 ≤ (a:ℝ)^84 := by
    refine (mul_le_mul_of_nonneg_right w (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by decide)
  rw [margin,bid,show (patternGauge a).b = a^84 by rfl,Nat.cast_pow,← exp_nat_mul]
  rw [show ∀ x y z : ℝ, 2*(x*y*(14*z)) = 28*x*(y*z) by intros;ring]
  refine (mul_le_mul_of_nonneg_right t (by positivity)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  push_cast
  linarith

theorem attenuate (h : Dyadic.Growing s) (p : 0 < c) (k : ℕ) :
    ∀ᶠ i in atTop, exp (-(c * scale s i)) ≤ (1/scale s i)^k := by
  have e := h.top.const_mul_atTop p
  filter_upwards [((Real.tendsto_exp_div_pow_atTop k).comp e).eventually
    (eventually_ge_atTop (1/c^k))] with i t
  have u := h.scale_pos i
  change 1/c^k ≤ exp (c*scale s i) / (c*scale s i)^k at t
  rw [le_div_iff₀ (by positivity),mul_pow,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),
    one_mul] at t
  rw [exp_neg,one_div,inv_pow]
  exact inv_anti₀ (by positivity) t

theorem suppress (h : Dyadic.Growing s) (p : 0 < c) :
    ∀ᶠ i in atTop, ∀ a : ℕ, budget s c i ≤ 2^84 * (a:ℝ)^84 →
      exp (-((a:ℝ)^84)/2) ≤ reserve s i ^ 2 := by
  filter_upwards [attenuate h (by positivity : 0 < c/(128*2^84)) 2] with i u
  intro a v
  have t := h.scale_pos i
  rcases min_le_iff.mp v with e|e
  · exact ((exp_le_exp.mpr (by linarith only [e] :
      -((a:ℝ)^84)/2 ≤ -(c/(128*2^84)*scale s i))).trans u).trans
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (tiny_pos i).le) _)
  have w : exp (-((a:ℝ)^84)/2) ≤ tinyCost i ^ 2 := by
    rw [tinyCost,neg_div,exp_neg,inv_pow]
    apply inv_anti₀ (by positivity)
    rw [← pow_mul,← Real.log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
    push_cast
    have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith only [e,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (Bands.span i))]
  exact w.trans (pow_le_pow_left₀ (tiny_pos i).le (le_add_of_nonneg_left (by positivity)) _)

end Passage
end Tube
end Account
end Room
end Trace
end Toth
