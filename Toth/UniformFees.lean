module

public import Toth.PathSurvey

/-! Fix the channel budget and make the exceptional probability cubic in the scale reserve. -/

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


open Billing
variable {Z : Finset Point} {φ : Point → Point} {j₀ : Phase}
  {E₀ E₁ E₂ : Point → Set Sample} {Y₀ : ℕ → Set Sample} {Y₁ : ℕ → Point → Set Sample}
  {β δ c : ℝ} {r₀ : ℝ≥0∞}
  {f₀ f₁ : ℕ → ℝ≥0∞} {I : Type}

open Marks Marks.Bands

def PathBound (s : ℝ) (D : Finset Site) (x y : Site) (c : ℝ) (a : ℕ) (u : ℝ≥0∞) :=
  ∀ E Y, Eligible s D x y univ E Y →
    law s E ≤ iterFee a 3 (fun j => ENNReal.ofReal (multiplier c) * (u + law s (Y j))) 1

def errors (s c : ℝ) (i : ℕ) :=
  rawLoss (c * scale s i) (capacity * scale s i) (expFee (-64*(i:ℝ)))

theorem Operating.pathBound (v : Operating s c g a k N M i) (l : 1030 ≤ M)
    (j : Plentiful s c i) (u : Central (arena (2^i)) (2^i) x y) :
    PathBound s (arena (2^i)) x y c a (errors s c i) := by
  intro E Y h
  obtain ⟨L⟩ := v.grid
  have d := area_bound (2^i)
  have w : (∫ ω, Balance.traffic s (arena (2^i)) (2^i) ω ∂law s) ≤ capacity * scale s i :=
    Dial.far_mean s _ (show ((arena (2^i)) : Set Site) ⊆ (square (16384*2^i) : Set Site)
      from d) (by positivity : 0 < (2:ℕ)^i)
  have b := v.start
  have z := Balance.excluded_cost L v.rates v.large (by omega) d
  apply h.exhaust
  intro Z F e
  exact clear_fees (ENNReal.ofReal_pos.mpr (by linarith only [v.high,v.rate])).ne'
    ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal (by linarith only [v.high,v.sized,v.rate]))
    v.bottom v.tight a (fun j => law s (Y j)) (e.surveys v.rates l (v.venue L) u z (j _ u.sub) w)

theorem rare_cutoff (h : Roomy i) :
    exp (-64*(i:ℝ)) ≤ tinyCost i ^ 3 := by
  rw [tinyCost,neg_mul,exp_neg,inv_pow]
  apply inv_anti₀ (by positivity)
  rw [← pow_mul,← Real.log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  have w : (Bands.span i:ℝ) ≤ i := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^88)).trans h.log
  have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  push_cast
  linarith only [w,Nat.cast_nonneg (α := ℝ) i,
    mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (Bands.span i))]

theorem cubic_errors (h : Dyadic.Growing s) (p : 0 < c) :
    ∀ᶠ i in atTop, errors s c i ≤ ENNReal.ofReal (260 * (reserve s i)^3) := by
  have v : 0 < capacity := zero_lt_one.trans_le capacity_one
  filter_upwards [roomy,attenuate h (by positivity : 0 < c/64) 3,
    attenuate h (by positivity : 0 < capacity/16) 3] with i t u w
  have g := h.scale_pos i
  have a₀ : (1/scale s i)^3 ≤ (reserve s i)^3 :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (tiny_pos i).le) _
  have b₀ : exp (-64*(i:ℝ)) ≤ (reserve s i)^3 :=
    (rare_cutoff t).trans (pow_le_pow_left₀ (tiny_pos i).le (le_add_of_nonneg_left (by positivity)) _)
  have a₁ : exp (-(c*scale s i)/64) ≤ (reserve s i)^3 := by
    rw [show -(c*scale s i)/64 = -(c/64*scale s i) by ring];exact u.trans a₀
  have b₁ : exp (-(capacity*scale s i)/16) ≤ (reserve s i)^3 := by
    rw [show -(capacity*scale s i)/16 = -(capacity/16*scale s i) by ring];exact w.trans a₀
  rw [errors,rawLoss,expFee,expFee,peak,← ENNReal.ofReal_ofNat (n := 3),
    ← ENNReal.ofReal_ofNat (n := 4),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [a₁,b₁,b₀])

def Uniform (s c : ℝ) (a i : ℕ) :=
  ∀ x y, Central (arena (2^i)) (2^i) x y →
    PathBound s (arena (2^i)) x y c a (ENNReal.ofReal (260 * (reserve s i)^3))

theorem uniform_paths (hs : 0 < s) (h : Dyadic.Growing s) (p : 0 < c) (u : c ≤ 1) :
    ∃ a : ℕ, ∀ᶠ i in atTop, Plentiful s c i → Uniform s c a i := by
  obtain ⟨a,v⟩ := (family_eventually s hs 1030).exists
  refine ⟨a,?_⟩
  filter_upwards [roomy,large_budget h p a,cubic_errors h p] with i r t e
  intro j x y f E Y z
  exact ((operate r p u v (by decide) t).pathBound le_rfl j f E Y z).trans
    (iterFee_mono _ _ (fun _ => mul_le_mul_of_nonneg_left (add_le_add e le_rfl) bot_le) _)

end Passage
end Tube
end Account
end Room
end Trace
end Toth
