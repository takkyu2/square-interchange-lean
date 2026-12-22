module

public import Toth.ExcessVisits

/-! Two successive exchanges under the same family of measures. A middle event may depend on the survey. -/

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

open Renewal Renewal.Layout Renewal.KeyEdit Real Filter

namespace Balance

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site}
  {k n a N M m i h : ℕ} {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {μ : I → Measure Sample} {X Y Z : I → Set Sample} {P Q R : I → Event}
  {B : Sample → ℝ} {b c r δ ε κ t : ℝ}

variable {A G : I → Set Sample} {d z : ℝ}


def Step (μ : I → Measure Sample) (X Y : I → Set Sample) (h : ℕ) (B : Sample → ℝ)
    (c ε d : ℝ) :=
  ∃ (G : I → Set Sample) (P Q R : I → Event),
    total μ G ≤ ENNReal.ofReal ε ∧
    (∀ i ω, ω ∈ X i → ω ∉ G i → ∃ F : Finset (Point × Point), h ≤ F.card ∧
      ∀ z ∈ F, ω ∈ P i z) ∧
    (∀ i, KeyEdit.weight (μ i) (P i) ≤
      ENNReal.ofReal ε * KeyEdit.weight (μ i) (Q i) +
      ENNReal.ofReal c * KeyEdit.weight (μ i) (R i)) ∧
    bill μ Q ≤ ENNReal.ofReal d ∧ ∀ i, Capped (R i) (Y i) B

theorem Step.cost (p : Step μ X Y h B c ε d) (e : Measure.sum μ = law s)
    (v : Concentrated (law s) B) (l : (∫ ω, B ω ∂law s) ≤ b)
    (y : 64 * exp (-b/16) ≤ ε) :
    (h:ℝ≥0∞) * total μ X ≤ h * ENNReal.ofReal ε +
      (ENNReal.ofReal ε * ENNReal.ofReal d +
        ENNReal.ofReal c * (ENNReal.ofReal (8*b) * total μ Y + ENNReal.ofReal ε)) := by
  obtain ⟨G,P,Q,R,q,u,k,j,a⟩ := p
  refine (total_charge μ h u).trans (add_le_add (mul_le_mul_of_nonneg_left q bot_le)
    ((tsum_le_tsum k).trans ?_))
  rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left j bot_le)
    (mul_le_mul_of_nonneg_left ((capped_sum e a v l).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal y))) bot_le)

theorem Step.real [Countable I] (p : Step μ X Y h B c ε d) (e : Measure.sum μ = law s)
    (v : Concentrated (law s) B) (l : (∫ ω, B ω ∂law s) ≤ b) (y : 64 * exp (-b/16) ≤ ε)
    (u : 0 ≤ c) (w : 0 ≤ d) :
    (h:ℝ) * (total μ X).toReal ≤ h * ε +
      (ε*d+c*(8*b * (total μ Y).toReal + ε)) := by
  have r := (ne_top_of_le_ne_top ENNReal.one_ne_top (total_le e Y))
  have f : 0 ≤ ε := le_trans (by positivity) y
  have j : 0 ≤ b := v.mean_nonneg.trans l
  have t := ENNReal.toReal_mono (by finiteness) (p.cost e v l y)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at t
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal f,
    ENNReal.toReal_ofReal u,ENNReal.toReal_ofReal w] at t
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal f] at t

def fee (c : ℝ) := 8 * c^3

def loss (c ε : ℝ) := (1+c+c^2+fee c*(2+c))*ε

theorem fee_pos (u : 1 ≤ c) : 0 < fee c := by unfold fee;positivity

theorem Step.first [Countable I] (p : Step μ X Y h B c ε (c*z)) (e : Measure.sum μ = law s)
    (v : Concentrated (law s) B) (l : (∫ ω, B ω ∂law s) ≤ c*z)
    (y : 64 * exp (-(c*z)/16) ≤ ε) (u : 1 ≤ c) (u' : 0 ≤ z)
    (j : 0 < h) (a : z ≤ c*h) :
    (total μ X).toReal ≤ (1+c+c^2)*ε + fee c * (total μ Y).toReal := by
  have t := p.real e v l y (by positivity) (by positivity)
  have f : 0 ≤ ε := le_trans (by positivity) y
  have g : (1:ℝ) ≤ h := by exact_mod_cast j
  have q := mul_le_mul_of_nonneg_right a (show 0 ≤ c*ε by positivity)
  have w := mul_le_mul_of_nonneg_right a (show 0 ≤ c^2 * (total μ Y).toReal by positivity)
  have r := mul_le_mul_of_nonneg_right g (show 0 ≤ c*ε by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ) by positivity)
  unfold fee
  linarith only [q,w,r,t]

theorem Step.last [Countable I] (p : Step μ Y Z 1 B c ε 1) (e : Measure.sum μ = law s)
    (v : Concentrated (law s) B) (l : (∫ ω, B ω ∂law s) ≤ c*z)
    (y : 64 * exp (-(c*z)/16) ≤ ε) (u : 1 ≤ c) (u' : 0 ≤ z) :
    (total μ Y).toReal ≤ (2+c)*ε + fee c * z * (total μ Z).toReal := by
  have t := p.real e v l y (by positivity) (by norm_num)
  rw [Nat.cast_one,one_mul] at t
  have w := mul_le_mul_of_nonneg_right u (show 0 ≤ c^2*z * (total μ Z).toReal by positivity)
  unfold fee
  linarith only [w,t]

theorem two_steps [Countable I] (p : Step μ X Y h B c ε (c*z)) (q : Step μ Y Z 1 B c ε 1)
    (e : Measure.sum μ = law s)
    (v : Concentrated (law s) B) (l : (∫ ω, B ω ∂law s) ≤ c*z)
    (y : 64 * exp (-(c*z)/16) ≤ ε) (u : 1 ≤ c) (u' : 0 ≤ z)
    (j : 0 < h) (a : z ≤ c*h) :
    (total μ X).toReal ≤ loss c ε + fee c ^ 2 * z * (total μ Z).toReal := by
  have i := p.first e v l y u u' j a
  have t := mul_le_mul_of_nonneg_left (q.last e v l y u u') (fee_pos u).le
  unfold loss
  linarith only [i,t]

end Balance
end Tube
end Account
end Room
end Trace
end Toth
