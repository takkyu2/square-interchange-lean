module

public import Toth.RelayCost

/-! Remove the auxiliary survey and control the two multiplicity tails by the common law. -/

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
variable {I : Type} [Countable I] {f : Sample → I} {j₀ : Phase}
  {E₀ E₁ E₂ E₃ : Point → Set Sample} {α : Type} [Fintype α] {r₀ δ β : ℝ}


def peak (β : ℝ) := ENNReal.ofReal (64 * exp (-β/16))

theorem surge_bound (L : Lattice k D)
    (h : (∫ ω, Balance.traffic s D n ω ∂law s) ≤ β) :
    ∑' τ, surge (Balance.surveyLaw s L g τ) s D n β ≤ peak β := by
  unfold surge
  rw [← lintegral_sum_measure,Balance.survey_sum]
  exact Balance.excess_cost (far_concentrated ..) h

def reject (g : Garden.Gauge) := expFee (-(g.b:ℝ))

theorem losses (L : Lattice k D) (m : ℕ)
    (h : (∫ ω, Balance.traffic s D n ω ∂law s) ≤ β)
    (u : Balance.total (Balance.surveyLaw s L g) (Balance.excluded s L g m) ≤ reject g) :
    ∑' τ : Survey L, leakage L (Layout.extend τ) g s n m β ≤
      2 * (limit β * reject g + peak β) := by
  have b := surge_bound (g := g) L h
  have o : (∑' τ, Balance.surveyLaw s L g τ univ) = 1 := by
    rw [← Measure.sum_apply _ MeasurableSet.univ,Balance.survey_sum,measure_univ]
  unfold leakage cutoff allowance
  rw [tsum_add,tsum_add,tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_left,two_mul]
  change limit β * Balance.total _ _ + _ + (limit β *
    (reject g * ∑' τ, Balance.surveyLaw s L g τ univ) + _) ≤ _
  rw [o,mul_one]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left u bot_le) b) (add_le_add le_rfl b)

def rawCost (g : Garden.Gauge) (a : ℕ) (δ β : ℝ) (z : ℝ≥0∞) :=
  ENNReal.ofReal (δ/4) * expFee (-δ/64) +
    price a ^ 3 * (3 * (2*(limit β * reject g + peak β)) + (limit β * z + peak β))

theorem survey_bound {L : Lattice k (arena n)}
    (v : Layout.Family s g a k N M) (l : 4 ≤ M)
    (d : ∀ σ, Venue L σ g s n m)
    (c : Central (arena n) n x y) (t : Exterior (arena n) f)
    (h : TransitTest s (arena n) x y f E Y)
    (u : Balance.total (Balance.surveyLaw s L g) (Balance.excluded s L g m) ≤ reject g)
    (j : δ ≤ Circuit.support s n {x,y})
    (w : (∫ ω, Balance.traffic s (arena n) n ω ∂law s) ≤ β) :
    ENNReal.ofReal (δ/4) * law s E ≤ rawCost g a δ β (law s Y) := by
  let μ := Balance.surveyLaw s L g
  let T := short s (arena n) n x y δ
  have b (τ : Survey L) : ENNReal.ofReal (δ/4) * μ τ E ≤
      ENNReal.ofReal (δ/4) * μ τ T +
      price a ^ 3 * (3 * leakage L (Layout.extend τ) g s n m β +
        (limit β * μ τ Y + surge (μ τ) s (arena n) n β)) := by
    have o := d (Layout.extend τ)
    exact (enter_many (s := s) (μ τ) (Balance.fine o.thin _) δ x y E).trans
      (add_le_add le_rfl (h.tally_le v l o c t β))
  have r := tsum_le_tsum b
  have j₁ (U : Set Sample) : ∑' τ, μ τ U = law s U := Balance.total_const (Balance.survey_sum ..) _
  rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,
    tsum_add,ENNReal.tsum_mul_left,tsum_add,ENNReal.tsum_mul_left,j₁ E,j₁ T,j₁ Y] at r
  exact r.trans (add_le_add (mul_le_mul_of_nonneg_left (short_small j) bot_le)
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (losses L m w u) bot_le)
      (add_le_add le_rfl (surge_bound L w))) bot_le))

theorem raw_bound (w : 1 ≤ limit β) (d : ENNReal.ofReal (δ/4) ≤ limit β)
    (h : expFee (-δ/64) ≤ reject g) (e : peak β ≤ reject g) (a : ℕ) (z : ℝ≥0∞) :
    rawCost g a δ β z ≤ limit β * (price a)^3 * (14*reject g + z) := by
  have t : peak β ≤ limit β * reject g := e.trans (le_mul_of_one_le_left' w)
  refine le_trans (b := limit β * reject g * (price a)^3 +
    price a ^ 3 * (3 * (2 * (limit β * reject g + limit β * reject g)) +
      (limit β * z + limit β * reject g))) ?_ (by apply le_of_eq;ring)
  exact add_le_add ((mul_le_mul' d h).trans (le_mul_of_one_le_right' (one_le_pow₀ (price_one _))))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl t) bot_le) bot_le)
      (add_le_add le_rfl t)) bot_le)

def bid (B : ℝ) (a : ℕ) := B * exp ((a:ℝ)^53)^3

theorem bid_one {B : ℝ} (b : 1 ≤ B) (a : ℕ) : 1 ≤ bid B a := by
  exact one_le_mul_of_one_le_of_one_le b (one_le_pow₀ (one_le_exp (by positivity)))

def margin (B : ℝ) (a : ℕ) (g : Garden.Gauge) := bid B a * (14 * exp (-(g.b:ℝ)))

theorem raw_cancel {B : ℝ} {u z : ℝ≥0∞} (d₀ : 0 < δ) (b : 1 ≤ B)
    (w : 1 ≤ limit β) (d : ENNReal.ofReal (δ/4) ≤ limit β)
    (r : limit β ≤ ENNReal.ofReal (δ/4) * ENNReal.ofReal B)
    (h : expFee (-δ/64) ≤ reject g) (e : peak β ≤ reject g)
    (j : ENNReal.ofReal (δ/4) * u ≤ rawCost g a δ β z) :
    u ≤ ENNReal.ofReal (bid B a) * z + ENNReal.ofReal (margin B a g) := by
  have p : 0 ≤ B := zero_le_one.trans b
  have m : 0 ≤ bid B a := zero_le_one.trans (bid_one b a)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity : 0 < δ/4)).ne'
    ENNReal.ofReal_ne_top).mp
  refine (j.trans (raw_bound w d h e a z)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r bot_le) bot_le).trans ?_)
  rw [margin,ENNReal.ofReal_mul m,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 14),
    bid,ENNReal.ofReal_mul p,ENNReal.ofReal_pow (exp_pos _).le,reject,price,expFee,expFee]
  norm_num
  exact le_of_eq (by ring)

end Passage
end Tube
end Account
end Room
end Trace
end Toth
