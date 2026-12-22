module

public import Toth.ThreeFees

/-! Sum over the choices of rooms, cancelling the common number of relay ports. -/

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

theorem Eligible.exhaust {z : ℝ≥0∞} (e : Eligible s D x y univ E Y₀)
    (h : ∀ Z : Finset Point, ∀ F, Eligible s D x y Z F Y₀ → law s F ≤ z) : law s E ≤ z := by
  let F (Z : Finset Point) := {ω ∈ E | Guided s D x y Z (Equiv.swap (base x) (base y)) Y₀ 1 ω}
  have w : E ⊆ ⋃ Z, F Z := by
    intro ω v
    obtain ⟨Z,r⟩ := (e ω v).2.finite
    exact mem_iUnion.mpr ⟨Z,v,r⟩
  have m : Monotone F := fun _ _ t _ h => ⟨h.1,h.2.mono t⟩
  refine (measure_mono w).trans ?_
  rw [m.measure_iUnion]
  exact iSup_le fun Z => h _ _ (fun ω b => ⟨(e ω b.1).1,b.2⟩ : Eligible s D x y Z (F Z) Y₀)

def rawLoss (δ β : ℝ) (u : ℝ≥0∞) := expFee (-δ/64) + 3*u + 4*peak β

theorem Eligible.surveys {L : Lattice k (arena n)}
    (v : Layout.Family s g a k N M) (l : 1030 ≤ M)
    (d : ∀ σ, Venue L σ g s n m) (c : Central (arena n) n x y)
    (h : Eligible s (arena n) x y Z E Y₀)
    (u : Balance.total (Balance.surveyLaw s L g) (Balance.excluded s L g m) ≤ r₀)
    (j : δ ≤ Circuit.support s n {x,y})
    (w : (∫ ω, Balance.traffic s (arena n) n ω ∂law s) ≤ β) :
    ENNReal.ofReal (δ/4) * law s E ≤ ENNReal.ofReal (δ/4) * expFee (-δ/64) +
      iterFee a 3 (fun i => 3*(limit β*r₀ + peak β) + (limit β * law s (Y₀ i) + peak β)) 1 := by
  let μ := Balance.surveyLaw s L g
  let T := short s (arena n) n x y δ
  let f (τ : Survey L) i := 3 * cutoff L (Layout.extend τ) g s n m β +
    (limit β * μ τ (Y₀ i) + surge (μ τ) s (arena n) n β)
  have b (τ : Survey L) : ENNReal.ofReal (δ/4) * μ τ E ≤
      ENNReal.ofReal (δ/4) * μ τ T + iterFee a 3 (f τ) 1 := by
    have o := d (Layout.extend τ)
    exact (enter_many (s := s) (μ τ) (Balance.fine o.thin _) δ x y E).trans
      (add_le_add le_rfl (h.cost v l o c β))
  have r := tsum_le_tsum b
  have j₁ (U : Set Sample) : ∑' τ, μ τ U = law s U := Balance.total_const (Balance.survey_sum ..) _
  rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,j₁ E,j₁ T,iterFee_sum] at r
  refine r.trans (add_le_add (mul_le_mul_of_nonneg_left (short_small j) bot_le)
    (iterFee_mono _ _ (fun i => ?_) _))
  have z := surge_bound (g := g) L w
  simp only [f,cutoff,tsum_add,ENNReal.tsum_mul_left,j₁]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left u bot_le) z)
    bot_le) (add_le_add le_rfl z)

theorem clear_fees {r t B u z : ℝ≥0∞} (h : r ≠ 0) (k : r ≠ ∞) (t₀ : r ≤ t)
    (e : 1 ≤ t) (m : t ≤ r*B) (a : ℕ) (f : ℕ → ℝ≥0∞) {v w : ℝ≥0∞}
    (b : r * z ≤ r * u + iterFee a 3 (fun i => 3*(t*v+w) + (t*f i + w)) 1) :
    z ≤ iterFee a 3 (fun i => B * (u + 3*v + 4*w + f i)) 1 := by
  apply (ENNReal.mul_le_mul_iff_right h k).mp
  rw [← iterFee_mul]
  refine b.trans ((add_le_add (iterFee_ge a 3 (fun _ => r*u) 1) le_rfl).trans ?_)
  rw [← iterFee_add]
  refine iterFee_mono _ _ (fun i => ?_) _
  have t₁ : w ≤ t*w := le_mul_of_one_le_left' e
  refine (add_le_add (mul_le_mul_of_nonneg_right t₀ bot_le)
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl t₁) bot_le)
      (add_le_add le_rfl t₁))).trans ?_
  rw [← mul_assoc r B]
  exact le_trans (le_of_eq (show t*u + (3*(t*v+t*w) + (t*f i+t*w)) =
    t*(u+3*v+4*w+f i) by ring)) (mul_le_mul_of_nonneg_right m bot_le)

end Passage
end Tube
end Account
end Room
end Trace
end Toth
