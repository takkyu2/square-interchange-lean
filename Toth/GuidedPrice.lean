module

public import Toth.WallTrim

/-! Price a switch with an adaptive mask on each countable slice and sum the slices. -/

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

variable {E F₀ : Set Sample} {x₀ y₀ : Point} {V₀ : Finset Site → Finset Point → Point → Bool}

def payment (m k : ℕ) := ENNReal.ofReal (Budgeting.bill m (56*k))

def PivotOk (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (f : Site → I) (V : Finset Site → Finset Point → Point → Bool)
    (N : ℕ) (a b : Point) (ω : Sample) :=
  let c := partitionBy L σ f
  let H := hidden L σ g s ω
  let R := data s D C c ω
  ∀ x y, Picked (unit c) (V H (keys R)) (.inl a) (.inl b) (mapOf D C R) x y →
    owner L σ x.1 ∉ H ∧ LocalCap L σ g s N ω (owner L σ x.1)

def Adaptive (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (f : Site → I) (V : Finset Site → Finset Point → Point → Bool)
    (a b : Point) (F : Set Sample) (ω : Sample) :=
  let c := partitionBy L σ f
  let H := hidden L σ g s ω
  Action s D C c (V H) a b {ξ | hidden L σ g s ξ = H → ξ ∈ F} (data s D C c ω)

theorem on_scan (e : Injective f) (n : Normal s t k h g.m)
    (w : FewCuts C (Scores L σ f)) (r : FitsGauge g s k N)
    (j : ∀ ω ∈ E, PivotOk L σ g s C f V₀ N x₀ y₀ ω)
    (a : ∀ ω ∈ E, Adaptive L σ g s C f V₀ x₀ y₀ F₀ ω)
    (d : Reading s (Scores L σ f)) :
    weighted s (part L σ f s t h g.m d) E ≤ payment g.m k *
      weighted s (part L σ f s t h g.m d) F₀ := by
  let c := partitionBy L σ f
  let read := scan s (Scores L σ f) (extreme g.m)
  let μ := weighted s (part L σ f s t h g.m d)
  have support : ∀ᵐ ω ∂μ, read ω = d := slice_supported ..
  by_cases i : ∃ ω, read ω = d
  · obtain ⟨ξ,i⟩ := i
    let Z := hidden L σ g s ξ
    let B := {ω | hidden L σ g s ω = Z → ω ∈ F₀}
    have eq : ∀ ω, read ω = d → hidden L σ g s ω = Z :=
      fun _ z => same_hidden e (z.trans i.symm)
    have out : μ B ≤ μ F₀ := by
      apply measure_mono_ae
      filter_upwards [support] with ω u v
      exact v (eq _ u)
    have sub : μ E ≤ μ (E ∩ {ω | read ω = d}) := by
      apply measure_mono_ae
      filter_upwards [support] with ω u v
      exact ⟨v,u⟩
    refine sub.trans (le_trans ?_ (mul_le_mul_of_nonneg_left out bot_le))
    refine pivot_bound (D := D) (c := c) (C := C) (a := x₀) (b := y₀) (V := V₀ Z) ?_ ?_
    · rintro ω ⟨v,l⟩ x y m hx hy z _
      have q := j _ v
      dsimp only [PivotOk] at q
      rw [eq _ l] at q
      have m₀ := q _ _ m
      have b : x.1 ∈ D := Realized.use (s := s) (D := D) (C := C) (c := c) ⟨ω,rfl⟩ hx
      have u := (wins L σ b).label
      have r₀ : owner L σ x.1 ∉ hidden L σ g s ω := by rw [eq _ l];exact m₀.1
      have o := qualifies e u r₀ m₀.2 r (Finset.Subset.refl _)
      change Licensed _ _ (read ω) _ _ _ _ _ at o
      rw [show read ω = d from l] at o
      have price := rate_of_licensed e n w d (V := fun _ a => decide (a = x))
        (J := footprint (vicinityOf L σ f g (owner L σ x.1))) (fun _ a _ ha => by
          obtain rfl := of_decide_eq_true ha
          unfold zone unit
          rw [zone_of e (rfl : owner L σ a.1 = _)]
          exact o)
      exact price.absolute _ _ _ hx hy z (by simp)
    intro ω v
    have p := a ω v.1
    dsimp only [Adaptive] at p
    rw [eq _ v.2] at p
    exact p
  have l : μ E ≤ μ ∅ := by
    apply measure_mono_ae
    filter_upwards [support] with ω a
    exact (i ⟨_,a⟩).elim
  exact l.trans ((measure_empty).le.trans bot_le)

theorem adaptive_price (e : Injective f) (n : Normal s t k h g.m)
    (w : FewCuts C (Scores L σ f)) (r : FitsGauge g s k N)
    (j : ∀ ω ∈ E, PivotOk L σ g s C f V₀ N x₀ y₀ ω)
    (a : ∀ ω ∈ E, Adaptive L σ g s C f V₀ x₀ y₀ F₀ ω)
    (b : MeasurableSet E) (d : MeasurableSet F₀) :
    weighted s (priceWeight L σ s t h) E ≤ payment g.m k *
      weighted s (priceWeight L σ s t h) F₀ := by
  rw [← slice_sum s (Scores L σ f) (extreme g.m),Measure.sum_apply _ b,Measure.sum_apply _ d,
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum (on_scan e n w r j a)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
