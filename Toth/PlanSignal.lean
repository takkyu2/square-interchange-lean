module

public import Toth.TakeOffer
public import Toth.OrdinaryEvents

/-! A repair certificate and its exact energy depend only on the count and gap information on actual labels. -/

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


variable {R T R' T' F₀ : Log} {a b c a₃ b₃ : Point}
  {n : ℕ} {t₀ : List Site} {l₀ : List (Point × Point)}
  {K : ℝ≥0∞} {ρ : Log → ℝ≥0∞} {mask : Finset Point → Point → Bool}
  {lab : Site → Site}

variable {u₁ : PanelRead L σ s} {X₁ Y₁ Z₁ : Set Sample}


variable {P₀ : ℕ} {E : Finset Edge} {ζ η : Sample}

variable {α : Type} [Fintype α] {x₀ y₀ : α → Point} {S : Finset Site} {N₀ : Nodes α U}


open Ear KeyEdit Planar

variable {P Q P' Q' : Route} {v₀ : Site → Bool} {sw : Bool}
  {l₁ l₂ l₃ l₄ l₅ l₆ : List Point} {jobs : List (Job Point)}
  {keep : Point → Bool} {O : Type} {ok : Point → Prop} {idx : Point → O}
  {V₀ : Finset (Point ⊕ Point)} {r₀ r₁ : Point → Point ⊕ Point}

variable {H₀ : Point → Prop} {r₂ : Point → Point ⊕ Point}

variable {S : Finset Site} {V₁ : Finset Site → Site → Bool} {V₂ : Finset Site → Point → Bool}
  {y₁ y₂ : Point}

variable {V₃ : Finset Site → Site → Bool} {n₀ : ℕ}

variable {σ₁ σ₂ : Signal} {u₀ : Key} {κ : Rename} {W₀ : Finset Key}
  {R₀ R₁ : Event} {T₀ : PairTest} {z₀ : Point × Point} {μ : Measure Sample}

def SameSigns (V : Finset Site) (σ₁ σ₂ : Signal) :=
  ∀ p ∈ V, σ₁.count p = σ₂.count p ∧ (σ₁.bad p ↔ σ₂.bad p)

theorem SameSigns.red (a : SameSigns V σ₁ σ₂) (g : Gauge) :
    Garden.red g V σ₁ = Garden.red g V σ₂ := by
  refine Finset.filter_congr fun t _ => ?_
  rw [value_eq,value_eq]
  suffices e : mass (danger g σ₁) (parcel V g.w t) = mass (danger g σ₂) (parcel V g.w t) by rw [e]
  refine Finset.sum_congr rfl fun p m => ?_
  have u := a _ (Finset.mem_filter.mp m).1
  simp [danger,extra,u]

theorem SameSigns.rate (a : SameSigns V σ₁ σ₂) (b : p ∈ V) (g : Gauge) :
    rateAt g σ₁ p = rateAt g σ₂ p := by simp [rateAt,extra,a _ b]

theorem SameSigns.mass (a : SameSigns V σ₁ σ₂) (b : S ⊆ V) (g : Gauge) :
    Garden.mass (rateAt g σ₁) S = Garden.mass (rateAt g σ₂) S :=
  Finset.sum_congr rfl fun _ t => a.rate (b t) g

theorem SameSigns.plan (a : SameSigns V σ₁ σ₂) (b : repair g V σ₁ z S B) :
    repair g V σ₂ z S B := by
  have t := (Complete.toCandidate b).sub
  have m := a.mass t g
  unfold repair
  rw [← a.red g]
  refine ⟨⟨t,(Complete.toCandidate b).chosen,(Complete.toCandidate b).connected,?_⟩,?_,
    Complete.tiles b,?_⟩
  · intro u
    rw [← m]
    exact (Complete.toCandidate b).area u
  · intro x j h
    exact Complete.seeds b x j (by rwa [a.rate j g])
  rw [← m,← a.mass (Finset.sdiff_subset.trans grow_le) g]
  exact Complete.rim b

def FixedPlan (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (S B : Finset Site) (n : ℕ) (ω : Sample) :=
  (∃ z, repair g L.labels (information L σ g s ω) z S B) ∧ energy L σ s g S ω = n

theorem FixedPlan.transfer (p : FixedPlan L σ g s S B n ω)
    (a : SameSigns L.labels (information L σ g s ω) (information L σ g s ξ)) :
    FixedPlan L σ g s S B n ξ := by
  obtain ⟨⟨_,w⟩,e⟩ := p
  exact ⟨⟨_,a.plan w⟩,(a.mass (Complete.toCandidate w).sub g).symm.trans e⟩

theorem plan_meas : MeasurableSet {ω | FixedPlan L σ g s S B n ω} :=
  countable_event (scan_meas s (Scores L σ id) (extreme g.m)) fun _ p _ e =>
    FixedPlan.transfer p (fun _ b => identified injective_id e.symm b)

theorem plan_retained (p : FixedPlan L σ g s S B n ω)
    (a : door D u₀.2) (b : SameTests s (Scores L σ id) (extreme g.m) ω (reduce ω u₀ 6 κ)) :
    FixedPlan L σ g s S B n (reduce ω u₀ 6 κ) :=
  p.transfer (fun _ u => ⟨(seam_fixed a _ _).symm,
    not_congr (b _ ((label_used injective_id).mpr ⟨_,u,rfl⟩)).symm⟩)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
