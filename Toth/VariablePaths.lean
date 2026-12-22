module

public import Toth.CompleteChannels
public import Toth.RootedTail

/-! Let the endpoints and intermediate rooms depend on the initial ledger. -/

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


variable {P : ℕ} {E : Finset Edge} {ζ η : Sample}

variable {α : Type} [Fintype α] {x₀ y₀ : α → Point} {S : Finset Site} {N₀ : Nodes α U}


variable {M₀ : Nodes α (Garden.region g L.labels S B)} {via : α → Site}

theorem reported_gates (a : recordsAt L σ s C ξ = recordsAt L σ s C ω) (U : Finset Site) :
    gates s ξ (precinct L σ U) C = gates s ω (precinct L σ U) C := by
  have j := congrArg (edgeKeys (precinct L σ U)) (congrArg keys a)
  unfold recordsAt at j
  rw [whole_keys whole_precinct,whole_keys whole_precinct] at j
  exact j

omit [Fintype α] in
theorem Rejoined.transfer (a : Rejoined L σ g s C U x₀ y₀ via ξ η)
    (e : report L σ g s ξ = report L σ g s ω)
    (v : recordsAt L σ s C ξ = recordsAt L σ s C ω) :
    Rejoined L σ g s C U x₀ y₀ via ω η :=
  ⟨by rw [a.visible,same_hidden injective_id e],(reported_outer e).compose a.outer,
    a.border.trans (reported_gates v U),by rw [← v];exact a.exterior,a.done⟩

omit [Fintype α] in
theorem demand_meas : MeasurableSet {ω | Demand L σ g s C Y₁ N₀ ω} := by
  apply Knowable.meas (L := L) (σ := σ) (g := g) (s := s) (C := C)
  rintro ω ⟨x,y,b,c,f⟩ ξ e v
  have a := reported_gates v U
  exact ⟨x,y,⟨fun i => a.ge (b.key i),fun i => a.ge (b.endKey i),b.inj,b.ends⟩,c,
    fun η h => f η (h.transfer e v)⟩

def Wants (α : Type) [Fintype α] (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge)
    (s : ℝ) (C : Set Site) (U : Finset Site) (Y : Set Sample) (ω : Sample) :=
  ∃ (x y : α → Point) (via : α → Site), Cue.Requests s ω (precinct L σ U) C x y ∧
    (∀ i, via i ∈ U) ∧ ∀ η, Rejoined L σ g s C U x y via ω η → η ∈ Y

theorem Wants.demand (a : Wants α L σ g s C U Y₁ ω) :
    ∃ f : Nodes α U, Demand L σ g s C Y₁ f ω := by
  obtain ⟨x,y,v,t,l,r⟩ := a
  exact ⟨(fun i => ⟨_,(precinct_mem.mp (mem_gates.mp (t.key i)).inside).2⟩,
    fun i => ⟨_,l i⟩,fun i => ⟨_,(precinct_mem.mp (mem_gates.mp (t.endKey i)).inside).2⟩),
    x,y,t,⟨fun _ => rfl,fun _ => rfl⟩,r⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
