module

public import Toth.CommandCost

/-! All choices for the second stage can be tested using the countable scan and ledger. No measurable selection of input representatives is needed. -/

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

def OuterEq (D : Finset Site) (s : ℝ) (ω ξ : Sample) :=
  ∀ i < pieces s, ∀ e ∈ walls D, (ξ i e).1 = (ω i e).1

theorem OuterEq.compose (a : OuterEq D s ω ξ) (b : OuterEq D s ξ η) : OuterEq D s ω η :=
  fun i t e y => (b i t e y).trans (a i t e y)

theorem OuterEq.local (e : OuterEq D s ω ξ) (b : LocalCap L σ g s N ω p) :
    LocalCap L σ g s N ξ p := by
  intro z t
  have q := local_door t
  have a : z.1 < pieces s := by
    obtain ⟨_,_,v⟩ := Finset.mem_biUnion.mp t
    exact Finset.mem_range.mp (Finset.mem_product.mp v).1
  change (ξ z.1 z.2).1 < N
  rw [e _ a _ (walls_iff.mpr q)]
  exact b z t

theorem reported_outer (e : report L σ g s ξ = report L σ g s ω) : OuterEq D s ω ξ := by
  intro i t u k
  obtain ⟨x,y,b⟩ := incident_mem.mp (Finset.mem_filter.mp k).1
  have w : x ∈ room L σ (owner L σ x) := area_mem.mpr ⟨y,rfl⟩
  have z := (label_used (L := L) (σ := σ) injective_id).mpr ⟨_,(wins L σ y).label,rfl⟩
  exact (scan_eq.mp e).1 i t u (walls_le z (walls_below
    (fun _ j => (area_mem.mp j).1) (incident_mem.mpr ⟨_,w,b⟩) k))

theorem Operational.transfer (o : Operational L σ g s N J U ω)
    (e : report L σ g s ξ = report L σ g s ω) : Operational L σ g s N J U ξ := by
  intro p t
  obtain ⟨a,b,c,d⟩ := o p t
  exact ⟨a,by rwa [same_hidden injective_id e],(reported_outer e).local c,d⟩

theorem Program.transfer (o : Program L σ U s ω C F₀ n)
    (e : recordsAt L σ s C ξ = recordsAt L σ s C ω) :
    Program L σ U s ξ C F₀ n := by
  have eq (d) : feed s ξ D C (owner L σ) d ↔ feed s ω D C (owner L σ) d := by
    rw [← source_mem,← source_mem,show data s D C (owner L σ) ξ = _ from e]
  refine ⟨?_,o.left,o.right,o.size⟩
  intro z t
  have v := o.valid z t
  exact ⟨v.label,v.same,(eq _).mpr v.first,(eq _).mpr v.last⟩

def Knowable (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (X : Set Sample) :=
  ∀ ω ∈ X, ∀ ξ, report L σ g s ξ = report L σ g s ω → recordsAt L σ s C ξ = recordsAt L σ s C ω →
    ξ ∈ X

theorem Knowable.meas (a : Knowable L σ g s C X) : MeasurableSet X :=
  countable_event ((scan_meas s (Scores L σ id) (extreme g.m)).prodMk
    (data_meas s D C (owner L σ))) fun ω t ξ e =>
      a ω t ξ (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem order_meas : MeasurableSet {ω | OrderReady L σ g s C N J U t₀ Y₁ ω} := by
  apply Knowable.meas (L := L) (σ := σ) (g := g) (s := s) (C := C)
  rintro ω ⟨a,l,e,⟨m,p⟩,h⟩ ξ y v
  refine ⟨a.transfer y,l,e,⟨m,p.transfer v⟩,?_⟩
  rw [y,v]
  exact h

theorem Revealed.unchanged (a : Revealed L σ g s U E P ω ξ) (C : Set Site) :
    Untouched (owner L σ) U (recordsAt L σ s C ω) (recordsAt L σ s C ξ) := by
  intro x h y
  by_cases l : x.1 ∈ D
  · unfold recordsAt
    rw [← book_at,← book_at]
    exact Iff.of_eq (congrArg (fun b : Log => (x,y) ∈ b) (a.books _ (wins L σ l).label h C))
  exact iff_of_false (fun t => l (data_mem.mp t).1.mem) (fun t => l (data_mem.mp t).1.mem)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
