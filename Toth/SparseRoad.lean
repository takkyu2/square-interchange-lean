module

public import Toth.LaneCommands

/-! Fix two shortest paths per requested passage using only the three specified labels. Count the union of physical bonds. -/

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


variable {E : Finset Edge} {α : Type} {u₀ v₀ a b c : Point}
  {i₀ j₀ : α} {t₀ t₁ : List Garden.Link} {p₀ p₁ : Garden.Link}


variable {l l' : List Point} {R : Log}

variable {x₀ y₀ : α → Point} {via : α → Site} {paths : α → List Point} {n : ℕ}


abbrev Nodes (α : Type) (U : Finset Site) := (α → ↥U) × (α → ↥U) × (α → ↥U)

variable {N₀ : Nodes α U} {d₀ : α × Bool}

def LinkedArea (U : Finset Site) (n : ℕ) :=
  ∀ x ∈ U, ∀ y ∈ U, Simple U x y (Garden.best U x y) n

theorem linked_region (L : Lattice k D) {S : Finset Site}
    (t : Joined L.labels (large L.labels g.w) S B z) (r : Garden.Regular g) :
    LinkedArea (Garden.region g L.labels S B) (33 * extent g.w S B) :=
  fun _ a _ b => t.best ⟨_,_,rfl⟩ a b r.W

def legFrom (f : Nodes α U) (j : α × Bool) : ↥U :=
  if j.2 then f.2.1 j.1 else f.1 j.1

def legTo (f : Nodes α U) (j : α × Bool) : ↥U :=
  if j.2 then f.2.2 j.1 else f.2.1 j.1

def course (f : Nodes α U) (j : α × Bool) :=
  Garden.best U (legFrom f j) (legTo f j)

theorem LinkedArea.course_ok (b : LinkedArea U n) (f : Nodes α U) (j : α × Bool) :
    Simple U (legFrom f j) (legTo f j) (course f j) n :=
  b _ (legFrom f j).property _ (legTo f j).property

theorem LinkedArea.used (b : LinkedArea U n) (l : U ⊆ L.labels)
    (t : p₀ ∈ course N₀ d₀) :
    BondLink L σ U (bond L σ p₀) p₀.1 p₀.2 :=
  trail_bond l (b.course_ok N₀ d₀).steps t

variable [Fintype α]

def roads (L : Lattice k D) (σ : Site → Fin (k+1)) (f : Nodes α U) :=
  Finset.univ.biUnion fun j => (course f j).toFinset.image (bond L σ)

theorem road_used (L : Lattice k D) (σ : Site → Fin (k+1))
    (t : p₀ ∈ course N₀ d₀) : bond L σ p₀ ∈ roads L σ N₀ :=
  Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ d₀,Finset.mem_image_of_mem _ (List.mem_toFinset.mpr t)⟩

theorem LinkedArea.internal (b : LinkedArea U n) (l : U ⊆ L.labels) (f : Nodes α U) :
    roads L σ f ⊆ core (precinct L σ U) := by
  intro e t
  obtain ⟨j,_,v⟩ := Finset.mem_biUnion.mp t
  obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp v
  exact (b.used l (List.mem_toFinset.mp h)).inside

theorem LinkedArea.cost (b : LinkedArea U n) (L : Lattice k D) (σ : Site → Fin (k+1))
    (f : Nodes α U) : (roads L σ f).card ≤ Fintype.card α * 2 * n := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => n) ?_).trans ?_)
  · intro j _
    exact Finset.card_image_le.trans ((List.toFinset_card_le _).trans (b.course_ok f j).length)
  simp [Fintype.card_prod]

def segment (L : Lattice k D) (σ : Site → Fin (k+1)) (f : Nodes α U)
    (h : Assign s ω (roads L σ f) (α × Bool)) (j : α × Bool) :=
  (course f j).map (h.arrival L σ j)

variable {h₀ : Assign s ω (roads L σ N₀) (α × Bool)} {d₁ : α × Bool}

theorem LinkedArea.segment (b : LinkedArea U n) (l : U ⊆ L.labels)
    (h : Assign s ω (roads L σ N₀) (α × Bool)) (C : Set Site) (j : α × Bool) :
    Line L σ U s ω C (legFrom N₀ j) (legTo N₀ j) (Layout.segment L σ N₀ h j) :=
  h.line C _ l (b.course_ok N₀ j).steps (fun _ v => road_used L σ v)

theorem LinkedArea.same (b : LinkedArea U n) (l : U ⊆ L.labels)
    (a : p₀ ∈ course N₀ d₀) (c : p₁ ∈ course N₀ d₁)
    (e : h₀.arrival L σ d₀ p₀ = h₀.arrival L σ d₁ p₁) : d₀ = d₁ ∧ p₀ = p₁ :=
  h₀.equal (h₀.cross _ ∅ (b.used l a) (road_used _ _ a))
    (h₀.cross _ ∅ (b.used l c) (road_used _ _ c)) (road_used _ _ a) e

theorem LinkedArea.once (b : LinkedArea U n) (l : U ⊆ L.labels)
    (h : Assign s ω (roads L σ N₀) (α × Bool)) (j : α × Bool) :
    (Layout.segment L σ N₀ h j).Nodup :=
  List.Nodup.map_on (fun _ a _ c e => (b.same l a c e).2) (b.course_ok N₀ j).unique

theorem LinkedArea.apart (b : LinkedArea U n) (l : U ⊆ L.labels)
    (h : Assign s ω (roads L σ N₀) (α × Bool)) (t : d₀ ≠ d₁) :
    (Layout.segment L σ N₀ h d₀).Disjoint (Layout.segment L σ N₀ h d₁) := by
  intro p a c
  obtain ⟨m,r,rfl⟩ := List.mem_map.mp a
  obtain ⟨u,v,e⟩ := List.mem_map.mp c
  exact t (b.same l r v e.symm).1

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
