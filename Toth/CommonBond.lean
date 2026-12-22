module

public import Toth.TrailBound

/-! Two consecutive labels along an axis share at least one physical bond, for every realized choice of the radii. -/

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


theorem Axis.between_nodes (α : Axis k a b) (pk : 0 < k) {j : ℤ}
    (m : 0 ≤ u ∧ u ≤ α.last) (n : 0 ≤ v ∧ v ≤ α.last)
    (t : 0 ≤ w ∧ w ≤ α.last)
    (h : min (α.node u) (α.node v) ≤ j ∧ j ≤ max (α.node u) (α.node v))
    (l : (j-α.node w).natAbs ≤ 14*k) : min u v ≤ w ∧ w ≤ max u v := by
  constructor
  · by_contra! e
    have := α.gap t.1 (show w < u by omega) m.2
    have := α.gap t.1 (show w < v by omega) n.2
    omega
  by_contra! e
  have := α.gap m.1 (show u < w by omega) t.2
  have := α.gap n.1 (show v < w by omega) t.2
  omega

theorem two_owners (a : p ∈ L.labels) (b : q ∈ L.labels)
    (c : span p q = 1) (j : Between (L.anchor p) x (L.anchor q)) :
    x ∈ room L σ p ∨ x ∈ room L σ q := by
  have y := j.mem (L.site a) (L.site b) L
  have r := (wins L σ y).label
  have z : x ∈ room L σ (owner L σ x) := area_mem.mpr ⟨y,rfl⟩
  have t := max_le_iff.mp (held_radius z)
  have f := L.col.between_nodes L.pos (L.label.mp a).1 (L.label.mp b).1 (L.label.mp r).1
    j.1 t.1
  have g := L.row.between_nodes L.pos (L.label.mp a).2 (L.label.mp b).2 (L.label.mp r).2
    j.2 t.2
  have e : owner L σ x = p ∨ owner L σ x = q := by
    rw [Prod.ext_iff,Prod.ext_iff]
    unfold span at c
    omega
  exact e.imp (fun k => area_mem.mpr ⟨y,k⟩) (fun k => area_mem.mpr ⟨y,k⟩)

def spansBond (e : Edge) (A B : Finset Site) :=
  e.1 ∈ A ∧ tip e ∈ B ∨ tip e ∈ A ∧ e.1 ∈ B

theorem line_edge {x : Site} (a : x ∈ A) (b : y ∈ B) (d : Disjoint A B)
    (v : ∀ z, Between x z y → z ∈ A ∨ z ∈ B) :
    ∃ e, spansBond e A B := by
  have g : x ≠ y := fun t => Finset.disjoint_left.mp d a (t.symm ▸ b)
  obtain ⟨z,h,k,l⟩ := unit_step g
  rcases v z h with u|u
  · exact line_edge u b d (fun _ t => v _ (by unfold Between at *;omega))
  let p : ↥(A ∪ B) := ⟨x,Finset.mem_union_left _ a⟩
  let q : ↥(A ∪ B) := ⟨z,Finset.mem_union_right _ u⟩
  obtain ⟨e,w⟩ := joins (x := p) (y := q) k
  refine ⟨e.val,?_⟩
  rcases w with ⟨r,t⟩|⟨r,t⟩
  · exact .inl ⟨r.symm ▸ (show p.val ∈ A from a),t.symm ▸ (show q.val ∈ B from u)⟩
  exact .inr ⟨t.symm ▸ (show p.val ∈ A from a),r.symm ▸ (show q.val ∈ B from u)⟩
termination_by span x y
decreasing_by omega

theorem common_bond (a : p ∈ L.labels) (b : q ∈ L.labels) (c : span p q = 1) :
    ∃ e, spansBond e (room L σ p) (room L σ q) := by
  have d : p ≠ q := fun h => by simp [span,h] at c
  exact line_edge (seated a) (seated b) (no_overlap d) (fun _ t => two_owners a b c t)

def bond (L : Lattice k D) (σ : Site → Fin (k+1)) (e : Garden.Link) : Edge :=
  if h : ∃ u, spansBond u (room L σ e.1) (room L σ e.2) then h.choose else (0,false)

structure BondLink (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site)
    (e : Edge) (p q : Site) : Prop where
  first : p ∈ U
  last : q ∈ U
  distinct : p ≠ q
  bridge : spansBond e (room L σ p) (room L σ q)

theorem trail_bond {t : List Garden.Link} (b : U ⊆ L.labels)
    (w : Trail U x y t) (j : (p,q) ∈ t) : BondLink L σ U (bond L σ (p,q)) p q := by
  obtain ⟨l,r,v⟩ := w.valid j
  have a := common_bond (σ := σ) (b l) (b r) v
  refine ⟨l,r,fun k => by simp [span,k] at v,?_⟩
  rw [bond,dite_eq_left a]
  exact a.choose_spec

theorem BondLink.inside (h : BondLink L σ U e p q) : e ∈ core (precinct L σ U) := by
  rcases h.bridge with ⟨a,b⟩|⟨a,b⟩
  · exact core_iff.mpr ⟨precinct_room h.first a,precinct_room h.last b⟩
  exact core_iff.mpr ⟨precinct_room h.last b,precinct_room h.first a⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
