module

public import Toth.InsidePrice

/-! Bounds on all clock locations used by a pivot, including its entire neighbourhood of score tests. -/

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


open KeyEdit Planar
variable {A₀ : Set Site} {n : ℕ}


theorem Axis.stretch {v : ℤ} (α : Axis k a b) (p : 0 ≤ u) (q : u ≤ v) (t : v ≤ α.last) :
    α.node u + 18*k*(v-u).natAbs ≤ α.node v ∧
    α.node v ≤ α.node u + 19*k*(v-u).natAbs := by
  rcases q.eq_or_lt with rfl|q
  · simp
  have d := α.stretch p (show u ≤ v-1 by omega) (by omega)
  have l := α.step (v-1) (by omega) (by omega)
  rw [Int.sub_add_cancel] at l
  rw [show (v-u).natAbs = (v-1-u).natAbs+1 by omega,Nat.cast_add,Nat.cast_one,
    mul_add,mul_one,mul_add,mul_one]
  omega
termination_by (v-u).toNat
decreasing_by omega

theorem Axis.distance (α : Axis k a b) (p : 0 ≤ u ∧ u ≤ α.last)
    (q : 0 ≤ v ∧ v ≤ α.last) (t : (u-v).natAbs ≤ n) :
    (α.node u - α.node v).natAbs ≤ 19*k*n := by
  have z : (0:ℤ) ≤ 18*k*(v-u).natAbs := by positivity
  have z' : (0:ℤ) ≤ 18*k*(u-v).natAbs := by positivity
  have w : (19:ℤ)*k*(u-v).natAbs ≤ ↑(19*k*n : ℕ) := by exact_mod_cast Nat.mul_le_mul_left (19*k) t
  rcases le_total u v with l|l
  · have e := α.stretch p.1 l q.2
    rw [show (v-u).natAbs = (u-v).natAbs by omega] at e
    omega
  have e := α.stretch q.1 l p.2
  omega

theorem neighbour_span (a : p ∈ L.labels) (b : q ∈ L.labels) (j : rad p q ≤ r) :
    span (L.anchor p) (L.anchor q) ≤ 38*k*r := by
  have l := L.col.distance (L.label.mp a).1 (L.label.mp b).1 ((le_max_left ..).trans j)
  have t := L.row.distance (L.label.mp a).2 (L.label.mp b).2 ((le_max_right ..).trans j)
  unfold span Lattice.anchor
  dsimp
  exact (Nat.add_le_add l t).trans (by ring_nf;exact le_rfl)

def safety (k : ℕ) (g : Gauge) : ℕ := 38*k*(100*g.m^1600)+28*k+1

theorem inner_edges (v : square (4201*n) ⊆ D)
    (h : safety k g ≤ n) (a : p ∈ L.labels) (b : q ∈ L.labels)
    (j : rad p q ≤ 100*g.m^1600) (w : L.anchor p ∈ square (4200*n)) :
    incident (room L σ q) ⊆ core D := by
  intro e l
  obtain ⟨x,hx,u⟩ := incident_mem.mp l
  have d := near_bound hx
  have t := neighbour_span a b j
  have z : span e.1 (tip e) ≤ 1 := by simp [span,tip];cases e.2 <;> decide
  have f : span x (L.anchor p) ≤ 38*k*(100*g.m^1600)+28*k := by
    unfold span at *
    omega
  have r (y : Site) (hy : span x y ≤ 1) : y ∈ D := by
    apply v
    rw [square_iff] at w ⊢
    unfold safety at h
    unfold span at f hy
    omega
  rw [core_iff]
  unfold adjacent at u
  rcases u with rfl|rfl <;> constructor <;> apply r <;> unfold span at * <;> omega

theorem interior (v : square (4201*n) ⊆ D) (h : safety k g ≤ n)
    (w : ∀ p ∈ A₀, L.anchor p ∈ square (4200*n)) (s : ℝ) (σ : Site → Fin (k+1)) :
    Interior L σ g s A₀ := by
  intro p a u
  constructor
  · intro e t
    obtain ⟨A,hA,d⟩ := Finset.mem_biUnion.mp t
    obtain ⟨q,b,rfl,y⟩ := member_near injective_id a hA
    exact inner_edges v h a b y (w p u) d
  apply Finset.eq_empty_of_forall_notMem
  intro z l
  obtain ⟨q,r,f⟩ := Finset.mem_biUnion.mp l
  obtain ⟨b,y⟩ := disk_iff.mp r
  obtain ⟨i,j⟩ := Finset.mem_inter.mp (Finset.mem_product.mp f).2
  exact Finset.disjoint_left.mp (apart D) j (inner_edges v h a b y (w p u) (Finset.mem_filter.mp i).1)

theorem Interior.within (t : Interior L σ g s A₀)
    (u : ∀ p ∈ U, p ∈ L.labels ∧ p ∈ A₀) :
    InReach L σ g s U (core D) := by
  refine ⟨fun p h => (t p (u _ h).1 (u _ h).2).1,?_⟩
  intro z a
  obtain ⟨p,b,f⟩ := Finset.mem_biUnion.mp a
  rw [(t p (u _ b).1 (u _ b).2).2] at f
  contradiction

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
