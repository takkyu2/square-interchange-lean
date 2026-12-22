module

public import Toth.LatticeBox

/-! Choose the radii of one colour at a time. Earlier squares are always at least as large. -/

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


def colour (p : Site) := (p.1 % 2 + 2*(p.2 % 2)).toNat

theorem colour_le (p : Site) : colour p ≤ 3 := by unfold colour;omega

theorem colour_eq (h : colour p = colour q) (e : rad p q ≤ 1) : p = q := by
  unfold colour at h
  unfold rad Budgeting.separation at e
  exact Prod.ext (by omega) (by omega)

def reach (k : ℕ) (σ : Site → Fin (k+1)) (p : Site) := (13-colour p)*k + (σ p).val

theorem reach_lower (σ : Site → Fin (k+1)) (p : Site) : 10*k ≤ reach k σ p :=
  (Nat.mul_le_mul_right k (show 10 ≤ 13-colour p by have := colour_le p;omega)).trans
    (Nat.le_add_right _ _)

theorem reach_upper (σ : Site → Fin (k+1)) (p : Site) : reach k σ p ≤ 14*k := by
  unfold reach
  have g := Nat.mul_le_mul_right k (show 13-colour p ≤ 13 by omega)
  have := (σ p).isLt
  omega

theorem reach_order (h : colour q < colour p) (σ τ : Site → Fin (k+1)) :
    reach k σ p ≤ reach k τ q := by
  unfold reach
  have b := Nat.mul_le_mul_right k (show 13-colour p+1 ≤ 13-colour q by
    have := colour_le p;omega)
  rw [Nat.add_mul,one_mul] at b
  have := (σ p).isLt
  omega

def inside (L : Lattice k D) (σ : Site → Fin (k+1)) (p x : Site) :=
  rad x (L.anchor p) ≤ reach k σ p

structure Wins (L : Lattice k D) (σ : Site → Fin (k+1)) (p x : Site) : Prop where
  label : p ∈ L.labels
  fits : inside L σ p x
  fresh : ∀ q ∈ L.labels, colour q < colour p → ¬inside L σ q x

theorem Wins.unique (a : Wins L σ p x) (b : Wins L σ q x) : p = q := by
  have h := (separation_triangle (L.anchor p) x (L.anchor q)).trans
    (Nat.add_le_add ((separation_comm ..).le.trans (a.fits.trans (reach_upper ..)))
      (b.fits.trans (reach_upper ..)))
  exact colour_eq (le_antisymm
    (le_of_not_gt fun t => a.fresh _ b.label t b.fits)
    (le_of_not_gt fun t => b.fresh _ a.label t a.fits)) (L.close a.label b.label (by
      unfold rad;omega))

theorem winner (L : Lattice k D) (σ : Site → Fin (k+1)) (e : x ∈ D) :
    ∃ p, Wins L σ p x := by
  let S := L.labels.filter fun p => inside L σ p x
  obtain ⟨p,a,g⟩ := L.cover e
  have ne : S.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨a,g.trans (reach_lower ..)⟩⟩
  obtain ⟨q,u,w⟩ := Finset.exists_min_image S colour ne
  obtain ⟨u,t⟩ := Finset.mem_filter.mp u
  exact ⟨q,u,t,fun i j y r => y.not_ge (w i (Finset.mem_filter.mpr ⟨j,r⟩))⟩

def owner (L : Lattice k D) (σ : Site → Fin (k+1)) (x : Site) :=
  if e : x ∈ D then (winner L σ e).choose else (0:Site)

theorem wins (L : Lattice k D) (σ : Site → Fin (k+1)) (e : x ∈ D) :
    Wins L σ (owner L σ x) x := by
  rw [owner,dite_eq_left e]
  exact (winner L σ e).choose_spec

def room (L : Lattice k D) (σ : Site → Fin (k+1)) (p : Site) := area D (owner L σ) p

theorem area_mem {I : Type*} {c : Site → I} {l : I} :
    x ∈ area D c l ↔ x ∈ D ∧ c x = l := Finset.mem_filter

theorem occupant : x ∈ room L σ p ↔ x ∈ D ∧ Wins L σ p x := by
  rw [room,area_mem]
  exact and_congr_right fun e => ⟨fun u => u ▸ wins L σ e,(wins L σ e).unique⟩

theorem near_anchor (u : p ∈ L.labels) (h : x ∈ D) (a : rad x (L.anchor p) ≤ 3*k) :
    x ∈ room L σ p := by
  have b := wins L σ h
  have t := (separation_triangle (L.anchor p) x (L.anchor (owner L σ x))).trans
    (Nat.add_le_add ((separation_comm ..).le.trans a) (b.fits.trans (reach_upper ..)))
  have g := L.same u b.label (by have := L.pos;unfold rad;omega)
  exact area_mem.mpr ⟨h,g.symm⟩

theorem seated (u : p ∈ L.labels) : L.anchor p ∈ room L σ p :=
  near_anchor u (L.site u) (by simp [rad])

theorem held_radius (h : x ∈ room L σ p) : rad x (L.anchor p) ≤ 14*k :=
  (occupant.mp h).2.fits.trans (reach_upper ..)

def Between (x y z : Site) :=
  (min x.1 z.1 ≤ y.1 ∧ y.1 ≤ max x.1 z.1) ∧
  (min x.2 z.2 ≤ y.2 ∧ y.2 ≤ max x.2 z.2)

theorem Between.symm (h : Between x y z) : Between z y x := by unfold Between at *;omega

theorem Between.shorter (h : Between x y z) : rad y z ≤ rad x z := by
  unfold Between at h
  unfold rad Budgeting.separation
  omega

theorem Between.mem (h : Between x y z) (a : x ∈ D) (b : z ∈ D) (L : Lattice k D) :
    y ∈ D := by
  rw [L.domain] at a b ⊢
  unfold Between at h
  omega

theorem Axis.moves (α : Axis k a b) (hu : 0 ≤ u ∧ u ≤ α.last) (hv : 0 ≤ v ∧ v ≤ α.last)
    {s t : ℤ} {n : ℕ} (e : min s (α.node u) ≤ t ∧ t ≤ max s (α.node u))
    (f : (s-α.node u).natAbs ≤ n) (l : n ≤ 14*k)
    (j : (t-α.node v).natAbs ≤ n) : (s-α.node v).natAbs ≤ n := by
  by_cases q : u = v
  · exact q ▸ f
  rcases lt_or_gt_of_ne q with w|w
  · have := α.gap hu.1 w hv.2
    omega
  have := α.gap hv.1 w hu.2
  omega

theorem star (a : x ∈ room L σ p) (h : Between x y (L.anchor p)) : y ∈ room L σ p := by
  obtain ⟨a,u,i,e⟩ := occupant.mp a
  refine occupant.mpr ⟨h.mem a (L.site u) L,u,h.shorter.trans i,?_⟩
  intro q w l t
  have z := (show rad x (L.anchor p) ≤ reach k σ p from i).trans (reach_order l σ σ)
  obtain ⟨c,r⟩ := L.label.mp u
  obtain ⟨v,g⟩ := L.label.mp w
  exact e q w l (max_le
    (L.col.moves c v h.1 ((le_max_left ..).trans z) (reach_upper ..) ((le_max_left ..).trans t))
    (L.row.moves r g h.2 ((le_max_right ..).trans z) (reach_upper ..) ((le_max_right ..).trans t)))

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
