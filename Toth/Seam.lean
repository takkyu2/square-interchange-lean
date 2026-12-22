module

public import Toth.DimensionsBox

/-! A candidate seam sees only the choices of earlier colours. -/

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


def freeOf (L : Lattice k D) (σ : Site → Fin (k+1)) (p x : Site) :=
  ∀ q ∈ L.labels, colour q < colour p → ¬inside L σ q x

def border (L : Lattice k D) (p : Site) (e : Edge) :=
  min (rad e.1 (L.anchor p)) (rad (tip e) (L.anchor p))

def trial (k : ℕ) (p : Site) (a : Fin (k+1)) := (13-colour p)*k + a.val

def seam (L : Lattice k D) (σ : Site → Fin (k+1)) (p : Site) (a : Fin (k+1)) :=
  (core D).filter fun e => freeOf L σ p e.1 ∧ freeOf L σ p (tip e) ∧
    border L p e = trial k p a ∧ rad e.1 (L.anchor p) ≠ rad (tip e) (L.anchor p)

theorem seam_mem : e ∈ seam L σ p a₀ ↔ e ∈ core D ∧ freeOf L σ p e.1 ∧
    freeOf L σ p (tip e) ∧ border L p e = trial k p a₀ ∧
    rad e.1 (L.anchor p) ≠ rad (tip e) (L.anchor p) := Finset.mem_filter

theorem seam_unique (h : e ∈ seam L σ p a₀) (j : e ∈ seam L σ p a₁) : a₀ = a₁ := by
  have y := (seam_mem.mp h).2.2.2.1.symm.trans (seam_mem.mp j).2.2.2.1
  exact Fin.ext (Nat.add_left_cancel y)

theorem seam_disjoint (t : a₀ ≠ a₁) :
    Disjoint (seam L σ p a₀) (seam L σ p a₁) :=
  Finset.disjoint_left.mpr fun _ x y => t (seam_unique x y)

def earlier (L : Lattice k D) (p : Site) (σ τ : Site → Fin (k+1)) :=
  ∀ q ∈ L.labels, colour q < colour p → σ q = τ q

theorem earlier.free (h : earlier L p σ τ) (x : Site) :
    freeOf L σ p x ↔ freeOf L τ p x := by
  unfold freeOf inside reach
  exact forall_congr' fun q => forall_congr' fun l => forall_congr' fun a => by rw [h q l a]

theorem earlier.fixed (h : earlier L p σ τ) (a : Fin (k+1)) :
    seam L σ p a = seam L τ p a := by
  ext e
  rw [seam_mem,seam_mem,h.free,h.free]

theorem seam_close (h : e ∈ seam L σ p a₀) (w : Trace.adjacent x e) :
    rad x (L.anchor p) ≤ 14*k+1 := by
  have g : trial k p a₀ ≤ 14*k := reach_upper (fun _ => a₀) p
  have d := (seam_mem.mp h).2.2.2.1.le.trans g
  have u := edge_near (x := e.1) (y := tip e) (Or.inl rfl) (Or.inr rfl)
  have c := separation_triangle e.1 (tip e) (L.anchor p)
  have o := separation_triangle (tip e) e.1 (L.anchor p)
  rw [separation_comm (tip e) e.1] at o
  unfold border rad at *
  rcases w with rfl|rfl <;> omega

theorem seam_local (a : p ∈ L.labels) (b : q ∈ L.labels)
    (h : e ∈ seam L σ p a₀) (j : e ∈ incident (room L σ q)) : rad p q ≤ 1 := by
  obtain ⟨x,y,t⟩ := incident_mem.mp j
  exact L.close a b ((separation_triangle _ x _).trans ((Nat.add_le_add
    ((separation_comm ..).le.trans (seam_close h t)) (held_radius y)).trans (by omega)))

theorem seam_pair (a : p ∈ L.labels) (b : q ∈ L.labels)
    (h : e ∈ seam L σ p a₀) (j : e ∈ seam L τ q a₁) : rad p q ≤ 1 := by
  have i : rad (L.anchor p) (L.anchor q) ≤ 28*k+2 :=
    (separation_triangle _ e.1 _).trans ((Nat.add_le_add
      ((separation_comm ..).le.trans (seam_close h (Or.inl rfl)))
      (seam_close j (Or.inl rfl))).trans (by omega))
  have close {u v : ℤ} {a b : ℤ} (g : Axis k a b)
      (t : 0 ≤ u ∧ u ≤ g.last) (w : 0 ≤ v ∧ v ≤ g.last)
      (e : (g.node u - g.node v).natAbs ≤ 28*k+2) : (u-v).natAbs ≤ 1 := by
    have := L.pos
    by_contra h
    by_cases y : v < u
    · have := g.far w.1 (show v+1 < u by omega) t.2
      omega
    have := g.far t.1 (show u+1 < v by omega) w.2
    omega
  obtain ⟨c,d⟩ := L.label.mp a
  obtain ⟨r,t⟩ := L.label.mp b
  exact max_le (close L.col c r ((le_max_left ..).trans i))
    (close L.row d t ((le_max_right ..).trans i))

def selected (L : Lattice k D) (σ : Site → Fin (k+1)) (p : Site) :=
  seam L σ p (σ p)

theorem opposite (a : p ∈ L.labels) (h : e ∈ selected L σ p) :
    (e.1 ∈ room L σ p ∧ tip e ∉ room L σ p) ∨
    (tip e ∈ room L σ p ∧ e.1 ∉ room L σ p) := by
  obtain ⟨h,u,v,j,b⟩ := seam_mem.mp h
  obtain ⟨l,r⟩ := core_iff.mp h
  change min _ _ = reach k σ p at j
  rcases lt_or_gt_of_ne b with t|t
  · rw [min_eq_left t.le] at j
    exact .inl ⟨occupant.mpr ⟨l,a,j.le,u⟩,fun i =>
      (j.ge.trans_lt t).not_ge (occupant.mp i).2.fits⟩
  rw [min_eq_right t.le] at j
  exact .inr ⟨occupant.mpr ⟨r,a,j.le,v⟩,fun i =>
    (j.ge.trans_lt t).not_ge (occupant.mp i).2.fits⟩

theorem selected_wall (a : p ∈ L.labels) (h : e ∈ selected L σ p) :
    e ∈ walls (room L σ p) := by
  have g : e ∈ incident (room L σ p) := by
    rw [incident_mem]
    rcases opposite a h with t|t
    · exact ⟨_,t.1,Or.inl rfl⟩
    exact ⟨_,t.1,Or.inr rfl⟩
  rw [← parts] at g
  exact (Finset.mem_union.mp g).resolve_right fun y => by
    have m := core_iff.mp y
    rcases opposite a h with t|t
    · exact t.2 m.2
    exact t.2 m.1

theorem first_wall (h : side e x y) (u : x ∈ room L σ p) (v : y ∈ room L σ q)
    (l : colour p < colour q) : e ∈ selected L σ p := by
  obtain ⟨h₁,a,b,c⟩ := occupant.mp u
  obtain ⟨h₂,d,_,g⟩ := occupant.mp v
  have j := g p a l
  have n : freeOf L σ p y := fun _ i t => g _ i (t.trans l)
  have t : span x y ≤ 1 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [span,tip,step] <;> split <;> decide
  have t' : rad x y ≤ 1 := by unfold rad Budgeting.separation span at *;omega
  have w := separation_triangle y x (L.anchor p)
  rw [separation_comm y x] at w
  change rad x (L.anchor p) ≤ reach k σ p at b
  change ¬rad y (L.anchor p) ≤ reach k σ p at j
  change rad y _ ≤ rad x y + rad x _ at w
  have k₁ : rad x (L.anchor p) = reach k σ p := by omega
  have k₂ : rad x (L.anchor p) < rad y (L.anchor p) := by omega
  rw [selected,seam_mem,border,core_iff]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨h₁,h₂⟩,c,n,(min_eq_left k₂.le).trans k₁,k₂.ne⟩
  exact ⟨⟨h₂,h₁⟩,n,c,(min_eq_right k₂.le).trans k₁,k₂.ne'⟩

theorem internal_wall (h : e ∈ core D) (j : owner L σ e.1 ≠ owner L σ (tip e)) :
    ∃ p ∈ L.labels, e ∈ selected L σ p := by
  obtain ⟨x,y⟩ := core_iff.mp h
  have u := wins L σ x
  have v := wins L σ y
  have a := occupant.mpr ⟨x,u⟩
  have b := occupant.mpr ⟨y,v⟩
  have i := connected_labels u.label v.label fun g => Finset.disjoint_left.mp g
    (incident_mem.mpr ⟨_,a,(Or.inl rfl : Trace.adjacent e.1 e)⟩)
    (incident_mem.mpr ⟨_,b,Or.inr rfl⟩)
  have l : colour (owner L σ e.1) ≠ colour (owner L σ (tip e)) :=
    fun t => j (colour_eq t i)
  rcases lt_or_gt_of_ne l with l|l
  · exact ⟨_,u.label,first_wall (.inl ⟨rfl,rfl⟩) a b l⟩
  exact ⟨_,v.label,first_wall (.inr ⟨rfl,rfl⟩) b a l⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
