module

public import Toth.Colouring

/-! The selected cells are connected, with uniformly bounded paths to their centres. -/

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


def side (e : Edge) (x y : Site) :=
  e.1 = x ∧ tip e = y ∨ e.1 = y ∧ tip e = x

theorem side.symm {e : Edge} (h : side e x y) : side e y x := Or.symm h

theorem edge_near {e : Edge} (h : Trace.adjacent x e) (j : Trace.adjacent y e) :
    rad x y ≤ 1 := by
  rcases h with rfl|rfl <;> rcases j with rfl|rfl <;>
    simp [rad,Budgeting.separation,tip,step] <;> split <;> decide

theorem joins {x y : A} (h : span x.val y.val = 1) : joined A x y := by
  have f (p q : A) (b : Bool) (g : tip (p.val,b) = q.val) :
      joined A p q ∧ joined A q p := by
    have j : (p.val,b) ∈ core A := core_iff.mpr ⟨p.property,g.symm ▸ q.property⟩
    exact ⟨⟨⟨_,j⟩,.inl ⟨rfl,g⟩⟩,⟨⟨_,j⟩,.inr ⟨rfl,g⟩⟩⟩
  unfold span at h
  by_cases a : x.val.1 < y.val.1
  · exact (f x y false (by ext <;> simp [tip,step] <;> omega)).1
  by_cases b : y.val.1 < x.val.1
  · exact (f y x false (by ext <;> simp [tip,step] <;> omega)).2
  by_cases c : x.val.2 < y.val.2
  · exact (f x y true (by ext <;> simp [tip,step] <;> omega)).1
  exact (f y x true (by ext <;> simp [tip,step] <;> omega)).2

theorem unit_step (h : x ≠ z) :
    ∃ y, Between x y z ∧ span x y = 1 ∧ span y z + 1 = span x z := by
  have a : x.1 ≠ z.1 ∨ x.2 ≠ z.2 := by
    by_contra! d
    exact h (Prod.ext d.1 d.2)
  by_cases i : x.1 < z.1
  · exact ⟨(x.1+1,x.2),by simp only [Between,span];omega⟩
  by_cases j : z.1 < x.1
  · exact ⟨(x.1-1,x.2),by simp only [Between,span];omega⟩
  by_cases u : x.2 < z.2
  · exact ⟨(x.1,x.2+1),by simp only [Between,span];omega⟩
  exact ⟨(x.1,x.2-1),by simp only [Between,span];omega⟩

theorem along {u v : A} (l : ∀ x, Between u.val x v.val → x ∈ A) :
    Along (joined A) u v (span u.val v.val) := by
  by_cases e : u.val = v.val
  · have h := Subtype.ext e
    subst u
    simpa [span] using (Along.refl (R := joined A) v)
  obtain ⟨y,p,h,j⟩ := unit_step e
  let w : A := ⟨y,l y p⟩
  have t : ∀ x, Between w.val x v.val → x ∈ A := by
    intro x a
    apply l
    change Between y x v.val at a
    unfold Between at *
    omega
  rw [← j]
  exact Along.more (joins (x := u) (y := w) h) (along t)
termination_by span u.val v.val
decreasing_by exact j ▸ Nat.lt_succ_self _

theorem near_bound (g : x ∈ room L σ p) : span x (L.anchor p) ≤ 28*k := by
  have t := held_radius g
  unfold rad Budgeting.separation at t
  unfold span
  omega

theorem short (u : p ∈ L.labels) : Short (room L σ p) (56*k) := by
  let a : room L σ p := ⟨L.anchor p,seated u⟩
  intro x y
  refine ⟨_,?_,(along (u := x) (v := a) fun _ b => star x.property b).trans
    (along (u := a) (v := y) fun _ b => star y.property b.symm)⟩
  have i := near_bound x.property
  have j := near_bound y.property
  change span _ (L.anchor p) + span (L.anchor p) _ ≤ _
  unfold span at *
  omega
end Layout
end Renewal
end Account
end Room
end Trace
end Toth
