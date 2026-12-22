module

public import Toth.Thread
public import Toth.OnePeriod

/-! Square annuli, including the joined arms at a corner of the returning path. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Planar

open Wiring

variable {r n : ℕ} {x y a b c d : Site} {U V H J : Set Site} {I : Site → ℤ}

def low (r : ℕ) : Set Site := {p | p.2 < -(r:ℤ)}
def high (r : ℕ) : Set Site := {p | (r:ℤ) < p.2}
def west (r : ℕ) : Set Site := {p | p.1 < -(r:ℤ)}
def east (r : ℕ) : Set Site := {p | (r:ℤ) < p.1}

def Rim (U : Set Site) (r n : ℕ) : Prop :=
  ∃ a b c d, Walk (U ∩ square n ∩ low r) a b ∧ Walk (U ∩ square n ∩ east r) b c ∧
    Walk (U ∩ square n ∩ high r) c d ∧ Walk (U ∩ square n ∩ west r) d a

theorem square_iff : x ∈ square n ↔
    -(n:ℤ) ≤ x.1 ∧ x.1 ≤ n ∧ -(n:ℤ) ≤ x.2 ∧ x.2 ≤ n := by
  simp [square,and_assoc]

theorem Ray.outside (h : Ray U a a I) (f : U ⊆ square n) (e : x ∉ square n) :
    I x = 0 := by
  by_cases hx : x.1 < -(n:ℤ)
  · rw [h.left (fun p hp => hx.trans_le (square_iff.mp (f hp)).1),sub_self]
  by_cases k : (n:ℤ) ≤ x.1
  · exact h.right (fun p hp => (square_iff.mp (f hp)).2.1.trans k)
  have i : x.2 < -(n:ℤ) ∨ (n:ℤ) ≤ x.2 := by
    rw [square_iff] at e
    omega
  apply h.level
  intro p hp q hq
  rcases i with d|d
  · simp [gt,d.trans_le (square_iff.mp (f hp)).2.2.1,d.trans_le (square_iff.mp (f hq)).2.2.1]
  simp [gt,not_lt.mpr ((square_iff.mp (f hp)).2.2.2.trans d),
    not_lt.mpr ((square_iff.mp (f hq)).2.2.2.trans d)]

theorem Rim.fence (m : Rim U r n) (e : x ∈ square r) :
    ∃ a I, Ray ((U ∩ square n) \ square r) a a I ∧ I x = 1 := by
  obtain ⟨a,b,c,d,l,s,h,w⟩ := m
  obtain ⟨lo,il⟩ := l.ray
  obtain ⟨rt,ir⟩ := s.ray
  obtain ⟨hi,ih⟩ := h.ray
  obtain ⟨lt,iw⟩ := w.ray
  obtain ⟨x₁,x₂,x₃,x₄⟩ := square_iff.mp e
  have L : lo x = 0 := il.level (fun _ hp _ hq => by
    simp [gt,not_lt.mpr ((show _ < -(r:ℤ) from hp.2).le.trans x₃),
      not_lt.mpr ((show _ < -(r:ℤ) from hq.2).le.trans x₃)])
  have T : hi x = 0 := ih.level (fun _ hp _ hq => by
    simp [gt,x₄.trans_lt hp.2,x₄.trans_lt hq.2])
  have W : lt x = 0 := iw.right (fun _ hp => (show _ < -(r:ℤ) from hp.2).le.trans x₁)
  have R : rt x = 1 := by
    rw [ir.left (fun _ hp => x₂.trans_lt hp.2)]
    simp [gt,x₄.trans_lt h.left.2,not_lt.mpr ((show _ < -(r:ℤ) from l.right.2).le.trans x₃)]
  let V := (U ∩ square n) \ square r
  have il' := il.mono (V := V) (fun _ p =>
    ⟨p.1,fun q => (show _ < -(r:ℤ) from p.2).not_ge (square_iff.mp q).2.2.1⟩)
  have ir' := ir.mono (V := V) (fun _ p =>
    ⟨p.1,fun q => (show (r:ℤ) < _ from p.2).not_ge (square_iff.mp q).2.1⟩)
  have ih' := ih.mono (V := V) (fun _ p =>
    ⟨p.1,fun q => (show (r:ℤ) < _ from p.2).not_ge (square_iff.mp q).2.2.2⟩)
  have iw' := iw.mono (V := V) (fun _ p =>
    ⟨p.1,fun q => (show _ < -(r:ℤ) from p.2).not_ge (square_iff.mp q).1⟩)
  exact ⟨a,_,((il'.add ir').add ih').add iw',by simp [L,T,W,R]⟩

theorem Rim.blocks (m : Rim U r n) (e : x ∈ square r) (f : y ∉ square n)
    (h : Walk V x y) : ∃ z ∈ (U ∩ square n) \ square r, z ∈ V := by
  obtain ⟨a,I,w,q⟩ := m.fence e
  exact w.encircles h (by rw [q,w.outside (fun _ hz => hz.1.2) f]; decide)


theorem Walk.support (h : Walk U a b) : Walk {p | Walk U a p} a b := by
  induction h with
  | stay h => exact .stay (Walk.stay h)
  | more h s t ih => exact .more ih s (h.more s t)

theorem Walk.meet (h : Walk U a b) (m : Walk V x y)
    (lr : ∀ p ∈ U, x.1 < p.1 ∧ p.1 ≤ y.1)
    (du : ∀ p ∈ V, a.2 ≤ p.2 ∧ p.2 < b.2) : ∃ z, Walk U a z ∧ Walk V x z := by
  exact cross h.support m.support (fun p hp => lr p (Walk.right hp))
    (fun p hp => du p (Walk.right hp))

/-- The incoming horizontal and outgoing vertical pieces at the top left
need only overlap in projection as indicated, irrespective of backtracking. -/
theorem close_corner {p : Site}
    (l : Walk (U ∩ square n ∩ low r) a b)
    (s : Walk (U ∩ square n ∩ east r) b c)
    (h : Walk (U ∩ square n ∩ high r) c d)
    (w : Walk (U ∩ square n ∩ west r) x a)
    (upwards : Walk H x y) (leftwards : Walk J d p)
    (hu : H ⊆ U ∩ square n ∩ west r) (hl : J ⊆ U ∩ square n ∩ high r)
    (lr : ∀ z ∈ H, p.1 < z.1 ∧ z.1 ≤ d.1) (du : ∀ z ∈ J, x.2 ≤ z.2 ∧ z.2 < y.2) :
    Rim U r n := by
  obtain ⟨z,uz,vz⟩ := upwards.meet leftwards.flip lr du
  exact ⟨a,b,c,z,l,s,h.join ((leftwards.join vz).mono hl),(uz.flip.mono hu).join w⟩

variable {A C : Type*} {cell : A → C} {S : C → Set Site} {keep : A → Bool}
    {p : List A}

theorem retained (e : ∀ z ∈ p, keep z = false → S (cell z) ⊆ square r)
    (h : x ∈ touched cell S p) (hx : x ∉ square r) : x ∈ touched cell S (p.filter keep) := by
  obtain ⟨u,hu,t⟩ := h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have i : keep v = true := Bool.eq_true_of_not_eq_false (fun k => hx (e v hv k t))
  exact ⟨_,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,i⟩,rfl⟩,t⟩

end Planar
end Toth
