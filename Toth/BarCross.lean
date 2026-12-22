module

public import Toth.Bars

/-! A turn crosses the last strip after the previous turn in the appropriate directed order. -/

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

namespace Tube

open Planar Grid

namespace Course

namespace Bars

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

def Spaced (a b : Bar) := a.column ≠ b.column ∨
  a.place+200 ≤ b.place ∨ b.place+200 ≤ a.place

def Order (a b r : Bar) : List Bar → Prop
  | [] => a = b
  | u::_ => u.column = r.column ∧
      (if b.pos then u.place+200 ≤ r.place else r.place+200 ≤ u.place)

theorem apart (hn : 0 < n) (ha : Small a) (hb : Small b) (t : Spaced a b)
    (p q : Bool) : Apart n (lip n a p) (lip n b q) := by
  intro x w y l
  by_contra! g
  have a₁ := g (true,true)
  have a₂ := g (false,true)
  have a₃ := g (true,false)
  have a₄ := g (false,false)
  have r := small_bound ha n
  have s := small_bound hb n
  simp only [coord,axis,Bool.false_eq_true,ite_true,ite_false] at a₁ a₂ a₃ a₄
  rcases t with e|e|e
  · rcases a with ⟨_|_,_,_⟩ <;> rcases b with ⟨_|_,_,_⟩ <;>
      simp [lip,lengthwise,transverse] at e w l r s <;> split_ifs at w l <;> omega
  · have f := mul_le_mul_of_nonneg_right e (Int.natCast_nonneg n)
    rw [add_mul] at f
    simp only [lip,transverse,lengthwise,mem_ofPred_eq] at w l
    split_ifs at w l <;> omega
  have f := mul_le_mul_of_nonneg_right e (Int.natCast_nonneg n)
  rw [add_mul] at f
  simp only [lip,transverse,lengthwise,mem_ofPred_eq] at w l
  split_ifs at w l <;> omega

theorem disjoint (hn : 0 < n) (ha : Small a) (hb : Small b) (t : Spaced a b) :
    Disjoint (input n a) (input n b) := by
  refine Set.disjoint_left.mpr fun _ u v => ?_
  obtain ⟨_,g⟩ := apart hn ha hb t _ _ _ u _ v
  omega

theorem wide_enough (b : Bar) (hn : 0 < n) : Apart n (input n b) (output n b) := by
  intro x t y h
  refine ⟨(b.pos,b.column),?_⟩
  rcases b with ⟨_|_,_,_|_⟩ <;>
    simp [input,output,lip,lengthwise,axis,coord] at t h ⊢ <;> omega

def Between (a b c : ℤ) := a < b ∧ b < c ∨ c < b ∧ b < a

theorem transverse_meet (t : Walk U α β) (w : Walk W ξ η)
    (h : ∀ x ∈ W, Between α.1 x.1 β.1)
    (j : ∀ x ∈ U, Between ξ.2 x.2 η.2) : ∃ z ∈ U, z ∈ W := by
  suffices ∃ z ∈ W, z ∈ U from by obtain ⟨z,a,b⟩ := this; exact ⟨z,b,a⟩
  unfold Between at h j
  rcases le_total α.1 β.1 with a|a <;> rcases le_total ξ.2 η.2 with b|b
  · exact cross w t (fun _ e => by have := h _ e;omega) (fun _ e => by have := j _ e;omega)
  · exact cross w.flip t (fun _ e => by have := h _ e;omega) (fun _ e => by have := j _ e;omega)
  · exact cross w t.flip (fun _ e => by have := h _ e;omega) (fun _ e => by have := j _ e;omega)
  exact cross w.flip t.flip (fun _ e => by have := h _ e;omega) (fun _ e => by have := j _ e;omega)

theorem cap_lane (x : Site) (g : x ∈ output n b) (i : ℕ) : x ∈ lane n i b := by
  obtain ⟨_,p,q⟩ := g
  have t := mul_nonneg (Int.natCast_nonneg i) (Int.natCast_nonneg n)
  unfold lane
  simp only [mem_ofPred_eq];omega

theorem lane_bound (h : Small b) (l : i ≤ 64) (_hn : 0 < n) (w : x ∈ lane n i b) :
    -(16000*(n:ℤ)) < transverse b x ∧ transverse b x < 16000*n := by
  have s := small_bound h n
  have k := mul_le_mul_of_nonneg_right
    (show (i:ℤ) ≤ 64 by omega) (Int.natCast_nonneg n)
  obtain ⟨w,j⟩ := w
  omega

theorem passage_axis (hn : 0 < n)
    (e : x ∈ edgeOf (input n b)) (f : y ∈ output n b)
    (t : -(16000*(n:ℤ)) < lengthwise b ξ ∧ lengthwise b ξ < 16000*n) :
    Between (lengthwise b x) (lengthwise b ξ) (lengthwise b y) := by
  obtain ⟨z,⟨a,_⟩,g⟩ := e
  have w := f.1
  simp only [lengthwise,span,Between] at a g w t ⊢
  cases e : b.pos <;> simp [e] at a w <;> split_ifs at * <;> omega


theorem off_axis (e : b.column ≠ r.column) (x : Site) :
    lengthwise b x = transverse r x := by
  simp only [lengthwise,transverse]
  split_ifs <;> grind

theorem ordered (hn : 0 < n) (l : i ≤ 64) (hr : Small r)
    (e : b.column ≠ r.column) (j : Order a b r Z)
    (f : x ∈ start (input n a) (footprint n i Z)) (g : y ∈ output n b)
    (u : ξ ∈ lane n i r) :
    Between (lengthwise b x) (lengthwise b ξ) (lengthwise b y) := by
  have w := lane_bound hr l hn u
  rw [← off_axis e] at w
  cases Z with
  | nil =>
    rw [Order] at j
    subst a
    exact passage_axis hn f g w
  | cons z k =>
    rw [Order] at j
    change x ∈ lane n i z at f
    have t := mul_le_mul_of_nonneg_right
      (show (i:ℤ) ≤ 64 by omega) (Int.natCast_nonneg n)
    have h := g.1
    have a : transverse z x = lengthwise b x :=
      (off_axis (b := b) (r := z) (by rw [j.1];exact e) x).symm
    obtain ⟨u₁,u₂⟩ := u
    obtain ⟨f₁,f₂⟩ := f
    rw [a] at f₁ f₂
    rw [← off_axis e] at u₁ u₂
    have j' := j.2
    unfold Between
    split_ifs at h j' <;>
      have t' := mul_le_mul_of_nonneg_right j' (Int.natCast_nonneg n) <;>
      rw [add_mul] at t' <;> omega

theorem required (hn : 0 < n) (l : i ≤ 64) (hb : Small b) (hr : Small r)
    (e : b.column ≠ r.column) (j : Order a b r Z) :
    Forced (input n a) (output n b) (input n r) (output n r)
      (lane n i b) (lane n i r) (footprint n i Z) := by
  intro x x₁ y y₁ v v₁ m m₁ S s T t w h
  have f (p) (u : p ∈ insert m T) :=
    ordered hn l hr e j x₁ y₁ (show p ∈ lane n i r from
      u.elim (fun k => k.symm ▸ cap_lane _ m₁ _) (fun k => t k))
  have g (p) (u : p ∈ insert y S) := by
    have a : p ∈ lane n i b :=
      u.elim (fun k => k.symm ▸ cap_lane _ y₁ _) (fun k => s k)
    have b := lane_bound hb l hn a
    rw [← off_axis e.symm] at b
    exact passage_axis hn v₁ m₁ b
  have meets : ∃ z ∈ insert y S, z ∈ insert m T := by
    rcases b with ⟨_|_,_,_⟩ <;> rcases r with ⟨_|_,_,_⟩ <;> simp at e
    · exact transverse_meet w h f g
    obtain ⟨p,a,b⟩ := transverse_meet h w g f
    exact ⟨p,b,a⟩
  obtain ⟨p,c,d⟩ := meets
  exact ⟨p,c.resolve_left (by intro t; have := f _ d; subst p;unfold Between at this;omega),
    d.resolve_left (by intro t; have := g _ c; subst p;unfold Between at this;omega)⟩


end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
