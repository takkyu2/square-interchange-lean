module

public import Toth.Slim

/-! The two orders at a bend, with independent horizontal and vertical margins. -/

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

namespace Post

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}


theorem apart (_hn : 0 < n) (ha : Small a) (hb : Small b) (t : Spaced a b)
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
  by_cases e : a.column ≠ b.column
  · rcases a with ⟨_|_,_,_⟩ <;> rcases b with ⟨_|_,_,_⟩ <;>
      simp [lip,lengthwise,transverse,elbow,reach] at e w l r s <;> split_ifs at w l <;> omega
  rcases t with u|e'|e'
  · contradiction
  · have f := mul_le_mul_of_nonneg_right e' (Int.natCast_nonneg n)
    rw [add_mul] at f
    simp only [lip,transverse,lengthwise,mem_ofPred_eq,not_not.mp e] at w l
    split_ifs at w l <;> omega
  have f := mul_le_mul_of_nonneg_right e' (Int.natCast_nonneg n)
  rw [add_mul] at f
  simp only [lip,transverse,lengthwise,mem_ofPred_eq,not_not.mp e] at w l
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
    simp [input,output,lip,lengthwise,axis,coord,reach] at t h ⊢ <;> omega

theorem cap_lane (x : Site) (g : x ∈ output n b) (i : ℕ) : x ∈ lane n i b := by
  obtain ⟨_,p,q⟩ := g
  have t := mul_nonneg (Int.natCast_nonneg i) (Int.natCast_nonneg n)
  unfold lane
  simp only [mem_ofPred_eq];omega

theorem lane_bound (h : Small b) (l : i ≤ 64) (_hn : 0 < n) (w : x ∈ lane n i b) :
    -(tight b*n) < transverse b x ∧ transverse b x < tight b*n := by
  have s := small_bound h n
  have k := mul_le_mul_of_nonneg_right
    (show (i:ℤ) ≤ 64 by omega) (Int.natCast_nonneg n)
  obtain ⟨w,j⟩ := w
  unfold tight elbow at *
  split_ifs at * <;> omega

def roomFor (b : Bar) : ℤ := if b.column then 16000 else 4000

theorem tilt_size (e : b.column ≠ r.column) : tight r = roomFor b := by
  unfold tight roomFor
  split_ifs <;> grind

theorem passage_axis (hn : 0 < n)
    (e : x ∈ edgeOf (input n b)) (f : y ∈ output n b)
    (t : -(roomFor b*n) < lengthwise b ξ ∧ lengthwise b ξ < roomFor b*n) :
    Between (lengthwise b x) (lengthwise b ξ) (lengthwise b y) := by
  obtain ⟨z,⟨a,_⟩,g⟩ := e
  have w := f.1
  simp only [lengthwise,span,Between,roomFor,reach] at a g w t ⊢
  cases e : b.pos <;> simp [e] at a w <;> split_ifs at * <;> omega


theorem ordered (hn : 0 < n) (l : i ≤ 64) (hr : Small r)
    (e : b.column ≠ r.column) (j : Order a b r Z)
    (f : x ∈ start (input n a) (footprint n i Z)) (g : y ∈ output n b)
    (u : ξ ∈ lane n i r) :
    Between (lengthwise b x) (lengthwise b ξ) (lengthwise b y) := by
  have w := lane_bound hr l hn u
  rw [← off_axis e,tilt_size e] at w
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
    have slack : roomFor b * n < (reach b:ℤ)*n := by
      unfold roomFor reach
      split <;> omega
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
    rw [← off_axis e.symm,tilt_size e.symm] at b
    exact passage_axis hn v₁ m₁ b
  have meets : ∃ z ∈ insert y S, z ∈ insert m T := by
    rcases b with ⟨_|_,_,_⟩ <;> rcases r with ⟨_|_,_,_⟩ <;> simp at e
    · exact transverse_meet w h f g
    obtain ⟨p,a,b⟩ := transverse_meet h w g f
    exact ⟨p,b,a⟩
  obtain ⟨p,c,d⟩ := meets
  exact ⟨p,c.resolve_left (by intro t; have := f _ d; subst p;unfold Between at this;omega),
    d.resolve_left (by intro t; have := g _ c; subst p;unfold Between at this;omega)⟩


end Post
end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
