module

public import Toth.SlimPrices

/-! Move a separating itinerary to a prescribed center, retaining its ordered physical visits. -/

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



variable {v w t : List Site} {R : ℕ} {B₀ : Bar} {P₀ Q₀ : List Bar}
variable {z z' : Site}

def originAt (n : ℕ) (z : Site) : Site := (z.1*n,z.2*n)

def shifted (z : Site) (a : Bar) : Bar := ⟨a.column,a.place+transverse a z,a.pos⟩

def around (z : Site) (m : ℕ) := {x | x-z ∈ square m}

def surrounds (z : Site) (U : Set Site) (r n : ℕ) := Rim {x | x+z ∈ U} r n

theorem surrounds.mono (h : surrounds z U i j) (e : U ⊆ W) : surrounds z W i j :=
  Rim.mono h (fun _ k => e k)

theorem surrounds.blocks (m : surrounds z U i j) (e : x ∈ around z i) (f : y ∉ around z j)
    (h : Walk W x y) : ∃ p ∈ U, p ∈ W ∧ p ∈ around z j ∧ p ∉ around z i := by
  have r : Walk {a | a+z ∈ W} (x-z) (y-z) :=
    h.map (· - z) (fun a b h => by
      simp only [span,Prod.fst_sub,Prod.snd_sub] at h ⊢;omega) (fun a _ => by simp_all)
  obtain ⟨q,⟨⟨w,k⟩,t⟩,o⟩ := Rim.blocks m e f r
  exact ⟨q+z,w,o,by simpa [around],by simpa [around]⟩

theorem lane_moved (h : x ∈ lane n j (shifted z b)) :
    x-originAt n z ∈ lane n j b := by
  rcases b with ⟨_|_,l,o⟩ <;>
    simp [lane,shifted,originAt,transverse,add_mul] at h ⊢ <;> omega

theorem transport (h : Fits point (footprint n j (Z.map (shifted z))) v) :
    Fits point (footprint n j Z) (v.map (· - originAt n z)) := by
  have t {b : Bar} {v : List Site} (w : Sits point (lane n j (shifted z b)) v) :
      Sits point (lane n j b) (v.map (· - originAt n z)) := by
    intro x hx
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hx
    exact Set.singleton_subset_iff.mpr (lane_moved (w _ m (Set.mem_singleton _)))
  induction Z generalizing v with
  | nil => trivial
  | cons b Z ih =>
    cases Z with
    | nil => exact t h
    | cons a Z =>
      obtain ⟨p,x,q,rfl,g,u⟩ := (show ∃ p x q, v = p++x::q ∧
        Fits point (footprint n j ((a::Z).map (shifted z))) (p++[x]) ∧
        Sits point (lane n j (shifted z b)) (x::q) from h)
      simp only [footprint,List.map_cons] at *
      rw [Fits]
      exact ⟨p.map (· - originAt n z),_,q.map (· - originAt n z),
        List.map_append,by simpa using ih g,t u⟩

theorem shifted_loop (h : Contiguous v) (l : j ≤ 64)
    (e : Fits point (footprint n j ((loop 200 500).map (shifted z))) v) :
    surrounds (originAt n z) {x | x ∈ v} (64*n) (400*n) := by
  let f := fun x => x - originAt n z
  have a : Contiguous (v.map f) := List.isChain_map_of_isChain f (by intro x y t;simp only [span,f,Prod.fst_sub,Prod.snd_sub] at t ⊢;omega) h
  refine surround (d := 200) (t := 500) ⟨_,a,transport e,?_⟩ l
    (by decide) (by decide) (by decide)
  intro x hx
  obtain ⟨x,p,rfl⟩ := List.mem_map.mp hx
  simpa [f]

def away (z : Site) (R : ℕ) (b : Bar) :=
  b.place+65+(R:ℤ) ≤ transverse b z ∨ transverse b z + R ≤ b.place-65

theorem outside (k : j ≤ 64) (h : away z R b) (t : x ∈ lane n j b) :
    x ∉ around (originAt n z) (R*n) := by
  intro e
  rw [around,mem_ofPred_eq,square_iff] at e
  have v := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ 64 by omega) (Int.natCast_nonneg n)
  obtain ⟨u,w⟩ := t
  rcases h with h|h <;>
    have q := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg n) <;>
    rcases b with ⟨_|_,d,k⟩ <;>
    simp only [originAt,Prod.fst_sub,Prod.snd_sub,Nat.cast_mul,transverse,ite_true,
      Bool.false_eq_true,ite_false,add_mul,sub_mul] at u w q e <;> omega

theorem clear (k : j ≤ 64) (h : ∀ b ∈ a::Z, away z R b)
    (t : Fits point (footprint n j (a::Z)) v) :
    ∀ x ∈ v, x ∉ around (originAt n z) (R*n) := by
  intro x m
  obtain ⟨u,b,e⟩ := Fits.has (U := lane n j a) t m
  obtain ⟨r,i,rfl⟩ := List.mem_map.mp (show u ∈ (a::Z).map (lane n j) from b)
  exact outside k (h r i) (e (Set.mem_singleton _))

end Post
end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
