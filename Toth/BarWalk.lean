module

public import Toth.Slices

/-! Clip between opposite levels, then cross four clipped traversals. Excursions beyond the square do not have to remain inside the rim. -/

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
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}

variable {v w t : List Site} {R : ℕ} {B₀ : Bar} {P₀ Q₀ : List Bar}

variable {m : ℕ} {f : Site → ℤ} {g : ℤ}

theorem last_level (h : Walk U x y) (k : ∀ x y, span x y ≤ 1 → f y ≤ f x + 1)
    (a : f x ≤ g) (b : g ≤ f y) :
    ∃ z, f z = g ∧ Walk (U ∩ {v | g ≤ f v}) z y := by
  induction h with
  | stay v => exact ⟨_,le_antisymm a b,.stay ⟨v,b⟩⟩
  | @more u v h l t ih =>
    by_cases w : g ≤ f u
    · obtain ⟨z,e,r⟩ := ih w
      exact ⟨_,e,.more r l ⟨t,b⟩⟩
    exact ⟨_,by have := k _ _ l;omega,.stay ⟨t,b⟩⟩

theorem clip (h : Walk U x y) (k : ∀ x y, span x y ≤ 1 → f y ≤ f x + 1)
    (a : f x ≤ -(m:ℤ)) (b : (m:ℤ) ≤ f y) :
    ∃ u v, f u = -(m:ℤ) ∧ f v = m ∧
      Walk (U ∩ {z | -(m:ℤ) ≤ f z ∧ f z ≤ m}) u v := by
  obtain ⟨u,e,t⟩ := last_level h k a (by omega)
  have s (x y : Site) (w : span x y ≤ 1) : -f y ≤ -f x+1 := by
    have := k y x (by unfold span at *;omega)
    omega
  obtain ⟨v,g,l⟩ := last_level t.flip (f := fun x => -f x) s (g := -(m:ℤ))
    (by omega) (by omega)
  refine ⟨u,v,e,by omega,l.flip.mono ?_⟩
  rintro x ⟨⟨w,t⟩,a⟩
  exact ⟨w,t,neg_le_neg_iff.mp a⟩

def VCross (U : Set Site) (m : ℕ) :=
  ∃ a b, a.2 = -(m:ℤ) ∧ b.2 = (m:ℤ) ∧ Walk U a b ∧
    ∀ z ∈ U, -(m:ℤ) < z.1 ∧ z.1 < m

def HCross (U : Set Site) (m : ℕ) :=
  ∃ a b, a.1 = -(m:ℤ) ∧ b.1 = (m:ℤ) ∧ Walk U a b ∧
    ∀ z ∈ U, -(m:ℤ) < z.2 ∧ z.2 < m

theorem four {L E H W : Set Site}
    (l : HCross L m) (e : VCross E m) (h : HCross H m) (w : VCross W m)
    (s : L ⊆ U ∩ square m ∩ low R) (t : E ⊆ U ∩ square m ∩ east R)
    (p : H ⊆ U ∩ square m ∩ high R) (q : W ⊆ U ∩ square m ∩ west R) :
    Rim U R m := by
  obtain ⟨a,b,a₁,b₁,l,k⟩ := l
  obtain ⟨c,d,c₁,d₁,e,f⟩ := e
  obtain ⟨i,j,i₁,j₁,h,g⟩ := h
  obtain ⟨x,y,x₁,y₁,w,u⟩ := w
  obtain ⟨α,rα,vα⟩ := w.meet l (fun _ z => by have := u _ z;omega)
    (fun _ z => by have := k _ z;omega)
  obtain ⟨β,rβ,vβ⟩ := e.meet l (fun _ z => by have := f _ z;omega)
    (fun _ z => by have := k _ z;omega)
  obtain ⟨γ,rγ,vγ⟩ := e.meet h (fun _ z => by have := f _ z;omega)
    (fun _ z => by have := g _ z;omega)
  obtain ⟨δ,rδ,vδ⟩ := w.meet h (fun _ z => by have := u _ z;omega)
    (fun _ z => by have := g _ z;omega)
  exact ⟨α,β,γ,δ,(vα.flip.join vβ).mono s,(rβ.flip.join rγ).mono t,
    (vγ.flip.join vδ).mono p,(rδ.flip.join rα).mono q⟩

end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
