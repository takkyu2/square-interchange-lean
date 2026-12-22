module

public import Toth.BoundarySteps

/-! Reserve one more channel for the third port and enforce the remaining steps. -/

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

namespace Passage

open Ear Pace Renewal Renewal.Layout Renewal.KeyEdit Real Filter Course.Bars
variable {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {C A W : Set Site}
  {lab : Site → Site} {p q z : Point} {x y w : Site} {l m n j k i r h d a N M : ℕ}
  {P Q F G R : Route} {H U V : Finset Site} {u t b e : List Point}
  {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {z₀ : Point × Point} {R₀ R₁ : Event} {τ : Survey L}
  {E Y S : Set Sample} {ρ : Measure Sample}

variable {F₀ : Finset (Point × Point)} {η : Sample} {α : Type} [Fintype α]
  {x₀ y₀ : α → Point} {via : α → Site}

variable {j₀ : Phase} {F₁ : Finset (Point × Point)} {B : Finset Point}

variable {Z Z' : Finset Point} {φ φ' : Point → Point} {T : Set Point} {B₀ : Set Point}
  {I : Type} [Fintype I] {R₀' : I → List Point} {W₀ : Point → Prop}

def adjustable (L : Lattice k D) (σ : Site → Fin (k+1)) (U : Finset Site)
    (s : ℝ) (x y : Site) (p : Point) (ω : Sample) (z : Point) :=
  touch L σ U s {x,y} ω z ∧ z ∉ trio x y p

theorem add_diagonal {H₀ : Point → Prop} (f : Corridor.Partial H₀ F₀) (v : H₀ p)
    (u : ∀ z ∈ F₀, z.1 ≠ p ∧ z.2 ≠ p) :
    Corridor.Partial H₀ (insert (p,p) F₀) := by
  refine ⟨?_,?_,?_⟩
  · intro z m
    rcases Finset.mem_insert.mp m with rfl|i
    · exact ⟨v,v⟩
    exact f.1 _ i
  · intro a i b j e
    rcases Finset.mem_insert.mp i with rfl|i <;> rcases Finset.mem_insert.mp j with rfl|j
    · rfl
    · exact ((u _ j).1 e.symm).elim
    · exact ((u _ i).1 e).elim
    exact f.2.1 i j e
  intro a i b j e
  rcases Finset.mem_insert.mp i with rfl|i <;> rcases Finset.mem_insert.mp j with rfl|j
  · rfl
  · exact ((u _ j).2 e.symm).elim
  · exact ((u _ i).2 e).elim
  exact f.2.2 i j e

theorem adjustable.other (h : adjustable L σ U s x y p ω z) (j₀ : Phase) :
    extra L σ U s {x,y} ω (j₀.src x y) (j₀.dst x p) z :=
  ⟨h.1,by rintro rfl;exact h.2 (j₀.membership ..).1,
    by rintro rfl;exact h.2 (j₀.membership ..).2.1⟩

theorem supplement (c : Central D n x y) (v : ThreeOut s ω D x y p)
    (f : Corridor.Partial (adjustable L σ U s x y p ω) F₀) (j₀ : Phase) :
    ∃ F₁, F₀ ⊆ F₁ ∧ F₁.card ≤ F₀.card + 1 ∧
      Corridor.Partial (extra L σ U s {x,y} ω (j₀.src x y) (j₀.dst x p)) F₁ ∧
      (touch L σ U s {x,y} ω (j₀.spare y p x) →
        (j₀.spare y p x,j₀.spare y p x) ∈ F₁) := by
  have w : Corridor.Partial (extra L σ U s {x,y} ω (j₀.src x y) (j₀.dst x p)) F₀ :=
    ⟨fun _ m => ⟨(f.1 _ m).1.other j₀,(f.1 _ m).2.other j₀⟩,f.2⟩
  by_cases b : touch L σ U s {x,y} ω (j₀.spare y p x)
  · refine ⟨_,Finset.subset_insert _ _,Finset.card_insert_le ..,
      add_diagonal w ⟨b,j₀.spare_ne c v⟩ ?_,fun _ => Finset.mem_insert_self ..⟩
    intro z i
    have a := (j₀.membership x y p).2.2
    exact ⟨fun e => (f.1 _ i).1.2 (e.symm ▸ a),fun e => (f.1 _ i).2.2 (e.symm ▸ a)⟩
  exact ⟨F₀,Finset.Subset.refl _,Nat.le_succ _,w,fun k => (b k).elim⟩

theorem step_other (h : Stable x y p φ)
    (v : Rebuilt L σ U s {x,y} P Q ω ξ F₁)
    (i : Starts s ω D {x,y} (owner L σ) (j₀.src x y) P)
    (f : Corridor.Partial (adjustable L σ U s x y p ω) F₀)
    (l : F₀ ⊆ F₁) (j : z₀ ∈ F₀)
    (r : journey s D {x,y} Z φ ω z₀.2 q) :
    journey s D {x,y} Z (advanceBy j₀ x y p φ) ξ z₀.1 q := by
  obtain ⟨a,b⟩ := f.1 _ j
  obtain ⟨d,w⟩ := v.connects i (l j) (a.other j₀) (b.other j₀)
  rw [journey,ite_eq_left (show z₀.2.1 ∈ D from b.1.1.inside),h.2 _ b.2] at r
  rw [journey,ite_eq_left (show z₀.1.1 ∈ D from a.1.1.inside),advanceBy,comp_apply,h.2 _ a.2,j₀.outside a.2,w]
  exact ⟨d,r.2⟩

theorem step_fixed (h : Stable x y p φ)
    (v : Rebuilt L σ U s {x,y} P Q ω ξ F₁)
    (i : Starts s ω D {x,y} (owner L σ) (j₀.src x y) P)
    (a : ThreeOut s ω D x y p) (d : j₀.Aligned s D x y p ω ξ)
    (e : reportsAt s D Z ξ = reportsAt s D Z ω)
    (b : ¬adjustable L σ U s x y p ω z) (r : journey s D {x,y} Z φ ω z q) :
    journey s D {x,y} Z (advanceBy j₀ x y p φ) ξ z q := by
  by_cases l : z.1 ∈ D
  · by_cases t : z ∈ trio x y p
    · exact step_aligned h a d t l r
    rw [journey,ite_eq_left l,h.2 _ t] at r
    obtain ⟨R,u⟩ := r.1.start (owner L σ)
    have m := v.fixed i u (by rintro rfl;exact t (j₀.membership ..).1) (fun a => b ⟨a,t⟩)
    rw [journey,ite_eq_left l,advanceBy,comp_apply,h.2 _ t,j₀.outside t,← m.end_eq,u.end_eq]
    exact ⟨m.1,r.2⟩
  exact step_outer e l r

end Passage
end Tube
end Account
end Room
end Trace
end Toth
