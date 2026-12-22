module

public import Toth.Supplements

/-! A finite family of first-arrival paths with a uniform output guarantee. -/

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

variable {Y₀ : ℕ → Set Sample} {Y₁ : ℕ → Point → Set Sample}

structure Itineraries where
  ι : Type
  finite : Fintype ι
  limit : @Fintype.card ι finite ≤ 64
  stop : ι → Set Point
  left : ι → Point
  right : ι → Point
  weight : Point → Prop

attribute [instance] Itineraries.finite

variable {J : Itineraries} {A₀ A₁ : J.ι → List Point}

def Itineraries.follows (J : Itineraries) (s : ℝ) (D : Finset Site) (x y : Site)
    (B : Set Point) (φ : Point → Point) (ω : Sample) (L : J.ι → List Point) :=
  ∀ i, Corridor.Trip (journey s D {x,y} B φ ω) (J.stop i) (J.left i) (J.right i) (L i)

def Itineraries.refines (J : Itineraries) (x y : Site) (d : ℕ) (L M : J.ι → List Point) :=
  ∀ i, Corridor.Shorter (fun z => z = base x ∨ z = base y) J.weight d (L i) (M i)

def Itineraries.accepts (J : Itineraries) (s : ℝ) (D : Finset Site) (x y : Site)
    (Y : ℕ → Set Sample) (d : ℕ) (L : J.ι → List Point) :=
  ∀ ξ b M, J.refines x y b L M → J.follows s D x y univ id ξ M → ξ ∈ Y (d*b)

def Guided (s : ℝ) (D : Finset Site) (x y : Site) (B : Set Point) (φ : Point → Point)
    (Y : ℕ → Set Sample) (d : ℕ) (ω : Sample) :=
  ∃ (J : Itineraries) (L : J.ι → List Point), (∀ z, J.weight z → z.1 ∉ D) ∧
    Corridor.Separate L ∧ J.follows s D x y B φ ω L ∧ J.accepts s D x y Y d L

theorem Itineraries.follows.change (t : J.follows s D x y B₀ φ ω A₀)
    (e : ∀ p q, journey s D {x,y} B₀ φ ω p q → journey s D {x,y} T φ' ξ p q) :
    J.follows s D x y T φ' ξ A₀ :=
  fun i => { t i with route := (t i).route.change (fun z _ => e z) }

theorem Itineraries.accepts.reduce (h : J.accepts s D x y Y₀ d A₀)
    (a : J.refines x y r A₀ A₁) : J.accepts s D x y Y₀ (d*r) A₁ := by
  intro ξ b M c v
  rw [Nat.mul_assoc]
  exact h ξ _ M (fun i => (a i).trans (c i)) v

theorem Guided.mono (h : Guided s D x y B₀ φ Y₀ d ω) (e : B₀ ⊆ T) :
    Guided s D x y T φ Y₀ d ω := by
  obtain ⟨J,L,a,b,c,u⟩ := h
  exact ⟨J,L,a,b,c.change (fun _ _ => step_mono e),u⟩

theorem Guided.finish (h : Guided s D x y B₀ id Y₀ d ω) : ω ∈ Y₀ d := by
  obtain ⟨J,L,_,_,c,u⟩ := h.mono (subset_univ _)
  simpa only [Nat.mul_one] using u ω 1 L (fun _ =>
    ⟨.refl _,fun _ k _ => k,by simp⟩) c

theorem Guided.ordinary (u : Guided s D x y Z φ Y₀ d ω) (h : Stable x y p φ)
    (v : Turn s D {x,y} (j₀.src x y) (j₀.dst x p) ω ξ)
    (a : ThreeOut s ω D x y p) (e : reportsAt s D Z ξ = reportsAt s D Z ω) :
    Guided s D x y Z (advanceBy j₀ x y p φ) Y₀ d ξ := by
  obtain ⟨J,L,b,k,c,j⟩ := u
  exact ⟨J,L,b,k,c.change (fun _ _ => step_plain h v a e),j⟩

theorem follows_bound
    (c : J.follows s D x y univ φ ω A₀) :
    ∃ Z : Finset Point, J.follows s D x y Z φ ω A₀ := by
  let Z := Finset.univ.biUnion fun i => insert (J.right i) (A₀ i).toFinset
  refine ⟨Z,fun i => {c i with route := (c i).route.change ?_}⟩
  intro a ha b u
  obtain ⟨l,t,k⟩ := List.append_of_mem ha
  have z := (c i).route
  rw [k] at z
  have w : b = Corridor.start t (J.right i) := step_unique _ _ _ _ _ _ _ _ _ u z.tail.1
  rw [journey] at u ⊢
  split_ifs at * with v
  · exact u
  have f (p) (m : p = J.right i ∨ p ∈ A₀ i) : p ∈ Z :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simpa using m⟩
  refine ⟨f _ (.inr ha),f _ ?_,u.2.2⟩
  rw [w]
  by_cases r : t = []
  · exact .inl (by rw [r];rfl)
  exact .inr (by rw [k];exact List.mem_append_right _ (.tail _ (Corridor.start_mem r _)))

theorem Guided.finite (u : Guided s D x y univ φ Y₀ d ω) :
    ∃ Z : Finset Point, Guided s D x y Z φ Y₀ d ω := by
  obtain ⟨J,L,b,k,c,j⟩ := u
  obtain ⟨Z,r⟩ := follows_bound c
  exact ⟨Z,J,L,b,k,r,j⟩

end Passage
end Tube
end Account
end Room
end Trace
end Toth
