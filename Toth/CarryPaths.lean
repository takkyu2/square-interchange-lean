module

public import Toth.Itineraries

/-! Fit at most 64 shortened itineraries and the relay into the channel budget. -/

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
  {J : Itineraries} {A₀ A₁ : J.ι → List Point}

def lossFactor : ℕ → ℕ
  | 0 => 1
  | j+1 => 2*j+3

theorem loss_pos (j : ℕ) : 0 < lossFactor j := by cases j <;> simp [lossFactor]

theorem Guided.repair (c : Central D n x y) (v : Layout.Family s g a k N M)
    (w : Venue L σ g s n m)
    (t : j₀.valid s D (owner L σ) n x y p ω)
    (u : Guided s D x y Z φ Y₀ d ω) (h : Stable x y p φ)
    (e : ω ∈ gap L σ g s n m j₀.radius x y (j₀.src x y) (j₀.dst x p))
    (o : ∀ j ξ, j₀.done s D (owner L σ) n x y p ξ →
      Guided s D x y Z (advanceBy j₀ x y p φ) Y₀ (d*lossFactor (j+1)) ξ → ξ ∈ Y₁ j p) :
    ∃ j ≥ g.b, ∃ l ≤ 513, Served (Bool ⊕ Fin l) L σ g s {x,y}
      (band L n j₀.radius) (j₀.src x y) (j₀.dst x p) j
      {ξ | reportsAt s D Z ξ = reportsAt s D Z ω → ξ ∈ Y₁ j p} ω := by
  obtain ⟨h₀,P,Q,i,q,ne,e⟩ := e
  obtain ⟨U,B,j,g₀,_,f,b,V,w₀⟩ := e.actual v h₀
  let R := repairBody L g U B
  obtain ⟨J,A₀,a₀,d₀,h₁,o₀⟩ := u
  let H := adjustable L σ R s x y p ω
  let K := fun z => z ∈ trio x y p
  have u₁ (i) : Corridor.score H (A₀ i) ≤ 2*j+2 :=
    (Corridor.score_weaker (fun _ _ l => (show H _ from l).1)).trans
      ((cost_entries v (w.interior j₀.placed) f b (d₀.1 i) x y).trans
        (Nat.add_le_add_right (v.exit_le j) _))
  have u₂ (i) : Corridor.score K (A₀ i) ≤ 3 :=
    (Corridor.score_bound (d₀.1 i) (trio x y p) (fun _ _ l => l)).trans (three_le ..)
  have e₁ (z) (m : H z) (w : J.weight z) : False := a₀ _ w m.1.1.inside
  obtain ⟨F₀,A₁,r,c₀,u₃⟩ := Corridor.batch d₀ e₁ (fun _ k (h : H _) => h.2 k) u₂ u₁
  obtain ⟨F₁,l,d₁,r₁,s₀⟩ := supplement c t.1 r j₀
  have size : F₁.card ≤ 513 := d₁.trans (Nat.succ_le_succ
    (c₀.trans (Nat.mul_le_mul_right 8 J.limit)))
  have d₂ : J.refines x y (lossFactor (j+1)) A₀ A₁ := by
    intro z
    obtain ⟨v₀,v₁,v₂⟩ := (u₃ z).1
    exact ⟨v₀,fun w i e => v₁ _ i (mem_trio.mpr (e.imp_right Or.inl)),v₂⟩
  refine ⟨j,g₀,_,size,U,B,P,Q,V,true,f,b,i,q,ne,w₀,supply_rebuilt i q ne region_le r₁ ?_⟩
  intro ξ v₀ e₂
  obtain ⟨u₄,u₅⟩ := Phase.repaired v₀ c t i q region_le b s₀
  refine o j ξ u₅ ⟨J,A₁,a₀,d₀.reduce (fun z => (d₂ z).1),?_,o₀.reduce d₂⟩
  intro z
  exact (u₃ z).2 _ _ _ _ _ (h₁ z) (fun _ _ n _ r => step_fixed h v₀ i t.1 u₄ e₂ n r)
    (fun _ e _ z => step_other h v₀ i r l e z)

end Passage
end Tube
end Account
end Room
end Trace
end Toth
