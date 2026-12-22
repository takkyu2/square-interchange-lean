module

public import Toth.PathFees

/-! The three stages carry arbitrary nonmeasurable witnesses and a common final event. -/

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


open Billing
variable {Z : Finset Point} {φ : Point → Point} {j₀ : Phase}
  {E₀ E₁ E₂ : Point → Set Sample} {Y₀ : ℕ → Set Sample} {Y₁ : ℕ → Point → Set Sample}
  {β δ c : ℝ} {r₀ : ℝ≥0∞}
  {f₀ f₁ : ℕ → ℝ≥0∞} {I : Type}

def Eligible (s : ℝ) (D : Finset Site) (x y : Site) (Z : Set Point)
    (E : Set Sample) (Y : ℕ → Set Sample) :=
  ∀ ω ∈ E, Both s ω D x y ∧ Guided s D x y Z (Equiv.swap (base x) (base y)) Y 1 ω

theorem Eligible.chain (c : Central D n x y) (h : Eligible s D x y Z E Y₀) (lab : Site → Site) :
    ∃ F G : ℕ → Point → Set Sample,
      Staged s D lab n x y Z Y₀ 1 .inner (launch s D lab n x y E) F ∧
      (∀ r, Staged s D lab n x y Z Y₀ r .middle (F r) G) ∧
      ∀ r, Staged s D lab n x y Z Y₀ r .outer (G r) (fun i => halt s D lab n x y (Y₀ i)) := by
  let Φ (p : Point) := advanceBy .inner x y p (Equiv.swap (base x) (base y))
  let Ψ (p : Point) := advanceBy .middle x y p (Φ p)
  let F (r : ℕ) (p : Point) := {ξ | Phase.valid s D lab n x y p ξ .middle ∧
    Guided s D x y Z (Φ p) Y₀ r ξ}
  let G (r : ℕ) (p : Point) := {ξ | Phase.valid s D lab n x y p ξ .outer ∧
    Guided s D x y Z (Ψ p) Y₀ r ξ}
  refine ⟨F,G,?_,?_,?_⟩
  · intro p ω v
    obtain ⟨u,t⟩ := h ω v.1
    refine ⟨⟨c.begin u v.2,?_⟩,_,initial_stable _ _ _,t,fun _ _ a b => ⟨a,b⟩⟩
    obtain ⟨_,Q,j,_,w⟩ := v.2
    exact ⟨Q,j,w⟩
  · intro r p ω v
    exact ⟨v.1,Φ p,(initial_stable ..).advance _,v.2,fun _ _ a b => ⟨a,b⟩⟩
  intro r p ω v
  refine ⟨v.1,Ψ p,((initial_stable ..).advance _).advance _,v.2,?_⟩
  intro i ξ w t
  unfold Ψ Φ at t
  rw [relay_id c v.1.1] at t
  exact ⟨w.2,t.finish⟩

theorem step_fee {q b : ℝ≥0∞} (h : b ≤ q + fees a f₀ d)
    (v : ∀ i, f₀ i ≤ iterFee a n (fun j => n*q + f₁ j) i) :
    b ≤ iterFee a (n+1) (fun j => (↑(n+1:ℕ))*q + f₁ j) d := by
  have k : (fun j => (↑(n+1:ℕ))*q + f₁ j) = fun j => q + (n*q + f₁ j) := by
    funext j
    push_cast
    ring
  rw [k,iterFee_add]
  exact h.trans (add_le_add (iterFee_ge a (n+1) (fun _ => q) d) (fees_mono a v d))

theorem Eligible.cost (v : Layout.Family s g a k N M) (l : 1030 ≤ M)
    (w : Venue L σ g s n m) (c : Central D n x y)
    (h : Eligible s D x y Z E Y₀) (β : ℝ) :
    let μ := mass L σ g s
    tally μ (launch s D (owner L σ) n x y E) ≤
      iterFee a 3 (fun j => 3 * cutoff L σ g s n m β +
        (limit β * μ (Y₀ j) + surge μ s D n β)) 1 := by
  intro μ
  obtain ⟨F,G,t,u,e⟩ := h.chain c (owner L σ)
  let b := fun j => limit β * μ (Y₀ j) + surge μ s D n β
  let B := cutoff L σ g s n m β
  have y₀ (r) : tally μ (halt s D (owner L σ) n x y (Y₀ r)) ≤
      iterFee a 0 (fun j => (↑(0:ℕ))*B + b j) r := by
    simpa only [iterFee,Nat.cast_zero,zero_mul,zero_add] using
      (tally_cap (s := s) (C := {x,y}) (S := Y₀ r) w.deep μ β
        (E₀ := halt s D (owner L σ) n x y (Y₀ r)) fun _ => Subset.rfl)
  have g₁ (r) := step_fee (n := 0) (f₁ := b) ((e r).fee v l w c β) y₀
  have f₁ (r) := step_fee (n := 1) (f₁ := b) ((u r).fee v l w c β) g₁
  simpa only [show (2:ℕ)+1 = 3 from rfl,Nat.cast_ofNat,b,μ] using step_fee (n := 2) (f₁ := b) (t.fee v l w c β) f₁

end Passage
end Tube
end Account
end Room
end Trace
end Toth
