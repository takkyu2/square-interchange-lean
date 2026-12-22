module

public import Toth.BarCross

/-! Induction on any fixed ordered family of strips. The loss allowance for a new turn is chosen only after obtaining the preceding lower bounds. -/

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

def Good (a : Bar) : List Bar → Prop
  | [] => False
  | [b] => a = b ∧ Small b
  | r::b::Z => Good a (b::Z) ∧ Small r ∧ Spaced a r ∧
      b.column ≠ r.column ∧ Order a b r Z

theorem good_ends (t : Good a (b::Z)) :
    Small a ∧ Small b ∧ (a = b ∨ Spaced a b) := by
  induction Z generalizing b with
  | nil =>
    rw [Good] at t
    obtain ⟨rfl,y⟩ := t
    exact ⟨y,y,.inl rfl⟩
  | cons r Z ih =>
    rw [Good] at t
    exact ⟨(ih t.1).1,t.2.1,.inr t.2.2.1⟩

def Priced (s : ℝ) (a : Bar) : List Bar → Prop
  | [] => False
  | [_] => True
  | r::b::Z => Priced s a (b::Z) ∧ ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i : ℕ in atTop,
      let n := 2^i
      let j := Z.length
      Costs s (arena n) (input n a) (output n b) (input n r) (output n r)
        (lane n j b) (lane n 0 r) (lane n (j+1) b) (lane n (j+1) r)
        (footprint n j Z) (footprint n (j+1) Z) K δ

def traffic (s : ℝ) (n : ℕ) (a b : Bar) (Z : List Bar) :=
  yieldMean s (arena n) (input n a) (output n b) (footprint n Z.length (b::Z))

def ManyBars (s : ℝ) (u v : ℕ) (a b : Bar) (Z : List Bar) :=
  ∃ α : ℝ, 0 < α ∧ ∀ᶠ i : ℕ in atTop, good s u v i → α * scale s i ≤ traffic s (2^i) a b Z

theorem first_bar (h : Fan.Long s u₀ v₀ extent) (e : Small a) : ManyBars s u₀ v₀ a a [] := by
  obtain ⟨v,k,t⟩ := h
  refine ⟨v,k,?_⟩
  filter_upwards [t] with i j
  exact fun f => (j f).trans (vertical s (by positivity) e)

theorem accumulate (g : Growing s) (t : Fan.Long s u₀ v₀ extent)
    (h : Good a (b::Z)) (w : Priced s a (b::Z)) (k : Z.length ≤ 64) :
    ManyBars s u₀ v₀ a b Z := by
  induction Z generalizing b with
  | nil =>
    rw [Good] at h
    rw [h.1]
    exact first_bar t h.2
  | cons p Z ih =>
    rw [Good] at h
    rw [Priced] at w
    obtain ⟨e,hb,r,u,j⟩ := h
    obtain ⟨ha,hp,l⟩ := good_ends e
    obtain ⟨x,x₀,f⟩ := ih e w.1 (by simp at k;omega)
    obtain ⟨y,y₀,m⟩ := first_bar t hb
    let α := min x y
    have q : 0 < α := lt_min x₀ y₀
    let d := Grid.factor 16384
    have d₀ : 0 ≤ d := by unfold d Grid.factor;positivity
    obtain ⟨K,l₀,z⟩ := w.2 (leak d α) (leak_pos d₀ q)
    refine ⟨Fan.gain K d α,Fan.gain_pos l₀ d₀ q,?_⟩
    filter_upwards [f,m,z,Fan.ready g l₀ d₀ q] with i f₁ m₁ z₁ e₁
    intro o
    have c := (g.scale_pos i).le
    have hn : 0 < (2:ℕ)^i := by positivity
    have first : Apart (2^i) (input (2^i) a) (output (2^i) p) := by
      rcases l with rfl|l
      · exact wide_enough _ hn
      exact apart hn ha hp l _ _
    exact Course.turn (disjoint hn ha hb r) (required hn k hp hb u j) z₁ e₁
      ((mul_le_mul_of_nonneg_right (min_le_left ..) c).trans (f₁ o))
      ((mul_le_mul_of_nonneg_right (min_le_right ..) c).trans (m₁ o))
      (upper s (area_bound _) hn first)
      (upper s (area_bound _) hn (wide_enough b hn))
      (upper s (area_bound _) hn (apart hn hb hp (.inl u.symm) _ _))

end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
