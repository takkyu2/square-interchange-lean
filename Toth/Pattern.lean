module

public import Toth.Strokes

/-! A twelve-leg pattern containing four actual crossings of one square. The scale and offsets are integers. -/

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

def rod (x : ℤ) (v : Bool) : Bar := ⟨true,x,v⟩
def rail (x : ℤ) (v : Bool) : Bar := ⟨false,x,v⟩

def loop (d t : ℤ) : List Bar :=
  [rod t true,rail (-d) true,rod (-t-200) true,
   rail (-t-400) false,rod d false,rail (t+600) false,
   rod (t+800) true,rail d true,rod (-t-1000) true,
   rail (-t-1200) false,rod (-d) false,rail (t+1400) false]

set_option maxHeartbeats 800000 in
theorem surround {d t : ℤ} {m : ℕ} (c : Slice n j U (loop d t)) (l : j ≤ 64)
    (a : (R:ℤ)+65 ≤ d) (b : d+65 ≤ m) (e : (m:ℤ)+65 ≤ t) :
    Rim U (R*n) (m*n) := by
  rw [loop] at c
  have x₁ := c.skip.skip.skip
  have x₂ := x₁.skip.skip.skip
  have x₃ := x₂.skip.skip.skip
  have h₁ := rowStroke (m := m) c l rfl rfl rfl (.inr ⟨by simp [rod];omega,by simp [rod];omega⟩)
    (by simp [rail];omega) (by simp [rail];omega)
  have h₂ := column (m := m) x₁ l rfl rfl rfl (.inl ⟨by simp [rail];omega,by simp [rail];omega⟩)
    (by simp [rod];omega) (by simp [rod];omega)
  have h₃ := rowStroke (m := m) x₂ l rfl rfl rfl (.inr ⟨by simp [rod];omega,by simp [rod];omega⟩)
    (by simp [rail];omega) (by simp [rail];omega)
  have h₄ := column (m := m) x₃ l rfl rfl rfl (.inl ⟨by simp [rail];omega,by simp [rail];omega⟩)
    (by simp [rod];omega) (by simp [rod];omega)
  refine four h₁ h₂ h₃ h₄ ?_ ?_ ?_ ?_
  · intro x h
    exact ⟨confined l (b := rail (-d) true) (by simp [rail];omega) (by simp [rail];omega) h,
      outside_lo (m := R) l h.1.2 (by simp [rail];omega)⟩
  · intro x h
    exact ⟨confined l (b := rod d false) (by simp [rod];omega) (by simp [rod];omega) h,
      outside_hi (m := R) l h.1.2 (by simp [rod];omega)⟩
  · intro x h
    exact ⟨confined l (b := rail d true) (by simp [rail];omega) (by simp [rail];omega) h,
      outside_hi (m := R) l h.1.2 (by simp [rail];omega)⟩
  intro x h
  exact ⟨confined l (b := rod (-d) false) (by simp [rod];omega) (by simp [rod];omega) h,
    outside_lo (m := R) l h.1.2 (by simp [rod];omega)⟩

def Clear (R : ℕ) (Z : List Bar) := ∀ b ∈ Z, b.place+65 ≤ -(R:ℤ) ∨ R ≤ b.place-65

theorem clear_lane (l : j ≤ 64) (c : Clear R (b::Z))
    (f : Fits point (footprint n j (b::Z)) v) (x : Site) (t : x ∈ v) : x ∉ square (R*n) := by
  obtain ⟨u,m,h⟩ := Fits.has (U := lane n j b) f t
  have m' : u ∈ (b::Z).map (lane n j) := m
  obtain ⟨a,i,rfl⟩ := List.mem_map.mp m'
  have q := h (Set.mem_singleton _)
  intro e
  rw [square_iff] at e
  rcases c _ i with k|k
  · have w := outside_lo l q k
    unfold transverse at w;split at w <;> omega
  have w := outside_hi l q k
  unfold transverse at w;split at w <;> omega

theorem loop_clear {d t : ℤ} (a : (R:ℤ)+65 ≤ d) (b : d ≤ t) : Clear R (loop d t) := by
  intro y w
  simp only [loop,List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rod,rail] <;> omega

end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
