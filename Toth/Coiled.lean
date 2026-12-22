module

public import Toth.Pattern

/-! An explicit 36-leg returning path, with all directions and angular separations checked by integer arithmetic. -/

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

def entryLoop := loop 2000 6000
def centerLoop := loop 300 9000
def exitLoop := loop 3200 12000

def sketch := exitLoop ++ centerLoop ++ entryLoop
def beginBar := rail 7400 false
def endBar := rod 12000 true

theorem layout : sketch = endBar::sketch.tail := rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem checked : Good beginBar sketch := by
  simp only [sketch,entryLoop,centerLoop,exitLoop,loop,beginBar,List.cons_append,
    List.nil_append,Good,Order,Small,Spaced,rail,rod]
  norm_num

theorem avoids_inner : Clear 64 sketch := by
  have x : Clear 64 exitLoop := loop_clear (by decide) (by decide)
  have y : Clear 64 centerLoop := loop_clear (by decide) (by decide)
  have z : Clear 64 entryLoop := loop_clear (by decide) (by decide)
  intro b h
  rcases List.mem_append.mp h with l|l
  · rcases List.mem_append.mp l with i|i
    · exact x _ i
    exact y _ i
  exact z _ l

theorem parts (l : P₀ ≠ []) (m : Q₀ ≠ []) (f : Fits point (footprint n j (P₀++Q₀)) v) :
    ∃ a x b, v = a++x::b ∧ Fits point (footprint n j Q₀) (a++[x]) ∧
      Fits point (footprint n j P₀) (x::b) := by
  unfold footprint at *
  rw [List.map_append] at f
  exact split_course (by simpa using m) (by simpa using l) f

theorem windows (h : Contiguous v) (f : Fits point (footprint n j sketch) v) (t : j ≤ 64) :
    Coil (64*n) (600*n) (4096*n) (700*n) v := by
  have x : exitLoop ≠ [] := by decide
  have y : centerLoop ≠ [] := by decide
  have z : entryLoop ≠ [] := by decide
  obtain ⟨p,i,q,k,a,b⟩ := parts (P₀ := exitLoop++centerLoop) (Q₀ := entryLoop) (by simp [x]) z f
  have f' := f
  rw [sketch,List.append_assoc] at f'
  obtain ⟨r,u,w,l,c,d⟩ := parts x (by simp [y]) f'
  refine ⟨?_,?_,?_⟩
  · have v₀ : Contiguous (r++[u]) := Contiguous.part (w := w) (by rwa [← l])
    obtain ⟨a,o,b,m,_,k⟩ := parts y z c
    have v₁ := (show Contiguous (a++o::b) from m ▸ v₀).tail
    apply surround (d := 300) (t := 9000) (j := j) _ t (by decide) (by decide) (by decide)
    refine ⟨_,v₁,k,fun z t => ?_⟩
    change z ∈ v
    have q' : z ∈ r++[u] := by rw [m];simp [t]
    rw [l];simp at q' ⊢;tauto
  · refine ⟨p++[i],q,by simp [k],?_,?_⟩
    · exact clear_lane t (show Clear 700 entryLoop from loop_clear (by decide) (by decide)) a
    exact surround (d := 2000) (t := 6000) ⟨_,Contiguous.part (w := q) (by rwa [← k]),a,
      fun _ l => l⟩ t (by decide) (by decide) (by decide)
  refine ⟨r,u::w,l,?_,?_⟩
  · exact clear_lane t (show Clear 700 exitLoop from loop_clear (by decide) (by decide)) d
  exact surround (d := 3200) (t := 12000) ⟨_,Contiguous.tail (v := r) (by rwa [← l]),d,
    fun _ m => m⟩ t (by decide) (by decide) (by decide)

end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
