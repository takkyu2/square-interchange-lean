module

public import Toth.Lacing
public import Toth.Allocate

/-! Realize a finite program with insertions, even when several instructions use the same anchor. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Cue

open Slots Slots.Cuts

variable {s : ℝ} {ω ξ : Sample} {A : Finset Site} {C : Set Site}
  {i n : ℕ} {p q : Point} {g : Pin} {t : Tick} {j : Option Pin}

open Named

def limitTo (L : Finset (Option Pin)) (w : Code A) : Code A :=
  fun i => if i ∈ L then w i else []

theorem Build.extend {w : Code A} (h : Build w n) (j : Option Pin) (v : List (core A)) :
    Build (Function.update w j (w j ++ v)) (n+v.length) := by
  induction v using List.reverseRecOn with
  | nil => simpa
  | append_singleton v a ih =>
    rw [List.length_append,List.length_singleton,← Nat.add_assoc]
    exact ih.grow (j := j) (d := a) ⟨by simp,fun i e => by simp [e]⟩

theorem limit_build (L : Finset (Option Pin)) (w : Code A) :
    Build (limitTo L w) (∑ i ∈ L, (w i).length) := by
  induction L using Finset.induction with
  | empty =>
    rw [show limitTo ∅ w = blank _ _ from by funext i; simp [limitTo,blank],Finset.sum_empty]
    exact @begin_build A
  | @insert i L h ih =>
    rw [Finset.sum_insert h,Nat.add_comm]
    have e : limitTo (insert i L) w =
        Function.update (limitTo L w) i (limitTo L w i ++ w i) := by
      funext j
      by_cases a : j = i
      · simp [limitTo,a,h]
      simp [limitTo,a]
    rw [e]
    exact @Build.extend A _ _ ih i (w i)

theorem notes_limit (l : List Pin) (w : Code A) :
    notes (limitTo (none :: l.map some).toFinset w) l = notes w l := by
  unfold notes
  rw [show limitTo (none :: l.map some).toFinset w none = w none by simp [limitTo]]
  congr 1
  apply List.flatMap_congr
  intro g m
  simp [after,limitTo,m]

end Cue
end Room
end Trace
end Toth
