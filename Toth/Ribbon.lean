module

public import Toth.Along
public import Toth.Lanes
import Mathlib.Tactic.Choose

/-! Extract a genuine straight crossing of any prescribed length from a long same-wall return. -/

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

namespace Fan

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {n : ℕ} {P Q : Route}

  {r a b : Point} {U W : Set Site} {V : Point → ℕ → Set Site}
  {i j k l m h : ℕ}

  {y v t : ℤ} {w N : ℕ} {u : Site}

variable {R : ℕ} {K d x z : ℝ}

variable {L : ℕ}

def vertical (s : ℝ) (m R : ℕ) :=
  mean s (hall m R R) (south m R R) (north m R R)

theorem exit_north {m : ℕ} (e : Room.port s ω (hall m R R) ∅ p)
    (t : Segment s ω U p q) (v : ∀ x ∈ U, (0 < x.1 ∧ x.1 < m) ∧ 0 < x.2)
    (l : 2*(R:ℤ) ≤ q.1.2) :
    (dest s ω (hall m R R) ∅ p).1 ∈ north m R R := by
  have a := v _ (t.exit e (by rw [hall_iff];omega)).1
  have b := done e
  obtain ⟨_,_,w,k⟩ := final_track e.destination.2
  have c := hall_iff.mp (w.end_mem e.inside)
  have d := step_proj k (true,true)
  rw [hall_iff] at b
  simp only [coord,axis,ite_true] at d
  exact ⟨a.1.1,a.1.2,by omega⟩

theorem extract (h : Channel s (outerBox n w L) (low w) (upperBand w L) ω p)
    (l : 0 < R) (a : R ≤ w*L) (hw : 0 < w) :
    ∃ q, Channel s (hall (64*n) R R) (south (64*n) R R) (north (64*n) R R) ω q ∧
      ∃ j, Track s ω (outerBox n w L) p q j := by
  let D := outerBox n w L
  let d : Dir := (true,true)
  obtain ⟨u,_,f,k⟩ := final_track h.1.destination.2
  have i := low_iff.mp h.2.1
  have t := edge_in h.1
  have b := h.2.2.2.1
  rw [show 2*w*L = 2*(w*L) by ring] at b
  have j := step_proj k d
  change (dest s ω D ∅ p).1.2 ≤ u.1.2+1 at j
  change ↑(2*(w*L)) + 2*(w:ℤ) < (dest s ω D ∅ p).1.2 at b
  have v : 2*(R:ℤ) ≤ u.1.2 := by omega
  unfold span at t
  have m : coord d p.1 ≤ 0 := by change p.1.2 ≤ 0;omega
  have e : 0 < coord d u.1 := by change 0 < u.1.2;omega
  obtain ⟨y,g,y₀,z,yz,_,_,c,α,_⟩ := depart_bounded f h.1.inside m e
  have r := hall_iff.mp g
  change y.2 = 0 at y₀
  have l' : (mirror (landing y d z)).1 = y := (adj_move y d).2
  have q : Room.port s ω (hall (64*n) R R) ∅ (landing y d z) := by
    refine enter yz.inlet.1 yz.1 ?_ ?_
    · simp [landing,move,step,d];omega
    rw [l',hall_iff];omega
  refine ⟨_,⟨q,?_,exit_north q (segment α ?_) ?_ v⟩,_,c⟩
  · rw [l'];exact ⟨r.1.1,r.1.2,by omega⟩
  · exact ⟨by simp [above,coord,axis,landing,d,move,step,y₀],c.end_mem h.1.inside⟩
  intro x h
  exact ⟨(hall_iff.mp h.2).1,h.1⟩

theorem crossing_le (s : ℝ) (l : 0 < R) (a : R ≤ w*L) (hw : 0 < w) (n : ℕ) :
    extent s n w L L ≤ vertical s (64*n) R := by
  apply integral_mono (focus ..).finite (focus ..).finite
  intro ω
  let X := stream s (outerBox n w L) (low w) (upperBand w L) ω
  let Y := stream s (hall (64*n) R R) (south (64*n) R R) (north (64*n) R R) ω
  have z (p : X) := extract (member.mp p.prop) l a hw
  choose q m j f using z
  let F : X → Y := fun p => ⟨q p,member.mpr (m p)⟩
  have g : Injective F := by
    intro x y e
    have d : q x = q y := congrArg Subtype.val e
    have b := f x
    rw [d] at b
    exact Subtype.ext (b.recover (inward (member.mp x.prop).1)
      (f y) (inward (member.mp y.prop).1)).1
  exact Nat.cast_le.mpr (by simpa using Fintype.card_le_of_injective F g)

end Fan
end Tube
end Account
end Room
end Trace
end Toth
