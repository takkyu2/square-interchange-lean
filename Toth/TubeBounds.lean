module

public import Toth.Covariance
public import Toth.Aperture

/-! Uniform upper bounds for any pair of separated external windows. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {U : Set Site} {r h : ℕ}

theorem inward (e : Room.port s ω D ∅ p) : Inlet s ω D p :=
  ⟨(valid_port e).1,e.inside,fun _ w => (Reverse.pair w).1 ▸ mirror_out e⟩

theorem final_track (e : Trip s ω U ∅ p q) : ∃ z m, Track s ω U p z m ∧ Hop s ω z q := by
  induction e with
  | last w => exact ⟨_,_,.nil,w⟩
  | head w t _ ih =>
    obtain ⟨z,m,j,v⟩ := ih
    exact ⟨_,_,(Track.snoc .nil w t.1).concat j,v⟩

def Apart (n : ℕ) (A B : Set Site) :=
  ∀ a ∈ A, ∀ b ∈ B, ∃ d : Dir, coord d a + 2*(n:ℤ)+2 ≤ coord d b

theorem far (e : Channel s D A B ω p) (a : Apart n A B) : Far s ω D univ n p := by
  obtain ⟨z,m,t,w⟩ := final_track e.1.destination.2
  obtain ⟨d,h⟩ := a _ e.2.1 _ e.2.2
  refine ⟨z,m,mem_univ _,t,d,?_⟩
  have j := edge_in e.1
  have v := step_proj w d
  unfold span at j
  rcases d with ⟨_|_,_|_⟩ <;> simp [coord,axis] at h v ⊢ <;> omega

theorem upper (s : ℝ) (l : D ⊆ square (h*n)) (m : 0 < n) (a : Apart n A B) :
    mean s D A B ≤ Grid.factor h * conductance s n := by
  refine le_trans (integral_mono (focus s D A B).finite (volume_int s h m univ) ?_)
    (Grid.mean s h m)
  exact fun _ => domination (U := D) l m (fun _ _ _ _ => mem_univ _)
    (fun _ i => inward (member.mp i).1) (fun _ i => far (member.mp i) a)

theorem mono (a : A ⊆ C) (b : B ⊆ E) (s : ℝ) (D : Finset Site) :
    mean s D A B ≤ mean s D C E := by
  apply integral_mono (focus ..).finite (focus ..).finite
  intro ω
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p t
  obtain ⟨h,u,v⟩ := member.mp t
  exact member.mpr ⟨h,a u,b v⟩

theorem plus (s : ℝ) (D : Finset Site) (A B E : Set Site) :
    mean s D A (B ∪ E) ≤ mean s D A B + mean s D A E := by
  rw [mean,mean,mean,← integral_add (focus ..).finite (focus ..).finite]
  apply integral_mono (focus ..).finite ((focus ..).finite.add (focus ..).finite)
  intro ω
  have l : stream s D A (B ∪ E) ω ⊆ stream s D A B ω ∪ stream s D A E ω := by
    intro p i
    obtain ⟨w,y,z|z⟩ := member.mp i
    · exact Finset.mem_union_left _ (member.mpr ⟨w,y,z⟩)
    exact Finset.mem_union_right _ (member.mpr ⟨w,y,z⟩)
  simp only [Pi.add_apply,count]
  exact_mod_cast (Finset.card_le_card l).trans (Finset.card_union_le ..)

end Tube
end Account
end Room
end Trace
end Toth
