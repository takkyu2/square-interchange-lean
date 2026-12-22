module

public import Toth.MeshPlane

/-! Use the same routed mesh with the periodic endpoint at an arbitrary integer side length. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots

open Readers Function

variable {s : ℝ} {L n : ℕ}

def emptySample : Sample := fun _ _ => (0,fun _ => 0)

def boxed (L : ℕ) (is : List (Part s)) (b : Assign s (bonds L) n) (x : Site) :=
  is.foldl (fun a i => switches (endpoint L) emptySample i (bonds L) b a) x

theorem boxed_routing (L : ℕ) (is : List (Part s)) (hn : is.Nodup) (n : ℕ) :
    ∃ F : Finset (Variable s (bonds L) n),
      (∀ g ∈ F, g.1 ∈ is) ∧ Nonempty (Routing F (boxed L is)) := by
  induction is with
  | nil => exact ⟨∅,by simp,⟨Routing.const (π := id) bijective_id⟩⟩
  | cons i is ih =>
    obtain ⟨hi,h⟩ := List.nodup_cons.mp hn
    obtain ⟨F,hf,⟨p⟩⟩ := ih h
    obtain ⟨r⟩ := switches_routing (endpoint L) s (bonds L) (bonds L) n emptySample i
    have hd : Disjoint (onPart s (bonds L) n i) F := by
      refine Finset.disjoint_left.mpr ?_
      intro g hg hg'
      exact hi ((Finset.mem_filter.mp hg).2 ▸ hf _ hg')
    refine ⟨_,?_,⟨r.thenDo p hd⟩⟩
    intro g hg
    rcases Finset.mem_union.mp hg with he|he
    · exact List.mem_cons.mpr (.inl (Finset.mem_filter.mp he).2)
    exact List.mem_cons.mpr (.inr (hf _ he))

theorem boxed_match (s : ℝ) (L : ℕ) :
    ∀ᵐ ω ∂law s, ∀ᶠ n in atTop,
      boxed L (parts s) (input s (bonds L) (bin n) ω) = box s L ω := by
  filter_upwards [eventual_record s (bonds L)] with ω hw
  filter_upwards [hw] with n he
  have eq : input s (bonds L) (bin n) (replace (bonds L) emptySample ω) =
      input s (bonds L) (bin n) ω := by
    funext g
    simp [input,replace]
  funext x
  unfold boxed box
  rw [← parts_val]
  simp only [List.foldl_map,switches_eq,eq,he,record,play_word]

end Slots
end Toth
