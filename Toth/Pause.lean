module

public import Toth.Quota

/-! A disjoint family of identity choices on input records that need no surgery. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Records
namespace Given

open Marks Function

namespace Selection

open ENNReal

namespace Quota


namespace Menu

variable {D U : Type*} {p : D → ℝ≥0∞} {C : ℝ≥0∞} {n N : ℕ}
  {V : Menu D U n N} {i j : D} {F : D → Prop}

def pause (V : Menu D U n N) (F : D → Prop) : Menu D (U ⊕ Fin n) n (N+n) where
  link i u j := match u with
    | .inl a => ¬F i ∧ V.link i a j
    | .inr _ => F i ∧ i = j
  entry i := (V.entry i).disjSum Finset.univ
  exit j := (V.exit j).disjSum Finset.univ
  num j := by simpa using Nat.add_le_add_right (V.num j) n
  uniq := by
    intro i a j k h l
    cases a with
    | inl => exact V.uniq h.2 l.2
    | inr => exact h.2.symm.trans l.2
  back := by
    intro i a j k h l
    cases a with
    | inl => exact V.back h.2 l.2
    | inr => exact h.2.trans l.2.symm

theorem pause_ready (h : ¬F i → V.Ready i) : (V.pause F).Ready i := by
  by_cases hi : F i
  · let A := (Finset.univ : Finset (Fin n)).image (@Sum.inr U (Fin n))
    have t : A ⊆ (V.pause F).choices i := by
      intro a ha
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨by simp [pause],i,⟨hi,rfl⟩,by simp [pause]⟩
    simpa [Ready,A,Finset.card_image_of_injective _ Sum.inr_injective] using Finset.card_le_card t
  let A := (V.choices i).image (@Sum.inl U (Fin n))
  have t : A ⊆ (V.pause F).choices i := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e,k,g,l⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨by simp [pause,e],k,⟨hi,g⟩,by simp [pause,l]⟩
  exact (h hi).trans (by simpa [A,Finset.card_image_of_injective _ Sum.inl_injective]
    using Finset.card_le_card t)


theorem pause_filled (hn : 0 < n) (hc : 1 ≤ C)
    (h : ¬F i → V.Ready i ∧ ∀ a ∈ V.entry i, ∀ j, V.link i a j → a ∈ V.exit j → p i ≤ C*p j) :
    (∑' j, (V.pause F).tab p C i j) = p i := by
  refine filled (pause_ready fun hi => (h hi).1) hn ?_
  intro a ha j k u
  cases a with
  | inl z => exact (h k.1).2 _ (by simpa [pause] using ha) _ k.2 (by simpa [pause] using u)
  | inr z =>
    rw [k.2]
    exact le_mul_of_one_le_left bot_le hc

theorem pause_acts (h : (V.pause F).tab p C i j ≠ 0) :
    (∃ a, V.link i a j) ∨ (F i ∧ i = j) := by
  obtain ⟨a,k⟩ := acts h
  cases a with
  | inl z => exact .inl ⟨z,k.2⟩
  | inr z => exact .inr k

end Menu

end Quota
end Selection
end Given
end Records
end Toth
