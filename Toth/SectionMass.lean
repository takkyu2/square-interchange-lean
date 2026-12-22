module

public import Toth.Reprice

/-! Carry an arbitrary measurable input restriction through nested redraws and the outer integral. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Records
namespace Given

open Marks Function


variable {D : Type*} {m : Sample → D}
  {s : ℝ} {H J : Finset Edge} {U V : Set Sample} {ω : Sample} {i : D}

def sectionMass (s : ℝ) (m : Sample → D) (J : Finset Edge) (ω : Sample)
    (U : Set Sample) (i : D) :=
  law s {ζ | replace J ω ζ ∈ U ∧ m (replace J ω ζ) = i}

theorem section_le (s : ℝ) (m : Sample → D) (J : Finset Edge) (ω : Sample)
    (U : Set Sample) (i : D) :
    sectionMass s m J ω U i ≤ chance s m J ω i :=
  measure_mono fun _ h => h.2

theorem section_mono (k : U ⊆ V) (s : ℝ) (m : Sample → D) (J : Finset Edge)
    (ω : Sample) (i : D) :
    sectionMass s m J ω U i ≤ sectionMass s m J ω V i :=
  measure_mono fun _ h => ⟨k h.1,h.2⟩

variable [MeasurableSpace D] [MeasurableSingletonClass D]

theorem section_meas (h : Measurable m) (a : MeasurableSet U) (s : ℝ)
    (J : Finset Edge) (i : D) : Measurable fun ω => sectionMass s m J ω U i :=
  measurable_measure_prodMk_left
    ((a.inter (h (measurableSet_singleton i))).preimage (measure_replace s J).measurable)

theorem nested (h : Measurable m) (a : MeasurableSet U) (j : H ⊆ J)
    (ω : Sample) (s : ℝ) (i : D) :
    sectionMass s m J ω U i = ∫⁻ ζ, sectionMass s m H (replace J ω ζ) U i ∂law s := by
  have e : MeasurableSet {ζ | replace J ω ζ ∈ U ∧ m (replace J ω ζ) = i} :=
    (a.inter (h (measurableSet_singleton i))).preimage (given_meas measurable_id J ω)
  have p := measure_replace s H
  unfold sectionMass
  rw [← p.measure_preimage e.nullMeasurableSet,pairLaw,Measure.prod_apply (e.preimage p.measurable)]
  apply lintegral_congr
  intro ζ
  apply congrArg (law s)
  have eq : replace J ω ∘ replace H ζ = replace H (replace J ω ζ) := by
    funext ξ i g
    by_cases l : g ∈ H
    · simp [replace,l,j l]
    simp [replace,l]
  ext ξ
  have k := congrFun eq ξ
  simp only [mem_preimage,mem_ofPred_eq,Function.uncurry]
  simp only [Function.comp_apply] at k
  rw [k]

omit [MeasurableSpace D] [MeasurableSingletonClass D] in
theorem section_exists (a : sectionMass s m J ω U i ≠ 0) : ∃ ξ ∈ U, m ξ = i := by
  obtain ⟨ζ,u,v⟩ := nonempty_of_measure_ne_zero a
  exact ⟨_,u,v⟩

theorem section_sum [Countable D] (h : Measurable m) (a : MeasurableSet U)
    (s : ℝ) (J : Finset Edge) :
    law s U = ∫⁻ ω, ∑' i, sectionMass s m J ω U i ∂law s := by
  have p := measure_replace s J
  rw [← p.measure_preimage a.nullMeasurableSet,pairLaw,Measure.prod_apply (a.preimage p.measurable)]
  apply lintegral_congr
  intro ω
  let W (i : D) := {ζ | replace J ω ζ ∈ U ∧ m (replace J ω ζ) = i}
  have k : Prod.mk ω ⁻¹' (uncurry (replace J) ⁻¹' U) = ⋃ i, W i := by
    ext; simp [W]
  rw [k]
  apply measure_iUnion
  · exact fun _ _ ne => Set.disjoint_left.mpr fun _ u v => ne (u.2.symm.trans v.2)
  exact fun i => (a.inter (h (measurableSet_singleton i))).preimage (given_meas measurable_id J ω)
end Given
end Records
end Toth
