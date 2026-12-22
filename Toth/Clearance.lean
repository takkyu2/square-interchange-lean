module

public import Toth.SectionMass

/-! Erase a rare, locally witnessed pattern and replace it by a clean one. No measurability of a choice of witnesses is needed. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Records
namespace Given

open Marks Function

variable {s : ℝ} {J F : Finset Edge} {X Y E Q : Set Sample} {k : ℝ≥0∞}
  {ω ξ ζ : Sample}


def fiber (s : ℝ) (J : Finset Edge) (X : Set Sample) (ω : Sample) :=
  law s {ζ | replace J ω ζ ∈ X}

def Across (J : Finset Edge) (ω ξ : Sample) := ∀ i e, e ∉ J → ω i e = ξ i e

def reset (s : ℝ) (J : Finset Edge) (Q X : Set Sample) :=
  {ω | ω ∈ Q ∧ fiber s J X ω ≠ 0}

theorem Across.redraw (J : Finset Edge) (ω ξ : Sample) :
    Across J ω (replace J ω ξ) :=
  fun i e m => by simp [replace,m]

theorem Across.fiber_eq (k : Across J ω ξ) (s : ℝ) (X : Set Sample) :
    fiber s J X ω = fiber s J X ξ := by
  have e : replace J ω = replace J ξ := by
    funext ζ i u
    by_cases l : u ∈ J
    · simp [replace,l]
    simp [replace,l,k _ _ l]
  rw [fiber,e,fiber]

theorem fiber_meas (h : MeasurableSet X) (s : ℝ) (J : Finset Edge) :
    Measurable (fiber s J X) :=
  measurable_measure_prodMk_left (h.preimage (measure_replace s J).measurable)

theorem fiber_sum (h : MeasurableSet X) (s : ℝ) (J : Finset Edge) :
    law s X = ∫⁻ ω, fiber s J X ω ∂law s := by
  have f := measure_replace s J
  rw [← f.measure_preimage h.nullMeasurableSet,pairLaw,Measure.prod_apply (h.preimage f.measurable)]
  rfl

theorem reset_meas (h : MeasurableSet X) (a : MeasurableSet Q) (s : ℝ) (J : Finset Edge) :
    MeasurableSet (reset s J Q X) :=
  a.inter (measurableSet_eq_fun (fiber_meas h s J) measurable_const).compl

theorem original (m : ω ∈ reset s J Q X) :
    ∃ ξ ∈ X, Across J ξ ω := by
  obtain ⟨ζ,t⟩ := nonempty_of_measure_ne_zero m.2
  exact ⟨_,t,fun i e h => (Across.redraw J ω ζ i e h).symm⟩

theorem dry_fiber (l : OnEdges J (· ∈ Q)) (i : fiber s J X ω ≠ 0) :
    fiber s J (reset s J Q X) ω = law s Q := by
  apply congrArg (law s)
  ext ζ
  have a := l (replace J ω ζ) ζ (fun i e h => by simp [replace,h])
  simp only [mem_ofPred_eq,reset,a,← (Across.redraw J ω ζ).fiber_eq,
    and_iff_left i]

theorem erase (h : MeasurableSet X) (q : MeasurableSet Q) (l : OnEdges J (· ∈ Q))
    (f : ∀ ω, fiber s J X ω ≤ k * law s Q) :
    law s X ≤ k * law s (reset s J Q X) := by
  have r := reset_meas h q s J
  rw [fiber_sum h s J,fiber_sum r s J,← lintegral_const_mul _ (fiber_meas r s J)]
  refine lintegral_mono fun ω => ?_
  by_cases i : fiber s J X ω = 0
  · rw [i];exact bot_le
  rw [dry_fiber l i]
  exact f _

theorem erase_of (h : MeasurableSet X) (q : MeasurableSet Q) (l : OnEdges J (· ∈ Q))
    (u : OnEdges J (· ∈ E)) (d : X ⊆ E) (p : law s E ≤ k * law s Q) :
    law s X ≤ k * law s (reset s J Q X) := by
  apply erase h q l
  intro ω
  refine le_trans (measure_mono ?_) p
  intro ζ a
  have e := u (replace J ω ζ) ζ (fun i e h => by simp [replace,h])
  exact Eq.mp e (d a)

end Given
end Records
end Toth
