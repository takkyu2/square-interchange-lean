module

public import Toth.Subwords
public import Toth.SpliceMass

/-! Transfer of the two-section comparison to the clock law with every other subword held fixed. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots
namespace Cuts

open Real Function

open Panel ENNReal

abbrev Two (J : Type*) := Option (Option J)

variable {J : Type*} [Fintype J] {F : Finset Edge} {D : Two J → Set unitInterval}

def join (w : J → List F) (u v : List F) : Two J → List F
  | none => u
  | some none => v
  | some (some j) => w j

def slices (D : Two J → Set unitInterval) (w : J → List F)
    (P : List F → List F → Prop) : Set Layer :=
  {c | ∃ u v, P u v ∧ observe D F c = join w u v}

def mass (s : ℝ) (D : Set unitInterval) := (rate s:ℝ)*volume.real D

def outside (s : ℝ) (D : Two J → Set unitInterval) (w : J → List F) :=
  ENNReal.ofReal (exp (-(rate s:ℝ))^F.card) * ∏ j, price (mass s (D (some (some j)))) (w j)

theorem slices_law (m : ∀ j, MeasurableSet (D j)) (hd : Pairwise (onFun Disjoint D))
    (ha : ∀ x, ∃ j, x ∈ D j) (s : ℝ) (w : J → List F) (P : List F → List F → Prop) :
    layerLaw s (slices D w P) = outside s D w *
      pairValue (mass s (D none)) (mass s (D (some none))) P := by
  let A (p : List F × List F) := {c | P p.1 p.2 ∧ observe D F c = join w p.1 p.2}
  have e : slices D w P = ⋃ p, A p := by ext; simp [slices,A]
  have md (p) : NullMeasurableSet (A p) (layerLaw s) := by
    by_cases h : P p.1 p.2
    · simp only [A,h,true_and]
      apply (measurable_shows m (join w p.1 p.2)).nullMeasurableSet.congr
      filter_upwards [no_ties s] with c hc
      exact (readout_iff hd ha hc).symm
    simp [A,h]
  have dj : Pairwise (onFun Disjoint A) := by
    rintro ⟨u,v⟩ ⟨a,b⟩ ne
    apply disjoint_left.mpr
    exact fun _ h k => ne (Prod.ext (congrFun (h.2.symm.trans k.2) none)
      (congrFun (h.2.symm.trans k.2) (some none)))
  rw [e,measure_iUnion₀ (fun _ _ h => (dj h).aedisjoint) md,tsum_prod',pairValue,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro u
  rw [value,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro v
  by_cases h : P u v
  · simp only [A,h,true_and,charge,ite_true]
    rw [subword_law m hd ha,Fintype.prod_option,Fintype.prod_option]
    simp only [outside,mass,join]
    ac_rfl
  simp [A,charge,h]

theorem hold_fixed {P Q : List F → List F → Prop} {C : ℝ≥0∞}
    (m : ∀ j, MeasurableSet (D j)) (hd : Pairwise (onFun Disjoint D))
    (ha : ∀ x, ∃ j, x ∈ D j) (s : ℝ) (w : J → List F)
    (h : pairValue (mass s (D none)) (mass s (D (some none))) P ≤
      C * pairValue (mass s (D none)) (mass s (D (some none))) Q) :
    layerLaw s (slices D w P) ≤ C * layerLaw s (slices D w Q) := by
  rw [slices_law m hd ha,slices_law m hd ha,mul_left_comm C]
  exact mul_le_mul_right h _

end Cuts
end Slots
end Toth
