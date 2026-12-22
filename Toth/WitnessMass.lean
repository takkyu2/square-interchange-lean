module

public import Toth.OpenPrice

/-! Count random finite sets of witnesses before and after a change of measure. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Many

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}
  {ω : Ω} {n : ℕ} {E : α → Set Ω}

def choices (E : α → Set Ω) (ω : Ω) : ℝ≥0∞ :=
  ∑' i, (E i).indicator 1 ω

omit [MeasurableSpace Ω] in
theorem lower (h : ∃ F : Finset α, n ≤ F.card ∧ ∀ i ∈ F, ω ∈ E i) :
    n ≤ choices E ω := by
  obtain ⟨F,l,w⟩ := h
  refine le_trans ?_ (sum_le_tsum (f := fun i => (E i).indicator 1 ω) F)
  simp only [Finset.sum_congr rfl (show ∀ i ∈ F, (E i).indicator (1 : Ω → ℝ≥0∞) ω = 1 from
    fun i k => indicator_of_mem (w _ k) _)]
  simpa using l

omit [MeasurableSpace Ω] in
theorem upper (h : ∃ F : Finset α, F.card ≤ n ∧ ∀ i, ω ∈ E i → i ∈ F) :
    choices E ω ≤ n := by
  obtain ⟨F,l,w⟩ := h
  rw [choices,tsum_eq_sum (s := F)
    (fun i e => indicator_of_notMem (fun h => e (w i h)) _)]
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ≥0∞)) ?_).trans (by simpa using l)
  intro i _
  by_cases a : ω ∈ E i <;> simp [a]

variable [Countable α]

theorem measurable (h : ∀ i, MeasurableSet (E i)) : Measurable (choices E) :=
  Measurable.tsum fun i => (measurable_const (a := (1:ℝ≥0∞))).indicator (h i)

theorem sum_eq (μ : Measure Ω) (h : ∀ i, MeasurableSet (E i)) :
    ∑' i, μ (E i) = ∫⁻ ω, choices E ω ∂μ := by
  unfold choices
  rw [lintegral_tsum (fun i => (show Measurable ((E i).indicator (1 : Ω → ℝ≥0∞)) from measurable_const.indicator (h i)).aemeasurable)]
  exact tsum_congr fun i => (lintegral_indicator_one (h i)).symm

theorem charge (μ : Measure Ω)
    (h : ∀ ω ∈ s, ∃ F : Finset α, n ≤ F.card ∧ ∀ i ∈ F, ω ∈ E i) :
    n * μ s ≤ ∑' i, μ (E i) := by
  let T := fun i => toMeasurable μ (E i)
  have u : ∀ i, MeasurableSet (T i) := fun _ => measurableSet_toMeasurable ..
  let S := {ω | ↑n ≤ choices T ω}
  have a : s ⊆ S := by
    intro ω m
    obtain ⟨F,l,w⟩ := h ω m
    exact lower ⟨F,l,fun i k => subset_toMeasurable _ _ (w _ k)⟩
  have d : MeasurableSet S := measurableSet_le measurable_const (measurable u)
  have t : ∑' i, μ (E i) = ∫⁻ ω, choices T ω ∂μ := by
    rw [← sum_eq μ u]
    exact tsum_congr fun _ => (measure_toMeasurable _).symm
  refine (mul_le_mul_of_nonneg_left (measure_mono a) bot_le).trans ?_
  rw [t,← lintegral_indicator_const d]
  refine lintegral_mono fun ω => ?_
  by_cases e : ω ∈ S
  · rw [indicator_of_mem e];exact e
  rw [indicator_of_notMem e];exact bot_le

theorem cap (μ : Measure Ω) (h : ∀ i, MeasurableSet (E i)) (t : ∀ i, E i ⊆ s)
    (w : ∀ ω, ∃ F : Finset α, F.card ≤ n ∧ ∀ i, ω ∈ E i → i ∈ F) :
    ∑' i, μ (E i) ≤ n * μ s := by
  rw [sum_eq μ h,← measure_toMeasurable s,← lintegral_indicator_const (measurableSet_toMeasurable ..)]
  refine lintegral_mono fun ω => ?_
  by_cases e : ω ∈ toMeasurable μ s
  · rw [indicator_of_mem e];exact upper (w _)
  have k (i) : ω ∉ E i := fun v => e (subset_toMeasurable _ _ (t _ v))
  simp [choices,k]

end Many
end Toth
