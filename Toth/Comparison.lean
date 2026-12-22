module

public import Toth.Wiring
public import Toth.Model

/-! Comparison on records followed by resampling under the original conditional law. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Records

variable {Ω D : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : Ω → D}

def weight (μ : Measure Ω) (r : Ω → D) (i : D) : ℝ≥0∞ :=
  μ (r ⁻¹' {i})

/-- Draw original hidden variables given the output record. A zero-mass
record is assigned zero mass under domination. -/
def resample (μ : Measure Ω) (r : Ω → D) (a : D → ℝ≥0∞) : Measure Ω :=
  Measure.sum fun i => (a i / weight μ r i) • μ.restrict (r ⁻¹' {i})

variable [IsFiniteMeasure μ] {a : D → ℝ≥0∞} {C : ℝ≥0∞}

theorem resample_le [Countable D] (hr : ∀ d, MeasurableSet (r ⁻¹' {d}))
    (ha : ∀ i, a i ≤ C * weight μ r i) :
    resample μ r a ≤ C • μ := by
  refine Measure.le_iff.mpr fun s hs => ?_
  let t (i : D) := s ∩ r ⁻¹' {i}
  have ht : Pairwise (Function.onFun Disjoint t) := by
    intro i j hij
    exact disjoint_left.mpr fun x hx hx' =>
      hij ((show r x = i from hx.2).symm.trans hx'.2)
  have eq : μ s = ∑' i, μ (t i) := by
    rw [← measure_iUnion ht (fun d => hs.inter (hr d))]
    congr 1
    ext x
    simp [t]
  rw [resample,Measure.sum_apply _ hs,smul_apply,smul_eq_mul,eq,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply hs]
  apply mul_le_mul_left
  by_cases hi : weight μ r i = 0
  · have hz : a i = 0 := by simpa [hi] using ha i
    simp [hz,hi]
  exact (ENNReal.div_le_iff hi (measure_ne_top _ _)).mpr (ha i)

theorem weight_resample (hr : ∀ d, MeasurableSet (r ⁻¹' {d}))
    (ha : ∀ i, a i ≤ C * weight μ r i) (d : D) :
    weight (resample μ r a) r d = a d := by
  change resample μ r a _ = _
  rw [resample, Measure.sum_apply _ (hr d), tsum_eq_single d]
  · rw [smul_apply,smul_eq_mul,Measure.restrict_apply (hr d),inter_self]
    by_cases hd : weight μ r d = 0
    · have hz : a d = 0 := by simpa [hd] using ha d
      simp [hz]
    exact ENNReal.div_mul_cancel hd (measure_ne_top _ _)
  intro i hi
  have dis : Disjoint (r ⁻¹' {d}) (r ⁻¹' {i}) :=
    disjoint_left.mpr fun x hx hx' => hi ((show r x = i from hx').symm.trans hx)
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply (hr d),
    disjoint_iff_inter_eq_empty.mp dis,measure_empty,mul_zero]

theorem resample_total (ha : ∀ i, a i ≤ C * weight μ r i) :
    resample μ r a univ = ∑' i, a i := by
  rw [resample,Measure.sum_apply _ MeasurableSet.univ]
  refine tsum_congr fun i => ?_
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  by_cases hi : weight μ r i = 0
  · have hz : a i = 0 := by simpa [hi] using ha i
    simp [hz]
  exact ENNReal.div_mul_cancel hi (measure_ne_top _ _)

end Records

namespace Wiring

variable {A U B D : Type*} {cell : A → U} {keep : A → Bool}
  {i j k : A ⊕ B} {μ : D → ℝ≥0∞} {C H : ℝ≥0∞}
  {w : D → A → A ⊕ B}

/-- Cost at each of the three individual switches, on successful inputs only.
All information held fixed during the three operations is implicit in μ. -/
def Paid (cell : A → U) (keep : A → Bool) (i j k : A ⊕ B)
    (w : D → A → A ⊕ B) (μ : D → ℝ≥0∞) (C : ℝ≥0∞) (d e : D) : Prop :=
  ∃ u v, Step cell keep i k (w d) (w u) ∧ Step cell keep j i (w u) (w v) ∧
    Step cell keep j k (w v) (w e) ∧
    μ d ≤ C * μ u ∧ μ u ≤ C * μ v ∧ μ v ≤ C * μ e

variable {d e : D}

theorem Paid.three (h : Paid cell keep i j k w μ C d e) :
    Three cell keep i j k (w d) (w e) := by
  obtain ⟨u,v,h₁,h₂,h₃,_⟩ := h
  exact ⟨w u,w v,h₁,h₂,h₃⟩

theorem Paid.cost (h : Paid cell keep i j k w μ C d e) : μ d ≤ C^3 * μ e := by
  obtain ⟨u,v,_,_,_,a,b,c⟩ := h
  rw [pow_succ,sq,mul_assoc,mul_assoc]
  exact a.trans (mul_le_mul_right (b.trans (mul_le_mul_right c _)) _)

/-- Fix one auxiliary inlet. Its original choice may depend on the whole input. -/
theorem charge (hw : Function.Injective w) (m : D → ℝ≥0∞)
    (hm : ∀ d, m d ≤ H * μ d)
    (hs : ∀ d, m d ≠ 0 → Paid cell keep i j k w μ C d e) :
    (∑' d, m d) ≤ H * C^3 * μ e := by
  by_cases hz : ∀ d, m d = 0
  · simp [hz]
  push Not at hz
  obtain ⟨d,hd⟩ := hz
  rw [tsum_eq_single d,mul_assoc]
  · exact (hm d).trans (mul_le_mul_right (hs d hd).cost _)
  intro d' ne
  by_contra h
  exact ne (hw ((hs d' h).three.recover (hs d hd).three))

/-- Forget the auxiliary inlet only at the end. Each possible inlet contributes
at most one preimage, even when the chosen contacts depend on intermediate wires. -/
theorem charge_all (hw : Function.Injective w) (m : (A ⊕ B) → D → ℝ≥0∞)
    (hm : ∀ k d, m k d ≤ H * μ d)
    (hs : ∀ k d, m k d ≠ 0 → Paid cell keep i j k w μ C d e)
    (out : Finset (A ⊕ B)) (ho : ∀ k d, m k d ≠ 0 → k ∈ out) :
    (∑' k, ∑' d, m k d) ≤ out.card * (H * C^3) * μ e := by
  rw [tsum_eq_sum (s := out)]
  · rw [mul_assoc]
    simpa using (Finset.sum_le_sum fun k (_ : k ∈ out) =>
      charge hw (m k) (hm k) (hs k))
  intro k hk
  have hz : ∀ d, m k d = 0 := fun d => by
    by_contra h
    exact hk (ho k d h)
  simp [hz]

/-- Conditional comparison with the original law on a fixed countable record
space. Total successful mass is preserved without dividing by the success rate. -/
theorem three_domination {Ω : Type*} [MeasurableSpace Ω] [Countable D]
    (P : Measure Ω) [IsFiniteMeasure P] (r : Ω → D) (hr : ∀ d, MeasurableSet (r ⁻¹' {d}))
    (hw : Function.Injective w) (m : D → (A ⊕ B) → D → ℝ≥0∞)
    (hm : ∀ e k d, m e k d ≤ H * Records.weight P r d)
    (hs : ∀ e k d, m e k d ≠ 0 → Paid cell keep i j k w (Records.weight P r) C d e)
    (out : D → Finset (A ⊕ B)) (ho : ∀ e k d, m e k d ≠ 0 → k ∈ out e)
    {N : ℕ} (hn : ∀ e, (out e).card ≤ N) :
    ∃ Q : Measure Ω, Q ≤ (N * (H * C^3)) • P ∧
      (∀ e, Records.weight Q r e = ∑' k, ∑' d, m e k d) ∧
      Q univ = ∑' e, ∑' k, ∑' d, m e k d := by
  let a (e : D) := ∑' k, ∑' d, m e k d
  have ha : ∀ e, a e ≤ N * (H * C^3) * Records.weight P r e := by
    intro e
    apply (charge_all hw (m e) (hm e) (hs e) (out e) (ho e)).trans
    exact mul_le_mul_left (mul_le_mul_left (Nat.cast_le.mpr (hn e)) _) _
  exact ⟨Records.resample P r a,Records.resample_le hr ha,
    Records.weight_resample hr ha, Records.resample_total ha⟩

end Wiring
end Toth
