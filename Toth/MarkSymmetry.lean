module

public import Toth.MarkScore

/-! Symmetry of the marked displacement by reversing after moving the root. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {s t : ℝ}

theorem root_sign (hs : 0 < s) (n : ℕ) :
    ∀ᵐ ω ∂law s, let η := Reversal.backward s (reroot s n ω)
    (Long (plane s η) 0 n ↔ Long (plane s ω) 0 n) ∧ pos s n η = -pos s n ω := by
  have h := (measure_reroot s hs n).quasiMeasurePreserving
  filter_upwards [h.ae (Reversal.inverse s hs),h.ae (construction s hs).2.2,
    h.ae (ae_regular s hs),long_reroot s hs n] with ω e r m l
  let v := pos s n ω
  have q : pos s n (Reversal.backward s (reroot s n ω)) = -v := by
    have a := translated_iterate (s := s) (v := v) (ω := ω) m (-v) n
    rw [neg_add_cancel] at a
    change (plane s (reroot s n ω))^[n] (-v) + v = v at a
    have d := add_right_cancel (a.trans (zero_add v).symm)
    unfold pos
    rw [← d,e.iterate n _]
  refine ⟨?_,q⟩
  rw [← l n]
  refine forall_congr' fun i => forall_congr' fun _ => not_congr ⟨fun hi => ?_,fun hi => ?_⟩
  · have u : LeftInverse (plane s (reroot s n ω))
        (plane s (Reversal.backward s (reroot s n ω))) := e.rightInverse_of_surjective r.1.2
    exact (congrArg ((plane s (reroot s n ω))^[i+1]) hi.symm).trans (u.iterate _ _)
  exact (congrArg ((plane s (Reversal.backward s (reroot s n ω)))^[i+1]) hi.symm).trans
    (e.iterate _ _)

def block (s : ℝ) (n : ℕ) (a : Site) := {ω | Long (plane s ω) 0 n ∧ pos s n ω = a}

theorem block_meas (s : ℝ) (n : ℕ) (a : Site) : MeasurableSet (block s n a) :=
  (measurable_long (measurable_plane s) 0 n).inter ((measurable_pos s n).eq_const a).setOf

theorem block_symm (hs : 0 < s) (n : ℕ) (a : Site) :
    (law s).real (block s n (-a)) = (law s).real (block s n a) := by
  have hf := (Reversal.measure_backward s).comp (measure_reroot s hs n)
  rw [← hf.measureReal_preimage (block_meas s n (-a)).nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [root_sign hs n] with ω he
  simp only [block,mem_preimage,comp_apply,mem_ofPred_eq,he.1,he.2,neg_inj]

def endEvent (s : ℝ) (b : Bool) (n : ℕ) (a : Site) :=
  {w : World | First (plane s w.1) w.2 0 b n ∧ pos s (n+1) w.1 = a}

theorem end_meas (s : ℝ) (b : Bool) (n : ℕ) (a : Site) : MeasurableSet (endEvent s b n a) :=
  ((first_meas (fun y => (measurable_plane s y).comp measurable_fst) measurable_snd 0 b n).and
    (((measurable_pos s (n+1)).comp measurable_fst).eq_const a)).setOf

theorem end_mass (hs : 0 < s) (ht : 1 ≤ t) (b : Bool) (n : ℕ) (a : Site) :
    (joint s t).real (endEvent s b n a) =
      (prob t b * (1-t⁻¹)^n * t⁻¹) * (law s).real (block s (n+1) a) := by
  let B := block s (n+1) a
  let E := endEvent s b n a
  have hi := (integrable_const (μ := law s) (1:ℝ)).indicator (block_meas s (n+1) a)
  have h : ∀ᵐ ω ∂law s, B.indicator (fun _ => (1:ℝ)) ω ≠ 0 →
      (fieldLaw t).real {ξ | (ω,ξ) ∈ E} = prob t b * (1-t⁻¹)^n * t⁻¹ := by
    filter_upwards [(construction s hs).2.2] with ω hu
    intro e
    have m : ω ∈ B := by_contra fun hn => e (indicator_of_notMem hn _)
    simpa only [E,endEvent,mem_ofPred_eq,m.2,and_true] using first_prob ht hu.1.1 m.1 b
  have eq : E.indicator (B.indicator (fun _ => (1:ℝ)) ∘ Prod.fst) =
      E.indicator (fun _ => (1:ℝ)) := by
    apply indicator_congr
    exact fun w hw => indicator_of_mem (show w.1 ∈ B from ⟨hw.1.1,hw.2⟩) _
  have v := (integrate_mask (end_meas s b n a) hi h).2
  rw [eq,integral_indicator_const _ (end_meas s b n a),integral_indicator_const _
    (block_meas s (n+1) a),smul_eq_mul,smul_eq_mul,mul_one,mul_one] at v
  exact v


theorem end_union (s : ℝ) (b : Bool) {a : Site} (ha : a ≠ 0) :
    (forward s b 0 ⁻¹' {a}) = ⋃ n, endEvent s b n a := by
  ext w
  rw [mem_preimage,mem_singleton_iff,mem_iUnion]
  constructor
  · intro e
    obtain ⟨i,h⟩ := moved_iff.mp (show forward s b 0 w ≠ 0 from e.symm ▸ ha)
    exact ⟨i,h,h.point_eq.symm.trans e⟩
  exact fun ⟨_,h,e⟩ => h.point_eq.trans e

theorem end_disjoint (s : ℝ) (b : Bool) (a : Site) :
    Pairwise (Function.onFun Disjoint fun n => endEvent s b n a) :=
  fun _ _ ne => disjoint_left.mpr fun _ h g => ne (h.1.unique g.1)

theorem end_symm (hs : 0 < s) (ht : 1 ≤ t) (b : Bool) :
    (joint s t).map (fun w => -forward s b 0 w) = (joint s t).map (forward s b 0) := by
  apply Measure.ext_of_singleton
  intro a
  have mf := measurable_forward s b 0
  have mg : Measurable (fun w => -forward s b 0 w) := mf.neg
  rw [Measure.map_apply mg (measurableSet_singleton _),
    Measure.map_apply mf (measurableSet_singleton _)]
  have eq : (fun w => -forward s b 0 w) ⁻¹' {a} = forward s b 0 ⁻¹' {-a} := by
    ext; simp [neg_eq_iff_eq_neg]
  rw [eq]
  by_cases ha : a = 0
  · simp [ha]
  rw [end_union _ _ (neg_ne_zero.mpr ha),end_union _ _ ha,
    measure_iUnion (end_disjoint ..) (fun i => end_meas s b i _),
    measure_iUnion (end_disjoint ..) (fun i => end_meas s b i _)]
  apply tsum_congr
  intro n
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def,← measureReal_def,end_mass hs ht,end_mass hs ht,block_symm hs]

theorem centered (hs : 0 < s) (ht : 1 ≤ t) (b : Bool) (G : Site → ℝ)
    (odd : ∀ a, G (-a) = -G a) :
    ∫ w, G (forward s b 0 w) ∂joint s t = 0 := by
  have mf := measurable_forward s b 0
  have hm : Measurable G := measurable_of_countable _
  have e : ∫ w, G (forward s b 0 w) ∂joint s t =
      ∫ w, G (-forward s b 0 w) ∂joint s t := by
    rw [← integral_map mf.aemeasurable hm.aestronglyMeasurable,
      ← integral_map (φ := fun w => -forward s b 0 w) mf.neg.aemeasurable hm.aestronglyMeasurable,
      end_symm hs ht]
  simp_rw [odd] at e
  rw [integral_neg] at e
  linarith

theorem past_centered (hs : 0 < s) (ht : 1 ≤ t) (b : Bool) (G : Site → ℝ)
    (odd : ∀ a, G (-a) = -G a) :
    ∫ w, G (previous s b 0 w) ∂joint s t = 0 := by
  have mf := measure_flip s t
  have hm : Measurable fun w => G (forward s b 0 w) :=
    (measurable_of_countable G).comp (measurable_forward _ _ _)
  simpa only [previous,comp_apply,mf.map_eq,centered hs ht b G odd] using
    (integral_map (μ := joint s t) mf.measurable.aemeasurable hm.aestronglyMeasurable).symm

end Marks
end Toth
