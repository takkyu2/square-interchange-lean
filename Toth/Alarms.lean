module

public import Toth.GapWidth

/-! Probability of a narrow gap on one perimeter. This estimate concerns a fixed list of names, without conditioning on counts. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots
namespace Cuts

open Real Function

variable {F : Finset Edge} {s a b : ℝ} {ω ξ : Sample} {c : Layer}
  {t u : Tick} {m n : ℕ}

theorem uniform (s : ℝ) (t : Tick) :
    MeasurePreserving (fun c => time c t) (layerLaw s) volume :=
  (clock_stamp s t.2).comp (measurePreserving_eval_infinitePi _ t.1)

theorem uniforms (s : ℝ) (k : t ≠ u) :
    MeasurePreserving (fun c => (time c t,time c u)) (layerLaw s) (volume.prod volume) := by
  rcases t with ⟨e,i⟩
  rcases u with ⟨f,j⟩
  by_cases h : e = f
  · subst f
    have x : i ≠ j := by rintro rfl;exact k rfl
    exact ((eval_pair volume x).comp (clock_times s)).comp
      (measurePreserving_eval_infinitePi _ e)
  exact ((clock_stamp s i).prod (clock_stamp s j)).comp (eval_pair (clockLaw s) h)

def close (a : ℝ) := {z : unitInterval × unitInterval | |(z.1:ℝ) - z.2| < a}

def margin (a : ℝ) := {x : unitInterval | (x:ℝ) < a ∨ 1 < x.val+a}

theorem measurable_close (a : ℝ) : MeasurableSet (close a) :=
  measurableSet_lt (by fun_prop) measurable_const

theorem measurable_margin (a : ℝ) : MeasurableSet (margin a) :=
  (measurableSet_lt measurable_subtype_coe measurable_const).union
    (measurableSet_lt measurable_const (measurable_subtype_coe.add measurable_const))

theorem close_eval (ha : 0 ≤ a) :
    (volume.prod volume).real (close a) ≤ 2 * a := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_measureReal,
    Measure.prod_apply (measurable_close a)]
  refine le_trans (b := ∫⁻ _ : unitInterval, ENNReal.ofReal (2*a) ∂volume) ?_ (by simp)
  refine lintegral_mono fun x => ?_
  rw [unitInterval.volume_apply]
  apply le_trans (b := volume (Icc (x.val-a) (x.val+a)))
  · apply measure_mono
    rintro _ ⟨y,m,rfl⟩
    have h := abs_lt.mp (show |(x:ℝ) - y| < a from m)
    constructor <;> linarith
  rw [Real.volume_Icc];exact ENNReal.ofReal_le_ofReal (by linarith)

theorem margin_eval (ha : 0 ≤ a) : volume.real (margin a) ≤ 2*a := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_measureReal,unitInterval.volume_apply]
  apply le_trans (b := volume (Icc 0 a ∪ Icc (1-a) 1))
  · apply measure_mono
    rintro _ ⟨y,(m|m),rfl⟩
    · exact .inl ⟨y.property.1,m.le⟩
    exact .inr ⟨by linarith,y.property.2⟩
  refine (measure_union_le ..).trans ?_
  rw [Real.volume_Icc,Real.volume_Icc,sub_zero,sub_sub_cancel,← ENNReal.ofReal_add ha ha,two_mul]

def alarm (a : ℝ) (t u : Tick) : Set Layer :=
  if t = u then (fun c => time c t) ⁻¹' margin a
  else (fun c => (time c t,time c u)) ⁻¹' close a

theorem alarm_meas (a : ℝ) (t u : Tick) : MeasurableSet (alarm a t u) := by
  by_cases h : t = u
  · rw [alarm,ite_eq_left h];exact (measurable_margin a).preimage (uniform 1 t).measurable
  rw [alarm,ite_eq_right h];exact (measurable_close a).preimage (uniforms 1 h).measurable

theorem alarm_bound (ha : 0 ≤ a) (s : ℝ) (t u : Tick) :
    (layerLaw s).real (alarm a t u) ≤ 2*a := by
  by_cases h : t = u
  · rw [alarm,ite_eq_left h,
      (uniform s t).measureReal_preimage (measurable_margin a).nullMeasurableSet]
    exact margin_eval ha
  rw [alarm,ite_eq_right h,(uniforms s h).measureReal_preimage (measurable_close a).nullMeasurableSet]
  exact close_eval ha

theorem alarms (F : Finset Edge) (n : ℕ) (a : ℝ) :
    {c | ¬ Spaced F n a c} = ⋃ t ∈ roster F n, ⋃ u ∈ roster F n, alarm a t u := by
  ext c
  rw [mem_ofPred_eq]
  constructor
  · intro k
    by_contra e
    apply k
    constructor
    · intro t m
      have l : c ∉ alarm a t t := fun j => e (mem_iUnion₂.mpr
        ⟨_,m,mem_iUnion₂.mpr ⟨_,m,j⟩⟩)
      simpa [alarm,margin] using l
    intro t m u j h
    have l : c ∉ alarm a t u := fun p => e (mem_iUnion₂.mpr
      ⟨_,m,mem_iUnion₂.mpr ⟨_,j,p⟩⟩)
    simpa [alarm,close,h] using l
  intro k h
  obtain ⟨t,m,l⟩ := mem_iUnion₂.mp k
  obtain ⟨u,j,g⟩ := mem_iUnion₂.mp l
  by_cases r : t = u
  · rw [alarm,ite_eq_left r] at g
    exact g.elim (h.1 _ m).1.not_gt (h.1 _ m).2.not_gt
  rw [alarm,ite_eq_right r] at g
  exact (h.2 _ m _ j r).not_gt g

theorem spaced_meas (F : Finset Edge) (n : ℕ) (a : ℝ) :
    MeasurableSet {c | Spaced F n a c} := by
  apply MeasurableSet.of_compl
  rw [show {c | Spaced F n a c}ᶜ = _ from alarms F n a]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun t _ =>
    MeasurableSet.biUnion (Finset.countable_toSet _) fun u _ => alarm_meas a t u

theorem spacing_loss (ha : 0 ≤ a) (s : ℝ) (F : Finset Edge) (n : ℕ) :
    (layerLaw s).real {c | ¬ Spaced F n a c} ≤ (F.card * (n:ℝ))^2 * (2*a) := by
  rw [alarms]
  refine (measureReal_biUnion_finset_le _ _).trans (le_trans (b :=
    ∑ _t ∈ roster F n, ∑ _u ∈ roster F n, 2*a) ?_ ?_)
  · exact Finset.sum_le_sum fun _ _ => (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun _ _ => alarm_bound ha s _ _)
  simp [roster]; exact le_of_eq (by ring)

end Cuts
end Slots
end Toth
