module

public import Toth.InsertionLaw

/-! Weighted substitutions on arbitrary products. The cost is multiplied only over coordinates actually moved. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Change

open Function Real


variable {I X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f g : X → X} {c d : X → ℝ≥0∞}

structure Rule (μ : Measure X) (f : X → X) (c : X → ℝ≥0∞) : Prop where
  move : Measurable f
  factor : Measurable c
  apply : ∀ (u : X → ℝ≥0∞), Measurable u →
    (∫⁻ x, c x * u (f x) ∂μ) = ∫⁻ x, u x ∂μ

theorem same (μ : Measure X) : Rule μ id (fun _ => 1) :=
  ⟨measurable_id,measurable_const,by simp⟩

theorem Rule.next (h : Rule μ f c) (k : Rule μ g d) :
    Rule μ (g ∘ f) (fun x => c x * d (f x)) := by
  refine ⟨k.move.comp h.move,h.factor.mul (k.factor.comp h.move),?_⟩
  intro u m
  simp_rw [Function.comp_apply,mul_assoc]
  rw [h.apply (fun x => d x * u (g x)) (k.factor.mul (m.comp k.move)),k.apply _ m]

variable [DecidableEq I] [IsProbabilityMeasure μ]

def oneAt (i : I) (f : X → X) (x : I → X) := update x i (f (x i))

theorem Rule.single (h : Rule μ f c) (i : I) :
    Rule (Measure.infinitePi fun _ : I => μ) (oneAt i f) (fun x => c (x i)) := by
  have k : Measurable (oneAt i f) :=
    measurable_update' |>.comp (measurable_id.prodMk (h.move.comp (measurable_pi_apply i)))
  have n : Measurable (fun x : I → X => c (x i)) := h.factor.comp (measurable_pi_apply i)
  refine ⟨k,n,?_⟩
  intro u m
  have j := Insertion.resample μ i
  have t : Measurable (fun x : I → X => c (x i) * u (oneAt i f x)) := (n.mul (m.comp k))
  rw [← j.lintegral_comp t,← j.lintegral_comp m]
  refine (lintegral_prod _ (t.comp j.measurable).aemeasurable).trans
    (Eq.trans ?_ (lintegral_prod _ (m.comp j.measurable).aemeasurable).symm)
  apply lintegral_congr
  intro x
  simp only [Function.comp_apply,oneAt,update_self,update_idem]
  exact h.apply (fun y => u (update x i y)) (m.comp (measurable_update'.comp
    (measurable_const.prodMk measurable_id)))

def changeAt (F : Finset I) (f : X → X) (x : I → X) (i : I) :=
  if i ∈ F then f (x i) else x i

theorem Rule.many (h : Rule μ f c) (F : Finset I) :
    Rule (Measure.infinitePi fun _ : I => μ) (changeAt F f)
      (fun x => ∏ i ∈ F, c (x i)) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [show changeAt (I := I) ∅ f = id by ext; simp [changeAt]]
    simpa using same (Measure.infinitePi fun _ : I => μ)
  | @insert i F hi ih =>
    have e : changeAt (insert i F) f = changeAt F f ∘ oneAt i f := by
      funext x j
      by_cases a : j = i
      · subst j;simp [oneAt,changeAt,hi]
      simp [oneAt,changeAt,a]
    rw [e]
    have p := (h.single i).next ih
    have eq (x : I → X) : (∏ j ∈ insert i F, c (x j)) =
        c (x i) * ∏ j ∈ F, c ((oneAt i f x) j) := by
      rw [Finset.prod_insert hi]
      congr 1
      exact Finset.prod_congr rfl fun j l => by
        rw [oneAt,update_of_ne (show j ≠ i from fun t => hi (t ▸ l))]
    simp_rw [eq]
    exact p


variable {φ : unitInterval → unitInterval} {a : unitInterval → ℝ≥0∞}

def clock (φ : unitInterval → unitInterval) (x : Clock) : Clock :=
  (x.1,changeAt (Finset.range x.1) φ x.2)

def weight (a : unitInterval → ℝ≥0∞) (x : Clock) :=
  ∏ j ∈ Finset.range x.1, a (x.2 j)

theorem Rule.clockwise (h : Rule volume φ a) (s : ℝ) :
    Rule (clockLaw s) (clock φ) (weight a) := by
  have m : Measurable (clock φ) := measurable_from_prod_countable_right fun n =>
    measurable_const.prodMk (h.many (Finset.range n)).move
  have v : Measurable (weight a) := measurable_from_prod_countable_right fun n =>
    (h.many (Finset.range n)).factor
  refine ⟨m,v,?_⟩
  intro u k
  have w : Measurable (fun x => weight a x * u (clock φ x)) := v.mul (k.comp m)
  rw [clockLaw,lintegral_prod _ w.aemeasurable,lintegral_prod _ k.aemeasurable]
  refine lintegral_congr fun n => ?_
  exact (h.many (Finset.range n)).apply (fun z => u (n,z))
    (k.comp (measurable_const.prodMk measurable_id))

def move (i : ℕ) (F : Finset Edge) (φ : unitInterval → unitInterval) (ω : Sample) :=
  oneAt i (changeAt F (clock φ)) ω

def factorAt (i : ℕ) (F : Finset Edge) (a : unitInterval → ℝ≥0∞) (ω : Sample) :=
  ∏ e ∈ F, weight a (ω i e)

theorem Rule.slab (h : Rule volume φ a) (s : ℝ) (i : ℕ) (F : Finset Edge) :
    Rule (law s) (Change.move i F φ) (factorAt i F a) :=
  ((h.clockwise s).many F).single i



omit [IsProbabilityMeasure μ] in
theorem Rule.compare (h : Rule μ f c) {B : ℝ≥0∞} {v u : X → ℝ≥0∞} (m : Measurable v)
    (w : ∀ᵐ x ∂μ, B * u x ≤ c x * v (f x)) :
    B * (∫⁻ x, u x ∂μ) ≤ ∫⁻ x, v x ∂μ :=
  (lintegral_const_mul_le _ _).trans ((lintegral_mono_ae w).trans (h.apply _ m).le)

end Change
end Toth
