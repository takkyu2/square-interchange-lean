module

public import Toth.MarkReader
public import Toth.BoxRouting

/-! The joint input law of occupancy bits and arbitrary finitely many marking bits. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

open Slots

def bitLaw (t : ℝ) (ht : 1 ≤ t) : Readers.Law Bool where
  mass := prob t
  nonneg := prob_nonneg ht
  norm := by simp [prob]

abbrev Switches (s : ℝ) (L n : ℕ) := Variable s (bonds L) n

def priorBits (s : ℝ) {t : ℝ} (ht : 1 ≤ t) (L n : ℕ) (J : Finset Site) :
    Combo (Switches s L n) J → Readers.Law Bool :=
  Sum.elim (prior s (bonds L) (bin n)) (fun _ => bitLaw t ht)

def allBits (s : ℝ) (L n : ℕ) (J : Finset Site) (w : World) : Combo (Switches s L n) J → Bool :=
  Sum.elim (input s (bonds L) (bin n) w.1) (fun x => w.2 x)

theorem allBits_meas (s : ℝ) (L n : ℕ) (J : Finset Site) :
    Measurable (allBits s L n J) := by
  apply Measurable.of_eval
  rintro (i|i)
  · exact (measurable_pi_apply i).comp ((measurable_input s (bonds L) (measurable_bin n)).comp
      measurable_fst)
  exact (measurable_pi_apply i.val).comp measurable_snd

variable {t : ℝ}

theorem allBits_prob (s : ℝ) (ht : 1 ≤ t) (L n : ℕ) (J : Finset Site)
    (b : Combo (Switches s L n) J → Bool) :
    (joint s t).real {w | allBits s L n J w = b} = ∏ i, (priorBits s ht L n J i).mass (b i) := by
  let E : ↥J → Set Bool := fun i => {b (.inr i)}
  have eq : {w | allBits s L n J w = b} =
      {ω | input s (bonds L) (bin n) ω = keys b} ×ˢ {ξ : Mask | ∀ i : J, ξ i ∈ E i} := by
    ext w
    exact ⟨fun h => ⟨funext fun i => congrFun h (.inl i),fun i => congrFun h (.inr i)⟩,
      fun h => funext fun i => by cases i with
        | inl a => exact congrFun h.1 a
        | inr a => exact h.2 a⟩
  rw [eq,joint,measureReal_prod_prod,input_prob _ _ (measurable_bin n),fieldLaw,
    finite_eval _ _ E (fun _ => measurableSet_singleton _),Fintype.prod_sum_type]
  simp [E,coin_prob ht,priorBits,keys,bitLaw]

theorem allBits_integral (s : ℝ) (ht : 1 ≤ t) (L n : ℕ) (J : Finset Site)
    [DecidableEq (Combo (Switches s L n) J)]
    (Y : (Combo (Switches s L n) J → Bool) → ℝ) :
    ∫ w, Y (allBits s L n J w) ∂joint s t = (Readers.joint (priorBits s ht L n J)).E Y := by
  have hm := allBits_meas s L n J
  have hi : Integrable Y ((joint s t).map (allBits s L n J)) := Integrable.of_finite
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable,integral_fintype hi]
  apply Finset.sum_congr rfl
  intro b _
  rw [smul_eq_mul,measureReal_def,Measure.map_apply hm (measurableSet_singleton _),
    ← measureReal_def]
  exact congrArg (· * Y b) (allBits_prob s ht L n J b)

end Marks
end Toth
