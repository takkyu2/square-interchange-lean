module

public import Toth.RelayLaw

/-! Convert a uniform exterior comparison into a bound on records with too little reverse mass. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Account

open Slots Slots.Cuts MeasureTheory Wiring Records Records.Given
open scoped ENNReal

namespace Tube

open Planar Grid

namespace Passage

open Ear Pace Renewal Renewal.Layout Renewal.KeyEdit Real Filter Course.Bars
variable {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {C A W : Set Site}
  {lab : Site → Site} {p q z : Point} {x y w : Site} {l m n j k i r h d a N M : ℕ}
  {P Q F G R : Route} {H U V : Finset Site} {u t b e : List Point}
  {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {z₀ : Point × Point} {R₀ R₁ : Event} {τ : Survey L}
  {E Y S : Set Sample} {ρ : Measure Sample}

open Selection Selection.Quota ProbabilityTheory
variable {I : Type} [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
  {b : Sample → I} {τ₀ : I → I} {J A₀ : Finset Edge} {B δ : ℝ} {r₀ : ℝ≥0∞}


def under (s : ℝ) (J : Finset Edge) (b : Sample → I) (τ₀ : I → I) (r₀ : ℝ≥0∞)
    (i : I) : Set Sample :=
  {ω | r₀ * chance s b J ω (τ₀ i) < chance s b J ω i}

def test (s : ℝ) (J : Finset Edge) (b : Sample → I) (τ₀ : I → I) (r₀ : ℝ≥0∞)
    (i j : I) := under s J b τ₀ r₀ i ∩ b ⁻¹' {j}

omit [Countable I] in
theorem under_meas (h : Measurable b) (i : I) :
    MeasurableSet (under s J b τ₀ r₀ i) :=
  measurableSet_lt (measurable_const.mul (chance_meas _ h _ _)) (chance_meas _ h _ _)

omit [Countable I] in
theorem test_meas (h : Measurable b) (i j : I) :
    MeasurableSet (test s J b τ₀ r₀ i j) :=
  (under_meas h _).inter (h (measurableSet_singleton _))

omit [Countable I] in
theorem test_cost (h : Measurable b) (l : OnEdges A₀ b) (i : I) :
    r₀ * law s (test s J b τ₀ r₀ i (τ₀ i)) ≤ law s (test s J b τ₀ r₀ i i) := by
  let p := measure_replace s J
  have e (j) := test_meas (s := s) (J := J) (τ₀ := τ₀) (r₀ := r₀) h i j
  rw [← p.measure_preimage (e (τ₀ i)).nullMeasurableSet,
    ← p.measure_preimage (e i).nullMeasurableSet,pairLaw,
    Measure.prod_apply ((e (τ₀ i)).preimage p.measurable),
    Measure.prod_apply ((e i).preimage p.measurable),← lintegral_const_mul _
      (measurable_measure_prodMk_left ((e (τ₀ i)).preimage p.measurable))]
  refine lintegral_mono fun ω => ?_
  have u (j) : Prod.mk ω ⁻¹' (uncurry (replace J) ⁻¹' test s J b τ₀ r₀ i j) =
      if ω ∈ under s J b τ₀ r₀ i then read b J ω ⁻¹' {j} else ∅ := by
    ext ζ
    change (_ ∧ b (replace J ω ζ) ∈ ({j} : Set I)) ↔ _
    by_cases a : ω ∈ under s J b τ₀ r₀ i
    · rw [ite_eq_left a]
      change (replace J ω ζ ∈ under s J b τ₀ r₀ i ∧ _) ↔ _
      have t : replace J ω ζ ∈ under s J b τ₀ r₀ i := by
        simp only [under,mem_ofPred_eq,body (chance_local s l)]; exact a
      exact and_iff_right t
    rw [ite_eq_right a]
    have t : replace J ω ζ ∉ under s J b τ₀ r₀ i := by
      simp only [under,mem_ofPred_eq,body (chance_local s l)]; exact a
    exact iff_of_false (fun k => t k.1) id
  rw [u,u]
  split
  · exact le_of_lt ‹ω ∈ under s J b τ₀ r₀ i›
  simp

def reports (s : ℝ) (J : Finset Edge) (b : Sample → I) (τ₀ : I → I) (r₀ : ℝ≥0∞)
    (F : Finset I) (ω : Sample) (i : F) : Bool := if ω ∈ under s J b τ₀ r₀ i then true else false

theorem reports_ext (h : Measurable b) (l : OnEdges A₀ b) (F : Finset I) :
    Exterior D (reports s (core D) b τ₀ r₀ F) := by
  intro f
  constructor
  · have z : Measurable (reports s (core D) b τ₀ r₀ F) := by
      apply Measurable.of_eval
      intro i
      change Measurable (fun ω => if ω ∈ under s (core D) b τ₀ r₀ i then true else false)
      exact Measurable.ite (under_meas h _) measurable_const measurable_const
    exact z (measurableSet_singleton _)
  intro ω e ξ w
  change reports s (core D) b τ₀ r₀ F ω = f at e
  subst f
  apply funext
  intro i
  have z := chance_local s (J := core D) l ω ξ (fun i e k => w i e (Finset.mem_sdiff.mp k).2)
  have h₀ : ω ∈ under s (core D) b τ₀ r₀ i ↔ ξ ∈ under s (core D) b τ₀ r₀ i := by
    simp only [under,mem_ofPred_eq,z]
  unfold reports
  by_cases j : ω ∈ under s (core D) b τ₀ r₀ i
  · rw [ite_eq_left j,ite_eq_left (h₀.mp j)]
  rw [ite_eq_right j,ite_eq_right (mt h₀.mpr j)]

def Failure (s : ℝ) (J : Finset Edge) (b : Sample → I) (τ₀ : I → I) (r₀ : ℝ≥0∞) :=
  ⋃ i : I, test s J b τ₀ r₀ i i

theorem failure_meas (h : Measurable b) :
    MeasurableSet (Failure s J b τ₀ r₀) := MeasurableSet.iUnion fun _ => test_meas h _ _

omit [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem test_disjoint (s : ℝ) (J : Finset Edge) (b : Sample → I) (τ₀ : I → I) (r₀ : ℝ≥0∞) :
    Pairwise (Function.onFun Disjoint (fun i => test s J b τ₀ r₀ i i)) := by
  intro i j e
  exact Set.disjoint_left.mpr (fun _ v u => e ((mem_singleton_iff.mp v.2).symm.trans
    (mem_singleton_iff.mp u.2)))

omit [Countable I] in
theorem finite_test (h : Measurable b) (l : OnEdges A₀ b) (F : Finset I) :
    r₀ * law s (⋃ i ∈ F, test s J b τ₀ r₀ i (τ₀ i)) ≤
      law s (⋃ i ∈ F, test s J b τ₀ r₀ i i) := by
  refine (mul_le_mul_of_nonneg_left (measure_biUnion_finset_le F _) bot_le).trans ?_
  rw [Finset.mul_sum,measure_biUnion_finset ((test_disjoint ..).set_pairwise _)
    (fun _ _ => test_meas h _ _)]
  exact Finset.sum_le_sum fun i _ => test_cost h l i

def Doubles (B : ℝ) := ENNReal.ofReal (2*B)

omit [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem reduced {x y d : ℝ≥0∞} (l : x ≠ ∞)
    (a : Doubles B * y ≤ x) (b : x ≤ ENNReal.ofReal B * y + d) : x ≤ 2*d := by
  let z := ENNReal.ofReal B * y
  have e : 2*z = Doubles B * y := by
    rw [Doubles,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
    norm_num [z]
  have v : z+z ≤ x := by rwa [← two_mul,e]
  have u : z+z ≤ z+d := v.trans b
  have r : z ≠ ∞ := ne_top_of_le_ne_top l (le_self_add.trans v)
  rw [two_mul]
  exact b.trans (add_le_add (ENNReal.le_of_add_le_add_left r u) le_rfl)

def Labels (s : ℝ) (D : Finset Site) (x y : Site) (b : Sample → I) (τ₀ : I → I) :=
  ∀ ω, τ₀ (b ω) ≠ b ω → Both s ω D x y ∧
    ∀ ξ, Turn s D {x,y} (base x) (base y) ω ξ → b ξ = τ₀ (b ω)

theorem failure_small (h : Measurable b) (l : OnEdges A₀ b)
    (c : Compares s D x y B δ) (p : 1 ≤ B) (u : Labels s D x y b τ₀) :
    law s (Failure s (core D) b τ₀ (Doubles B)) ≤ ENNReal.ofReal (2*δ) := by
  let r := Doubles B
  let T := test s (core D) b τ₀ r
  rw [Failure,measure_iUnion (test_disjoint ..) (fun _ => test_meas h _ _),tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [← measure_biUnion_finset ((test_disjoint ..).set_pairwise _) (fun _ _ => test_meas h _ _),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  let E := ⋃ i ∈ F, T i i
  let Y := ⋃ i ∈ F, T i (τ₀ i)
  let f := reports s (core D) b τ₀ r F
  refine reduced (measure_ne_top _ _) (finite_test h l F) (c f (reports_ext h l F) E Y ?_)
  intro ω m
  obtain ⟨i,w⟩ := mem_iUnion.mp m
  obtain ⟨hi,a,z⟩ := mem_iUnion.mp w
  obtain rfl : b ω = i := z
  have e : τ₀ (b ω) ≠ b ω := by
    intro d
    have k : 1 ≤ r := (ENNReal.one_le_ofReal).mpr (by linarith)
    exact not_lt.mpr (le_mul_of_one_le_left' k) (by
      change r * chance s b (core D) ω (τ₀ (b ω)) < _ at a
      rw [d] at a
      exact a)
  obtain ⟨t,g⟩ := u ω e
  refine ⟨t,fun ξ v j => mem_iUnion.mpr ⟨b ω,mem_iUnion.mpr ⟨hi,?_,g _ v⟩⟩⟩
  have d := congrFun j ⟨b ω,hi⟩
  simpa [f,reports,a] using d

end Passage
end Tube
end Account
end Room
end Trace
end Toth
