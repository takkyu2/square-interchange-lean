module

public import Toth.ExposedRoom

/-! Exterior truncation in a sum of masses over pairs of named entrances. -/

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

namespace Renewal
namespace KeyEdit

open Toth.Trace.Pace ProbabilityTheory

variable {s : ℝ} {A D : Finset Site} {C : Set Site} {ω ξ : Sample}
  {p v : Score} {x y : Point} {u : Key} {i m n h j : ℕ} {e : Edge}
  {a b : ℝ≥0∞} {t : Pace.Times} {π : Equiv.Perm ℕ}

open Billing

variable {Z Y : Finset Key} {μ : Measure Sample}

abbrev Event := Point × Point → Set Sample

def weight (μ : Measure Sample) (R : Event) := ∑' z, μ (R z)

def Known (R : Event) := ∀ z, MeasurableSet (R z)

def trim (Z : Finset Key) (n : ℕ) (R : Event) : Event :=
  fun j => {ω | short Z n ω} ∩ R j

def priced (v : Score) (R : Event) (ω : Sample) (z : Point × Point) :=
  if Distinct ω ∧ ω ∈ R z then v ω else 0

variable {R S : Event}

theorem distinct_meas : MeasurableSet {ω : Sample | Distinct ω} := by
  have y (i : ℕ) (t : Tick) : Measurable fun ω : Sample => Slots.time (ω i) t :=
    (measurable_pi_apply _).comp
      (((measurable_pi_apply _).comp (measurable_pi_apply _)).snd)
  refine measurableSet_setOfPred.mpr (Measurable.forall fun i =>
    Measurable.forall fun t => Measurable.forall fun r =>
      Measurable.imp ?_ measurable_const)
  exact measurableSet_setOfPred.mp (measurableSet_eq_fun (y i t) (y i r))

theorem short_meas (Z : Finset Key) (n : ℕ) : MeasurableSet {ω | short Z n ω} :=
  measurableSet_setOfPred.mpr (Measurable.forall fun _ => Measurable.forall fun _ =>
    measurableSet_setOfPred.mp (measurableSet_lt (known_size _) measurable_const))

theorem Known.trimmed (a : Known R) (Z : Finset Key) (n : ℕ) : Known (trim Z n R) :=
  fun j => (short_meas ..).inter (a j)

theorem Known.price (a : Known R) (q : Measurable v) (z : Point × Point) :
    Measurable fun ω => priced v R ω z :=
  Measurable.ite (distinct_meas.inter (a z)) q measurable_const

theorem Known.cost (a : Known R) (q : Measurable v) :
    Measurable (total (priced v R)) := Measurable.tsum (a.price q)

theorem Known.integral (a : Known R) (q : Measurable v) (s : ℝ) :
    (∫⁻ ω, total (priced v R) ω ∂law s) = weight (weighted s v) R := by
  unfold total weight
  rw [lintegral_tsum (fun z => (a.price q z).aemeasurable)]
  refine tsum_congr fun z => ?_
  rw [weighted_eq s v (a z)]
  apply lintegral_congr_ae
  filter_upwards [fair s ∅] with ω w
  simp [priced,w.1,restricted,Set.indicator]

theorem Known.clipped (a : Known R) (q : Measurable v) (s : ℝ) (Z : Finset Key) (n : ℕ) :
    (∫⁻ ω, clip Z n (total (priced v R)) ω ∂law s) = weight (weighted s v) (trim Z n R) := by
  rw [← (a.trimmed Z n).integral q]
  apply lintegral_congr
  intro ω
  by_cases y : short Z n ω <;> simp [clip,total,priced,trim,y]

def Retained (Z : Finset Key) (v : Score) (R : Event) :=
  ∀ u ∈ Z, ∀ ω, Distinct ω → 6 ≤ sizeAt ω u → ∀ z, ω ∈ R z →
    ∃ π ∈ optionsFor (sizeAt ω u) 6, v ω ≤ v (reduce ω u 6 π) ∧
      reduce ω u 6 π ∈ R (transform u π z)

theorem Retained.bound (hs : 0 < s) (q : Measurable v) (a : Known R)
    (e : Retained Z v R) (b : 6 < n) :
    weight (weighted s v) R ≤ (1 + price s n 6)^Z.card * weight (weighted s v) (trim Z n R) := by
  rw [← a.integral q,← a.clipped q]
  refine truncate hs b (a.cost q) ?_
  intro u t ω z w h
  unfold priced at w ⊢
  split at w
  next l =>
    obtain ⟨π,p,d,r⟩ := e _ t _ l.1 (b.le.trans h) _ l.2
    exact ⟨π,p,by rw [ite_eq_left l,ite_eq_left (And.intro (distinct l.1 u π 6) r)];exact d⟩
  contradiction

theorem weight_le (μ : Measure Sample) (e : ∀ z, R z ⊆ S z) :
    weight μ R ≤ weight μ S := tsum_le_tsum fun z => measure_mono (e z)

theorem weight_add (μ : Measure Sample) (R S : Event) :
    weight μ (fun z => R z ∪ S z) ≤ weight μ R + weight μ S :=
  (tsum_le_tsum fun _ => measure_union_le _ _).trans (tsum_add).le

theorem weight_cover {ι : Type*} [Countable ι] (μ : Measure Sample) (X : ι → Event)
    (r : ∀ z, R z ⊆ ⋃ i, X i z) :
    weight μ R ≤ ∑' i, weight μ (X i) := by
  rw [show (∑' i, weight μ (X i)) = ∑' z, ∑' i, μ (X i z) from tsum_comm]
  exact tsum_le_tsum fun z => (measure_mono (r z)).trans (measure_iUnion_le ..)

theorem weight_sum {ι : Type*} [Countable ι] (ν : ι → Measure Sample) (a : Known R) :
    weight (Measure.sum ν) R = ∑' i, weight (ν i) R := by
  unfold weight
  simp_rw [Measure.sum_apply _ (a _)]
  rw [tsum_comm]

theorem weight_pay {X Y : Type*} [Countable X] [Countable Y] (μ : Measure Sample)
    (S E : X → Event) (T : Y → Event) (b c : ℝ≥0∞)
    (e : ∀ z, R z ⊆ ⋃ i, S i z)
    (i : ∀ x, weight μ (S x) ≤ b * weight μ (E x))
    (j : (∑' x, weight μ (E x)) ≤ c * ∑' y, weight μ (T y)) :
    weight μ R ≤ b * c * ∑' y, weight μ (T y) := by
  refine ((weight_cover μ S e).trans (tsum_le_tsum i)).trans ?_
  rw [ENNReal.tsum_mul_left,mul_assoc]
  exact mul_le_mul_of_nonneg_left j bot_le

end KeyEdit
end Renewal
end Account
end Room
end Trace
end Toth
