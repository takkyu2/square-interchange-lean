module

public import Toth.OneGate

/-! Bounding the excess multiplicity by a common exponential moment before summing weighted survey laws. -/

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

open Renewal Renewal.Layout Renewal.KeyEdit Real Filter

namespace Balance

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site}
  {k n a N M m i h : ℕ} {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {μ : I → Measure Sample} {X Y Z : I → Set Sample} {P Q R : I → Event}
  {B : Sample → ℝ} {b c r δ ε κ t : ℝ}

def remainder (b y : ℝ) := 64 * exp (-b/8) * exp (1/32*y)

theorem linear (t : 8*b ≤ r) : r ≤ remainder b r := by
  have d := exp_le_exp.mpr (show r/64 ≤ -b/8 + 1/32*r by linarith)
  rw [exp_add] at d
  unfold remainder
  linarith only [d,add_one_le_exp (r/64)]

theorem excess_cost (v : Concentrated (law s) B) (l : (∫ ω, B ω ∂law s) ≤ b) :
    (∫⁻ ω, ENNReal.ofReal (remainder b (B ω)) ∂law s) ≤ ENNReal.ofReal (64 * exp (-b/16)) := by
  unfold remainder
  have t : exp (16 * (1/32)) ≤ 2 := by
    refine (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
    norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal ((v.exp_finite _).const_mul _)
    (ae_of_all _ fun _ => by positivity),integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left (v.mgf (1/32)) (by positivity : 0 ≤ 64 * exp (-b/8))).trans
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [l,mul_le_mul_of_nonneg_right t v.mean_nonneg])) (by norm_num)

def total (μ : I → Measure Sample) (X : I → Set Sample) := ∑' i, μ i (X i)

def bill (μ : I → Measure Sample) (P : I → Event) := ∑' i, KeyEdit.weight (μ i) (P i)

def Capped (P : Event) (S : Set Sample) (B : Sample → ℝ) :=
  Known P ∧ (∀ z, P z ⊆ S) ∧ ∀ ω, ∃ F : Finset (Point × Point),
    (F.card:ℝ) ≤ B ω ∧ ∀ z, ω ∈ P z → z ∈ F

theorem Capped.linear_bound {P₀ : Event} {S : Set Sample} (p : Capped P₀ S B)
    (ν : Measure Sample) (b : ℝ) :
    KeyEdit.weight ν P₀ ≤ ENNReal.ofReal (8*b) * ν S +
      ∫⁻ ω, ENNReal.ofReal (remainder b (B ω)) ∂ν := by
  have u := measurableSet_toMeasurable ν S
  rw [KeyEdit.weight,Many.sum_eq ν p.1,← measure_toMeasurable S,← lintegral_indicator_const u,
    ← lintegral_add_left (measurable_const.indicator u)]
  refine lintegral_mono fun ω => ?_
  by_cases m : ω ∈ toMeasurable ν S
  · rw [indicator_of_mem m]
    obtain ⟨F,l,t⟩ := p.2.2 ω
    have a := (Many.upper (n := F.card) ⟨F,le_rfl,t⟩).trans
      ((ENNReal.ofReal_natCast _).ge.trans (ENNReal.ofReal_le_ofReal l))
    rcases le_total (B ω) (8*b) with v|v
    · exact (a.trans (ENNReal.ofReal_le_ofReal v)).trans le_self_add
    exact (a.trans (ENNReal.ofReal_le_ofReal (linear v))).trans le_add_self
  have a (z) : ω ∉ P₀ z := fun l => m (subset_toMeasurable _ _ (p.2.1 z l))
  simp [Many.choices,a]

theorem capped_sum (e : Measure.sum μ = law s) (p : ∀ i, Capped (P i) (X i) B)
    (v : Concentrated (law s) B) (l : (∫ ω, B ω ∂law s) ≤ b) :
    bill μ P ≤ ENNReal.ofReal (8*b) * total μ X + ENNReal.ofReal (64 * exp (-b/16)) := by
  refine (tsum_le_tsum fun i => (p i).linear_bound (μ i) b).trans ?_
  rw [tsum_add,ENNReal.tsum_mul_left,← lintegral_sum_measure,e]
  exact add_le_add le_rfl (excess_cost v l)

theorem capped_full (e : Measure.sum μ = law s) (p : ∀ i, Capped (P i) (X i) B)
    (v : Concentrated (law s) B) (l : (∫ ω, B ω ∂law s) ≤ b) :
    bill μ P ≤ ENNReal.ofReal b := by
  have j (i : I) : KeyEdit.weight (μ i) (P i) ≤ ∫⁻ ω, ENNReal.ofReal (B ω) ∂μ i := by
    rw [KeyEdit.weight,Many.sum_eq _ (p i).1]
    refine lintegral_mono fun ω => ?_
    obtain ⟨F,t,g⟩ := (p i).2.2 ω
    exact (Many.upper (n := F.card) ⟨F,le_rfl,g⟩).trans
      ((ENNReal.ofReal_natCast _).ge.trans (ENNReal.ofReal_le_ofReal t))
  refine (tsum_le_tsum j).trans ?_
  rw [← lintegral_sum_measure,e,← ofReal_integral_eq_lintegral_ofReal v.finite (ae_of_all _ v.nonneg)]
  exact ENNReal.ofReal_le_ofReal l

theorem capped_one (e : Measure.sum μ = law s) (p : ∀ i, Capped (P i) (X i) (fun _ => 1)) :
    bill μ P ≤ 1 := by
  have j (i : I) : KeyEdit.weight (μ i) (P i) ≤ μ i univ := by
    have t := Many.cap (n := 1) (s := univ) (μ i) (p i).1 (fun _ => subset_univ _) (fun ω => by
      obtain ⟨F,t,f⟩ := (p i).2.2 ω
      change (F.card:ℝ) ≤ 1 at t
      exact ⟨F,by exact_mod_cast t,f⟩)
    simpa [KeyEdit.weight] using t
  refine (tsum_le_tsum j).trans ?_
  rw [← Measure.sum_apply _ MeasurableSet.univ,e,measure_univ]

theorem total_const [Countable I] (e : Measure.sum μ = law s) (S : Set Sample) :
    total μ (fun _ => S) = law s S := by
  rw [← e,Measure.sum_apply_of_countable];rfl

theorem total_mono (e : ∀ i, X i ⊆ Y i) : total μ X ≤ total μ Y :=
  tsum_le_tsum fun i => measure_mono (e i)

theorem total_le [Countable I] (e : Measure.sum μ = law s) (X : I → Set Sample) : total μ X ≤ 1 := by
  exact (total_mono (Y := fun _ => univ) fun _ => subset_univ _).trans
    ((total_const e _).le.trans prob_le_one)

theorem total_union (μ : I → Measure Sample) (X Y : I → Set Sample) :
    total μ (fun i => X i ∪ Y i) ≤ total μ X + total μ Y :=
  (tsum_le_tsum fun _ => measure_union_le _ _).trans tsum_add.le

theorem total_charge (μ : I → Measure Sample) (h : ℕ)
    (j : ∀ i ω, ω ∈ X i → ω ∉ Y i → ∃ F : Finset (Point × Point), h ≤ F.card ∧
      ∀ z ∈ F, ω ∈ P i z) :
    h * total μ X ≤ h * total μ Y + bill μ P := by
  unfold total bill
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add]
  apply tsum_le_tsum
  intro i
  have a : X i ⊆ Y i ∪ (X i \ Y i) := by intro ω x;tauto
  refine (mul_le_mul_of_nonneg_left ((measure_mono a).trans (measure_union_le ..)) bot_le).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (Many.charge _ fun ω t => j _ ω t.1 t.2)

end Balance
end Tube
end Account
end Room
end Trace
end Toth
