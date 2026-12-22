module

public import Toth.OnePeriod
public import Toth.Profiles
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Growth of displacement moments under iteration of one and the same permutation. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

theorem reroot_integral (s : ℝ) (hs : 0 < s) (n : ℕ) {g : Sample → ℝ}
    (mg : Measurable g) : ∫ ω, g (reroot s n ω) ∂law s = ∫ ω, g ω ∂law s := by
  rw [← integral_map (measure_reroot s hs n).measurable.aemeasurable mg.aestronglyMeasurable,
    (measure_reroot s hs n).map_eq]

theorem walkSize_bound (s : ℝ) (hs : 0 < s) (n : ℕ) :
    ∀ᵐ ω ∂law s, walkSize s n ω ≤
      ∑ i ∈ Finset.range n, walkSize s 1 (reroot s i ω) := by
  induction n with
  | zero => exact ae_of_all _ fun _ => by simp [walkSize, pos, span]
  | succ n ih =>
    filter_upwards [ih, pos_add s hs n] with ω hω he
    have step : walkSize s (n+1) ω ≤ walkSize s n ω + walkSize s 1 (reroot s n ω) := by
      unfold walkSize
      rw [Nat.add_comm n, he, add_comm (pos s 1 _)]
      exact_mod_cast span_add (pos s n ω) (pos s 1 (reroot s n ω))
    rw [Finset.sum_range_succ]
    exact step.trans (add_le_add_left hω _)

theorem power_sum_bound {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ Finset.range n, f i)^k ≤
      (n : ℝ)^(k-1) * ∑ i ∈ Finset.range n, (f i)^k := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow (Finset.range n) f
    (p := k) (by exact_mod_cast hk)
  simpa only [abs_of_nonneg (hf _), Finset.card_range, ← Nat.cast_one (R := ℝ),
    ← Nat.cast_sub hk, Real.rpow_natCast] using h

def stepMoment (s : ℝ) (k : ℕ) : ℝ := ∫ ω, walkSize s 1 ω ^ k ∂law s

theorem stepMoment_nonneg (s : ℝ) (k : ℕ) : 0 ≤ stepMoment s k :=
  integral_nonneg fun ω => pow_nonneg (walkSize_nonneg s _ ω) _

theorem walk_moment (s : ℝ) (hs : 0 < s) (n k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun ω => walkSize s n ω ^ k) (law s) ∧
    ∫ ω, walkSize s n ω ^ k ∂law s ≤ (n : ℝ)^k * stepMoment s k := by
  let f := fun i ω => walkSize s 1 (reroot s i ω) ^ k
  let g := fun ω => (n : ℝ)^(k-1) * ∑ i ∈ Finset.range n, f i ω
  have int (i : ℕ) : Integrable (f i) (law s) :=
    (measure_reroot s hs i).integrable_comp_of_integrable (integrable_step s hs k)
  have gi : Integrable g (law s) :=
    (integrable_finsetSum _ fun i _ => int i).const_mul _
  have le : ∀ᵐ ω ∂law s, walkSize s n ω ^ k ≤ g ω := by
    filter_upwards [walkSize_bound s hs n] with ω hω
    exact (pow_le_pow_left₀ (walkSize_nonneg _ _ _) hω k).trans
      (power_sum_bound hk n _ fun _ => walkSize_nonneg _ _ _)
  have nn (ω : Sample) := pow_nonneg (walkSize_nonneg s n ω) k
  have mi : Integrable (fun ω => walkSize s n ω ^ k) (law s) := by
    refine gi.mono' ((measurable_walkSize s n).pow_const k).aestronglyMeasurable ?_
    filter_upwards [le] with ω hω
    rwa [Real.norm_of_nonneg (nn _)]
  refine ⟨mi, (integral_mono_ae mi gi le).trans ?_⟩
  have ei (i : ℕ) : ∫ ω, f i ω ∂law s = stepMoment s k :=
    reroot_integral s hs i ((measurable_walkSize s 1).pow_const k)
  unfold g
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => int i)]
  simp only [ei, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]

theorem sqDist_nonneg (x y : Site) : 0 ≤ sqDist x y := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem sqDist_le_span (x : Site) : sqDist 0 x ≤ (span 0 x : ℝ)^2 := by
  have h (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simp [sqDist, span, h]
  nlinarith [sq_abs (x.1 : ℝ), sq_abs (x.2 : ℝ),
    mul_nonneg (abs_nonneg (x.1 : ℝ)) (abs_nonneg (x.2 : ℝ))]

def stopped (s : ℝ) (k n : ℕ) (ω : Sample) : ℝ :=
  if Long (plane s ω) 0 n then sqDist 0 (pos s n ω) ^ k else 0

theorem measurable_stopped (s : ℝ) (k n : ℕ) : Measurable (stopped s k n) :=
  Measurable.ite (measurable_long (measurable_plane s) _ _)
    ((measurable_of_countable fun x => sqDist 0 x ^ k).comp (measurable_pos s n)) measurable_const

theorem stopped_nonneg (s : ℝ) (k n : ℕ) (ω : Sample) : 0 ≤ stopped s k n ω :=
  ite_nonneg (pow_nonneg (sqDist_nonneg _ _) _) le_rfl

theorem stopped_le (s : ℝ) (k n : ℕ) (ω : Sample) :
    stopped s k n ω ≤ walkSize s n ω ^ (2*k) := by
  unfold stopped
  split
  · rw [pow_mul]
    exact pow_le_pow_left₀ (sqDist_nonneg _ _) (sqDist_le_span _) _
  · exact pow_nonneg (walkSize_nonneg _ _ _) _

theorem integrable_stopped (s : ℝ) (hs : 0 < s) (k n : ℕ) (hk : 1 ≤ k) :
    Integrable (stopped s k n) (law s) := by
  refine (walk_moment s hs n (2*k) (by omega)).1.mono'
    (measurable_stopped s k n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (stopped_nonneg _ _ _ _)]
  exact stopped_le _ _ _ _

theorem stoppedMoment_nonneg (s : ℝ) (k n : ℕ) : 0 ≤ stoppedMoment s k n :=
  integral_nonneg (stopped_nonneg s k n)

theorem stoppedMoment_le (s : ℝ) (hs : 0 < s) (k n : ℕ) (hk : 1 ≤ k) :
    stoppedMoment s k n ≤ (n : ℝ)^(2*k) * stepMoment s (2*k) := by
  obtain ⟨hi, hb⟩ := walk_moment s hs n (2*k) (by omega)
  exact (integral_mono (integrable_stopped s hs k n hk) hi (stopped_le _ _ _)).trans hb

end Toth
