module

public import Toth.Moments
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Local uniform differentiation of the stopped series. No exchange of limiting parameters. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

def series (d : ℕ → ℝ) (q : ℝ) := ∑' n, q^n * d n

def seriesSlope (d : ℕ → ℝ) (q : ℝ) := ∑' n : ℕ, (n : ℝ) * q^(n-1) * d n

def PolynomialBound (d : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖d n‖ ≤ ((n : ℝ)+1)^k * C

theorem PolynomialBound.summable {d : ℕ → ℝ} (h : PolynomialBound d)
    {q : ℝ} (hq : ‖q‖ < 1) : Summable (fun n => q^n * d n) := by
  obtain ⟨k, C, _, hd⟩ := h
  have aux := (summable_succ_pow_geom k (q := ‖q‖) (by simpa using hq)).mul_right C
  refine Summable.of_norm_bounded aux (fun n => ?_)
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (hd n) (by positivity : 0 ≤ ‖q‖^n)).trans (by
    exact le_of_eq (by ring))

theorem PolynomialBound.slope_bound {d : ℕ → ℝ} (h : PolynomialBound d)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) r,
      ‖(n : ℝ) * y^(n-1) * d n‖ ≤ u n := by
  obtain ⟨k, C, hc, hd⟩ := h
  have aux := (summable_succ_pow_geom (k+1) (q := r) (by
    rwa [Real.norm_of_nonneg hr.le])).mul_right (C/r)
  refine ⟨_, aux, fun n y hy => ?_⟩
  rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  cases n with
  | zero => simp [div_nonneg hc hr.le]
  | succ n =>
    have hnorm := (mem_ball_zero_iff.mp hy).le
    calc
      _ ≤ ((↑(n+1 : ℕ) : ℝ)+1) * r^n * (((↑(n+1 : ℕ) : ℝ)+1)^k * C) := by
        simp only [Nat.succ_sub_one]
        exact mul_le_mul (mul_le_mul (le_add_of_nonneg_right zero_le_one)
          (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (by positivity) (by positivity))
          (hd _) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [pow_succ _ k, pow_succ r]
        field_simp

theorem PolynomialBound.slope {d : ℕ → ℝ} (h : PolynomialBound d)
    {q : ℝ} (hq : ‖q‖ < 1) : HasDerivAt (series d) (seriesSlope d q) q := by
  obtain ⟨r, hq', hr⟩ := exists_between hq
  obtain ⟨u, hu, bd⟩ := h.slope_bound ((norm_nonneg q).trans_lt hq') hr
  exact hasDerivAt_tsum_of_isPreconnected (g := fun n y => y^n * d n)
    (g' := fun n y => (n : ℝ) * y^(n-1) * d n)
    hu Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected
    (fun n y _ => (hasDerivAt_pow n y).mul_const _) bd (mem_ball_zero_iff.mpr hq')
    (h.summable hq) (mem_ball_zero_iff.mpr hq')

def coeff (s : ℝ) (k i : ℕ) : ℝ := stoppedMoment s k (i+1)

theorem coeff_bound (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 1 ≤ k) :
    PolynomialBound (coeff s k) := by
  refine ⟨2*k, stepMoment s (2*k), stepMoment_nonneg _ _, fun i => ?_⟩
  unfold coeff
  rw [Real.norm_of_nonneg (stoppedMoment_nonneg _ _ _)]
  simpa using stoppedMoment_le s hs k (i+1) hk

theorem geom_param {t : ℝ} (ht : 1 ≤ t) : ‖1 - t⁻¹‖ < 1 := by
  have hi := inv_le_one_of_one_le₀ ht
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hi)]
  exact sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans_le ht))

theorem summable_moment (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 1 ≤ k)
    {t : ℝ} (ht : 1 ≤ t) :
    Summable (fun i : ℕ => t⁻¹ * (1-t⁻¹)^i * stoppedMoment s k (i+1)) := by
  simpa only [coeff, mul_assoc] using
    ((coeff_bound s hs k hk).summable (geom_param ht)).mul_left t⁻¹

theorem moment_as_series (s : ℝ) (k : ℕ) (t : ℝ) :
    moment s k t = t⁻¹ * series (coeff s k) (1-t⁻¹) := by
  simp only [moment, series, coeff, ← tsum_mul_left, mul_assoc]

theorem moment_nonneg (s : ℝ) (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ moment s k t := by
  have hp := zero_lt_one.trans_le ht
  have hq := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)
  exact tsum_nonneg fun _ => mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hq _))
    (stoppedMoment_nonneg _ _ _)

theorem diffusion_formula (s : ℝ) :
    diffusion s = fun t => t⁻¹ ^ 2 * series (coeff s 1) (1-t⁻¹) := by
  funext t
  rw [diffusion, moment_as_series]
  ring

theorem diffusion_slope (s : ℝ) (hs : 0 < s) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (diffusion s)
      (-(2 * t⁻¹ ^ 3) * series (coeff s 1) (1-t⁻¹) +
       t⁻¹ ^ 4 * seriesSlope (coeff s 1) (1-t⁻¹)) t := by
  have ht' := (zero_lt_one.trans_le ht).ne'
  have hi : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / t^2) t :=
    (hasDerivAt_id' t).fun_inv ht'
  have hg := (coeff_bound s hs 1 le_rfl).slope (geom_param ht)
  have hg' := hg.comp t (hi.const_sub 1)
  rw [diffusion_formula]
  convert (hi.pow 2).fun_mul hg' using 1 <;>
    simp only [Pi.pow_apply, Function.comp_apply]
  ring

theorem diffusion_differentiable (s : ℝ) (hs : 0 < s) {t : ℝ} (ht : 1 ≤ t) :
    DifferentiableAt ℝ (diffusion s) t :=
  (diffusion_slope s hs ht).differentiableAt

def peak (s : ℝ) (j : ℕ) : ℝ := sSup (insert (1 : ℝ)
  ((fun t => 1 + diffusion s t) '' Icc 1 (2^j : ℝ)))

theorem peak_envelope (s : ℝ) (hs : 0 < s) : Envelope (diffusion s) (peak s) := by
  have bdd (j : ℕ) : BddAbove (insert (1 : ℝ)
      ((fun t => 1 + diffusion s t) '' Icc 1 (2^j : ℝ))) := by
    apply BddAbove.insert
    apply isCompact_Icc.bddAbove_image
    intro t ht
    exact (continuousAt_const.add (diffusion_differentiable s hs ht.1).continuousAt).continuousWithinAt
  refine ⟨fun j => le_csSup (bdd j) (mem_insert _ _),
    fun j t ht => le_csSup (bdd j) (.inr (mem_image_of_mem _ ht)), ?_⟩
  intro j b hb ht
  refine csSup_le ⟨1, mem_insert _ _⟩ ?_
  rintro _ (rfl | ⟨t, hm, rfl⟩)
  · exact hb
  · exact ht _ hm

end Toth
