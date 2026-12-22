module

public import Toth.Bounds

/-! Variance convergence for dominated arrays of reader outputs. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory Filter Topology Real

namespace Toth
namespace Readers

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y : Ω → ℝ} {f : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem sq_limit (m : ∀ n, Measurable (f n)) (h : MemLp y 2 μ)
    (b : ∀ n, ∀ᵐ w ∂μ, |f n w| ≤ y w)
    (a : ∀ᵐ w ∂μ, ∀ᶠ n in atTop, f n w = x w) :
    Tendsto (fun n => ∫ w, f n w ^ 2 ∂μ) atTop (𝓝 (∫ w, x w ^ 2 ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun w => y w ^ 2)
    (fun n => ((m n).pow_const 2).aestronglyMeasurable) h.integrable_sq ?_ ?_
  · intro n
    filter_upwards [b n] with w hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2
  filter_upwards [a] with w hw
  exact tendsto_const_nhds.congr' (hw.mono fun n hn => by simp only [hn])

theorem Var.limit (m : ∀ n, Measurable (f n)) (h : MemLp y 2 μ)
    (b : ∀ n, ∀ᵐ w ∂μ, |f n w| ≤ y w)
    (a : ∀ᵐ w ∂μ, ∀ᶠ n in atTop, f n w = x w) :
    Tendsto (fun n => Var μ (f n)) atTop (𝓝 (Var μ x)) := by
  have l : Tendsto (fun n => ∫ w, f n w ∂μ) atTop (𝓝 (∫ w, x w ∂μ)) :=
    tendsto_integral_of_dominated_convergence y (fun n => (m n).aestronglyMeasurable)
    (h.integrable (by norm_num)) (fun n => by simpa only [Real.norm_eq_abs] using b n)
    (a.mono fun _ hh => tendsto_const_nhds.congr' (hh.mono fun _ he => he.symm))
  exact (sq_limit m h b a).sub (l.pow 2)

theorem variance_dominated [Fintype I] {X Z : I → Ω → ℝ} {Y : ℕ → I → Ω → ℝ}
    (m : ∀ n i, Measurable (Y n i)) (h : ∀ i, MemLp (Z i) 2 μ)
    (b : ∀ n i, ∀ᵐ w ∂μ, |Y n i w| ≤ Z i w)
    (a : ∀ i, ∀ᵐ w ∂μ, ∀ᶠ n in atTop, Y n i w = X i w)
    (u : ∀ n, Bounds μ (Y n)) :
    Var μ (fun w => ∑ i, X i w) ≤ 16 * ∑ i, ∫ w, X i w ^ 2 ∂μ := by
  have m' (n : ℕ) : Measurable fun w => ∑ i, Y n i w :=
    Finset.measurable_fun_sum _ fun i _ => m n i
  have h' : MemLp (fun w => ∑ i, Z i w) 2 μ :=
    memLp_finsetSum _ fun i _ => h i
  have b' (n : ℕ) : ∀ᵐ w ∂μ, |∑ i, Y n i w| ≤ ∑ i, Z i w := by
    filter_upwards [ae_all_iff.mpr (b n)] with w hw
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => hw i)
  have a' : ∀ᵐ w ∂μ, ∀ᶠ n in atTop, ∑ i, Y n i w = ∑ i, X i w := by
    filter_upwards [ae_all_iff.mpr a] with w hw
    filter_upwards [eventually_all.mpr hw] with n hn
    simp only [hn]
  exact le_of_tendsto_of_tendsto (Var.limit m' h' b' a')
    ((tendsto_finsetSum Finset.univ fun i _ => sq_limit (fun n => m n i) (h i)
        (fun n => b n i) (a i)).const_mul 16)
    (Eventually.of_forall fun n => (u n).second)

end Readers
end Toth
