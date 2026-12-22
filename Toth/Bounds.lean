module

public import Toth.ReaderVariance
public import Toth.Averages

/-! Passing variance and exponential estimates through bounded approximations. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory Filter Topology Real

namespace Toth
namespace Readers

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] {X : I → Ω → ℝ} {Y : ℕ → I → Ω → ℝ}

def Var (μ : Measure Ω) (f : Ω → ℝ) :=
  (∫ w, f w^2 ∂μ) - (∫ w, f w ∂μ)^2

structure Bounds (μ : Measure Ω) (X : I → Ω → ℝ) : Prop where
  second : Var μ (fun w => ∑ i, X i w) ≤ 16 * ∑ i, ∫ w, X i w ^ 2 ∂μ
  exp_sum : ∀ z : ℝ, (∫ w, exp (z * ∑ i, X i w) ∂μ) ≤
    exp ((∫ w, ∑ i, (exp (16 * (z * X i w)) - 1) ∂μ) / 16)

variable {G : Type*} [DecidableEq G] [Fintype G]

omit [IsProbabilityMeasure μ] in
theorem Bounds.input (p : G → Law Bool) (b : Ω → G → Bool)
    (h : ∀ Z : (G → Bool) → ℝ, ∫ w, Z (b w) ∂μ = (joint p).E Z)
    {T : I → (G → Bool) → Finset G} {W : I → (G → Bool) → ℝ}
    (hr : ∀ i, Reads (T i) (W i)) (ht : ReadTwo T) :
    Bounds μ (fun i w => W i (b w)) := by
  constructor
  · unfold Var
    rw [h (fun g => (∑ i, W i g)^2),h (fun g => ∑ i, W i g)]
    apply (variance_sum p hr ht).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    rw [h (fun g => W i g ^ 2)]
    exact sub_le_self _ (sq_nonneg _)
  intro z
  rw [h (fun g => exp (z * ∑ i, W i g)),h (fun g => ∑ i, (exp (16 * (z * W i g)) - 1)),
    ← log_le_iff_le_exp ((joint p).pos fun _ => exp_pos _),le_div_iff₀ (by norm_num)]
  have k := log_exp_sub_one p (fun i => (hr i).post (fun x => z*x)) ht
  simp only [mgfLog,← Finset.mul_sum] at k
  rw [mul_comm]
  exact k

theorem tendsto_test {C : ℝ} (m : ∀ n i, Measurable (Y n i))
    (bound : ∀ n i w, |Y n i w| ≤ C)
    (h : ∀ᵐ w ∂μ, ∀ i, ∀ᶠ n in atTop, Y n i w = X i w)
    {f : (I → ℝ) → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ w, f (fun i => Y n i w) ∂μ) atTop (𝓝 (∫ w, f (fun i => X i w) ∂μ)) := by
  let K : Set (I → ℝ) := Set.Icc (fun _ => -C) (fun _ => C)
  have hc : IsCompact K := isCompact_Icc
  obtain ⟨R,hr⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ => R)
    (fun n => (hf.measurable.comp (Measurable.of_eval fun i => m n i)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun w => hr _
      ⟨fun i => (abs_le.mp (bound n i w)).1,fun i => (abs_le.mp (bound n i w)).2⟩) ?_
  filter_upwards [h] with w hw
  exact tendsto_const_nhds.congr' ((eventually_all.mpr hw).mono fun _ e =>
    congrArg f (funext e).symm)

theorem Bounds.limit {C : ℝ} (m : ∀ n i, Measurable (Y n i))
    (bound : ∀ n i w, |Y n i w| ≤ C)
    (h : ∀ᵐ w ∂μ, ∀ i, ∀ᶠ n in atTop, Y n i w = X i w)
    (a : ∀ n, Bounds μ (Y n)) : Bounds μ X := by
  have p {f : (I → ℝ) → ℝ} (hf : Continuous f) := tendsto_test m bound h hf
  have cl : Continuous (fun x : I → ℝ => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  constructor
  · exact le_of_tendsto_of_tendsto ((p (cl.pow 2)).sub ((p cl).pow 2))
      ((tendsto_finsetSum Finset.univ fun i _ => p ((continuous_apply i).pow 2)).const_mul 16)
      (Eventually.of_forall fun n => (a n).second)
  intro z
  have ce : Continuous (fun x : I → ℝ => ∑ i, (exp (16 * (z * x i)) - 1)) :=
    continuous_finsetSum _ fun i _ =>
      (continuous_const.mul (continuous_const.mul (continuous_apply i))).rexp.sub continuous_const
  exact le_of_tendsto_of_tendsto (p (((continuous_const (y := z)).mul cl).rexp))
    ((p ce).div_const 16).rexp (Eventually.of_forall fun n => (a n).exp_sum z)

end Readers
end Toth
