module

public import Toth.ReaderLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Concentration and moments for counts of successful readers, including limits on the plane. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


open Real Readers

structure Concentrated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) : Prop where
  meas : Measurable Y
  nonneg : ∀ w, 0 ≤ Y w
  finite : Integrable Y μ
  exp_finite : ∀ z : ℝ, Integrable (fun w => exp (z * Y w)) μ
  second : (∫ w, Y w ^ 2 ∂μ) ≤ (∫ w, Y w ∂μ)^2 + 16 * (∫ w, Y w ∂μ)
  mgf : ∀ z : ℝ, (∫ w, exp (z * Y w) ∂μ) ≤ exp ((exp (16*z) - 1) * (∫ w, Y w ∂μ) / 16)

namespace Concentrated

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ}

theorem binary {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    (p : G → Law Bool) (b : Ω → G → Bool) (hm : Measurable b)
    (he : ∀ Z : (G → Bool) → ℝ, ∫ w, Z (b w) ∂μ = (joint p).E Z)
    {T : I → (G → Bool) → Finset G} {X : I → (G → Bool) → ℝ}
    (hr : ∀ i, Reads (T i) (X i)) (ht : ReadTwo T) (hb : Binary X) :
    Concentrated μ (fun w => Readers.count X (b w)) := by
  have hi (Z : (G → Bool) → ℝ) : Integrable (fun w => Z (b w)) μ := by
    have hm' := (Measurable.of_discrete (f := Z)).comp hm
    obtain ⟨C,hC⟩ := (Set.finite_range (fun x => ‖Z x‖)).bddAbove
    exact (integrable_const C).mono' hm'.aestronglyMeasurable
      (ae_of_all _ fun w => hC (mem_range_self _))
  refine ⟨(Measurable.of_discrete (f := Readers.count X)).comp hm,fun w =>
    Finset.sum_nonneg fun i _ => ?_,hi _,fun z => hi (fun x => exp (z * Readers.count X x)),?_,?_⟩
  · rcases hb i (b w) with e|e <;> simp [e]
  · rw [he (fun x => Readers.count X x ^ 2),he (Readers.count X),add_comm,← sub_le_iff_le_add]
    have h := variance_sum p hr ht
    apply h.trans
    change 16 * (∑ i, variance (joint p) (X i)) ≤ 16 * (joint p).E (fun x => ∑ i, X i x)
    rw [Law.sum _ _ X]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
    have eq : (fun x => X i x ^ 2) = X i := by
      funext x
      rcases hb i x with e|e <;> simp [e]
    rw [Readers.variance,eq]
    exact sub_le_self _ (sq_nonneg _)
  intro z
  rw [he (fun x => exp (z * Readers.count X x)),he (Readers.count X),
    ← log_le_iff_le_exp ((joint p).pos fun _ => exp_pos _),le_div_iff₀ (by norm_num),mul_comm]
  have h := binary_log p hr ht hb (16*z)
  rwa [show 16*z/16 = z by ring] at h

omit [IsProbabilityMeasure μ] in
theorem exp_dom {Z : Ω → ℝ} (hm : Measurable Y) (hn : ∀ w, 0 ≤ Y w)
    (h : ∀ w, Y w ≤ Z w) (hz : ∀ a : ℝ, Integrable (fun w => exp (a * Z w)) μ)
    (a : ℝ) : Integrable (fun w => exp (a * Y w)) μ := by
  refine (hz |a|).mono' (measurable_const.mul hm).exp.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [norm_eq_abs,abs_exp,exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hn w)).trans
    (mul_le_mul_of_nonneg_left (h w) (abs_nonneg _))

theorem pow_dom {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (k : ℕ) :
    ‖x^k‖ ≤ k.factorial * exp (1*y) := by
  rw [norm_eq_abs,abs_of_nonneg (pow_nonneg hx _),one_mul,mul_comm]
  have hp : 0 < (k.factorial : ℝ) := by positivity
  exact (div_le_iff₀ hp).mp ((pow_div_factorial_le_exp x hx k).trans (exp_le_exp.mpr h))

omit [IsProbabilityMeasure μ] in
theorem limit {W : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hm : Measurable Y) (hn : ∀ w, 0 ≤ Y w)
    (h : ∀ w, Y w ≤ Z w) (hz : ∀ a : ℝ, Integrable (fun w => exp (a * Z w)) μ)
    (hb : ∀ n w, W n w ≤ Z w) (hw : ∀ n, Concentrated μ (W n))
    (he : ∀ᵐ w ∂μ, Tendsto (fun n => W n w) atTop (𝓝 (Y w))) : Concentrated μ Y := by
  have hp (k : ℕ) : Tendsto (fun n => ∫ w, W n w^k ∂μ) atTop (𝓝 (∫ w, Y w^k ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      ((hw n).meas.pow_const k).aestronglyMeasurable) ((hz 1).const_mul (k.factorial:ℝ))
      (fun n => ae_of_all _ fun w => pow_dom ((hw n).nonneg w) (hb n w) k) ?_
    exact he.mono fun w e => e.pow k
  have h1 : Tendsto (fun n => ∫ w, W n w ∂μ) atTop (𝓝 (∫ w, Y w ∂μ)) := by simpa using hp 1
  have hi : Integrable Y μ := by
    apply (hz 1).mono' hm.aestronglyMeasurable
    refine ae_of_all _ fun w => ?_
    rw [norm_of_nonneg (hn w),one_mul]
    exact (h w).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine ⟨hm,hn,hi,exp_dom hm hn h hz,
    le_of_tendsto_of_tendsto (hp 2) ((h1.pow 2).add (h1.const_mul 16))
      (Eventually.of_forall fun n => (hw n).second),fun z => ?_⟩
  have hl : Tendsto (fun n => ∫ w, exp (z * W n w) ∂μ) atTop (𝓝 (∫ w, exp (z * Y w) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      ((hw n).exp_finite z).aestronglyMeasurable) (hz |z|) (fun n => ae_of_all _ fun w => ?_) ?_
    · rw [norm_eq_abs,abs_exp,exp_le_exp]
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) ((hw n).nonneg w)).trans
        (mul_le_mul_of_nonneg_left (hb n w) (abs_nonneg _))
    exact he.mono fun w e => (e.const_mul z).rexp
  exact le_of_tendsto_of_tendsto hl (((h1.const_mul (exp (16*z)-1)).div_const 16).rexp)
    (Eventually.of_forall fun n => (hw n).mgf z)



section Estimates
omit [IsProbabilityMeasure μ]

variable (h : Concentrated μ Y)
include h

theorem mean_nonneg : 0 ≤ ∫ w, Y w ∂μ := integral_nonneg h.nonneg

theorem pow_finite (k : ℕ) : Integrable (fun w => Y w ^ k) μ :=
  ((h.exp_finite 1).const_mul (k.factorial:ℝ)).mono'
    (h.meas.pow_const _).aestronglyMeasurable (ae_of_all _ fun w => pow_dom (h.nonneg w) le_rfl k)

variable [IsFiniteMeasure μ]

theorem prob_event {E : Set Ω} (z t : ℝ) (ha : ∀ x ∈ E, z * t ≤ z * Y x) :
    μ.real E ≤ exp ((exp (16*z) - 1) * (∫ w, Y w ∂μ) / 16 - z*t) := by
  rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans _ (h.mgf z)
  apply le_trans _ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => (exp_pos _).le) (h.exp_finite z) (exp (z*t)))
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => exp_le_exp.mpr (ha x hx))
    (measure_ne_top _ _)) (exp_pos _).le

theorem lower {r : ℝ} (hr : r ≤ ∫ w, Y w ∂μ) :
    μ.real {w | Y w ≤ r/4} ≤ exp (-r/64) := by
  have h1 : exp (16 * (-1/16)) ≤ 1/2 := by
    rw [show (16:ℝ) * (-1/16) = -1 by norm_num,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  apply (h.prob_event (-1/16) (r/4) (fun _ h => mul_le_mul_of_nonpos_left h (by norm_num))).trans
  apply exp_le_exp.mpr
  linarith only [hr,mul_le_mul_of_nonneg_right h1 h.mean_nonneg]

theorem upper {r : ℝ} (hr : 4 * (∫ w, Y w ∂μ) ≤ r) :
    μ.real {w | r ≤ Y w} ≤ exp (-r/64) := by
  have h1 : exp (16 * (1/32)) ≤ 2 := by
    refine (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
    norm_num
  apply (h.prob_event (1/32) r (fun _ h => mul_le_mul_of_nonneg_left h (by norm_num))).trans
  apply exp_le_exp.mpr
  linarith only [hr,mul_le_mul_of_nonneg_right h1 h.mean_nonneg]

omit [IsFiniteMeasure μ] in
theorem exp_at {r : ℝ} (hr : 1 ≤ r) (he : (∫ w, Y w ∂μ) ≤ r) :
    (∫ w, exp (1/(32*r) * Y w) ∂μ) ≤ exp 1 := by
  have hp : 0 < r := by linarith
  let z := 16 * (1/(32*r))
  have z0 : 0 ≤ z := by unfold z; positivity
  have hz : z * r = 1/2 := by unfold z; field_simp; norm_num
  have zl : z ≤ 1/2 := by linarith [le_mul_of_one_le_right z0 hr]
  have hez : exp z ≤ 1 + 2*z := by
    refine (exp_bound_div_one_sub_of_interval z0 (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left zl z0]
  apply (h.mgf _).trans
  apply exp_le_exp.mpr
  have h2 := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hez) h.mean_nonneg
  linarith only [h2,mul_le_mul_of_nonneg_left he z0,hz]

omit [IsFiniteMeasure μ] in
theorem pow_le {r : ℝ} (hr : 1 ≤ r) (he : (∫ w, Y w ∂μ) ≤ r) (k : ℕ) :
    (∫ w, Y w ^ k ∂μ) ≤ (k.factorial * 32^k * exp 1) * r^k := by
  have hp : 0 < r := by linarith
  have hk : 0 < (k.factorial:ℝ) := by positivity
  have h1 := h.exp_at hr he
  have b : Integrable (fun w => (k.factorial:ℝ) * (32*r)^k * exp (1/(32*r) * Y w)) μ :=
    (h.exp_finite _).const_mul _
  apply (integral_mono (h.pow_finite k) b (fun w => ?_)).trans
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (k.factorial:ℝ)*(32*r)^k)).trans
      (by rw [mul_pow]; exact le_of_eq (by ring))
  have v := pow_div_factorial_le_exp (1/(32*r)*Y w)
    (mul_nonneg (by positivity) (h.nonneg w)) k
  rw [one_div,inv_mul_eq_div,div_pow,div_le_iff₀ hk,div_le_iff₀ (by positivity)] at v
  rw [one_div,inv_mul_eq_div]
  linarith only [v]

end Estimates


end Concentrated
end Toth
