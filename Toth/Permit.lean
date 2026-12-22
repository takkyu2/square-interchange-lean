module

public import Toth.PerPair
public import Toth.Offers
import Mathlib.Tactic.Linarith

/-! Integrable bounds for contributions of fixed ordered pairs via a weighted reverse law. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit

namespace Cover

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
  {μ : Measure Ω} {ν : Measure U} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {R : Ω → Prop} {X Y : Ω → ℝ} {K G : Ω × U → ℝ≥0∞} {B e δ C ε : ℝ}
  {S : Ω × U → Ω × U}

def amount (ν : Measure U) (K : Ω × U → ℝ≥0∞) (w : Ω) :=
  ∫⁻ v, K (w,v) ∂ν

structure Permit (μ : Measure Ω) (ν : Measure U) (S : Ω × U → Ω × U)
    (K G : Ω × U → ℝ≥0∞) (B δ : ℝ) : Prop where
  image : MeasurePreserving S (μ.prod ν) (μ.prod ν)
  first : Measurable K
  other : Measurable G
  cap : ∀ w, amount ν K w ≤ 1
  back : ∀ w, amount ν G w ≤ ENNReal.ofReal B
  mass : 1 ≤ (∫⁻ z, K z ∂μ.prod ν) + ENNReal.ofReal δ
  pos : 0 ≤ B
  small : 0 ≤ δ

def bill (S : Ω × U → Ω × U) (G : Ω × U → ℝ≥0∞) (Y : Ω → ℝ) (z : Ω × U) :=
  G (S z) * ENNReal.ofReal (Y (S z).1)

theorem amount_meas (h : Measurable K) (ν : Measure U) [SFinite ν] :
    Measurable (amount ν K) := h.lintegral_prod_right'

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Permit.bill_meas (h : Permit μ ν S K G B δ) (m : Measurable Y) :
    Measurable (bill S G Y) :=
  (h.other.comp h.image.measurable).mul
    (m.comp (measurable_fst.comp h.image.measurable)).ennreal_ofReal

omit [IsProbabilityMeasure μ] in
theorem Permit.bound (h : Permit μ ν S K G B δ) (m : Measurable Y)
    (i : Integrable Y μ) (p : ∀ w, 0 ≤ Y w) :
    (∫⁻ w, amount ν (bill S G Y) w ∂μ) ≤ ENNReal.ofReal (B * ∫ w, Y w ∂μ) := by
  let F := fun z : Ω × U => G z * ENNReal.ofReal (Y z.1)
  have mf : Measurable F := h.other.mul (m.comp measurable_fst).ennreal_ofReal
  have k : (∫⁻ w, amount ν (bill S G Y) w ∂μ) = ∫⁻ z, F (S z) ∂μ.prod ν :=
    (lintegral_prod _ (h.bill_meas m).aemeasurable).symm
  rw [k,h.image.lintegral_comp mf,lintegral_prod _ mf.aemeasurable,
    ENNReal.ofReal_mul h.pos,ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ p),
    ← lintegral_const_mul _ m.ennreal_ofReal]
  apply lintegral_mono
  intro w
  change (∫⁻ v, G (w,v) * ENNReal.ofReal (Y w) ∂ν) ≤ _
  rw [lintegral_mul_const (f := fun v => G (w,v)) _ (h.other.comp measurable_prodMk_left)]
  exact mul_le_mul_of_nonneg_right (h.back w) bot_le

theorem Permit.input (h : Permit μ ν S K G B δ) :
    Integrable (fun w => (amount ν K w).toReal) μ ∧
    1 ≤ (∫ w, (amount ν K w).toReal ∂μ) + δ := by
  have p : (∫⁻ w, amount ν K w ∂μ) ≤ 1 :=
    (lintegral_mono h.cap).trans (by simp)
  have e : (∫⁻ w, amount ν K w ∂μ) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top p
  have m := (amount_meas h.first ν).aemeasurable (μ := μ)
  refine ⟨integrable_toReal_of_lintegral_ne_top m e,?_⟩
  have d := h.mass
  rw [lintegral_prod _ h.first.aemeasurable] at d
  have v := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨e,ENNReal.ofReal_ne_top⟩) d
  rw [ENNReal.toReal_one,ENNReal.toReal_add e ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal h.small] at v
  rw [integral_toReal m (ae_lt_top' m e)]
  exact v

omit [IsProbabilityMeasure μ] in
theorem Permit.output (h : Permit μ ν S K G B δ) (m : Measurable Y)
    (i : Integrable Y μ) (p : ∀ w, 0 ≤ Y w) :
    let T := amount ν (bill S G Y)
    (∀ᵐ w ∂μ, T w < ∞) ∧ Integrable (fun w => (T w).toReal) μ ∧
      (∫ w, (T w).toReal ∂μ) ≤ B * (∫ w, Y w ∂μ) := by
  intro T
  have e := h.bound m i p
  have k := ne_top_of_le_ne_top ENNReal.ofReal_ne_top e
  have a := (amount_meas (h.bill_meas m) ν).aemeasurable (μ := μ)
  have f := ae_lt_top' a k
  refine ⟨f,integrable_toReal_of_lintegral_ne_top a k,?_⟩
  rw [integral_toReal a f]
  have z := ENNReal.toReal_mono ENNReal.ofReal_ne_top e
  rwa [ENNReal.toReal_ofReal (mul_nonneg h.pos (integral_nonneg p))] at z


theorem Permit.majorize {u : ℝ} (h : Permit μ ν S K G B δ) (m : Measurable Y) (i : Integrable Y μ)
    (p : ∀ w, 0 ≤ Y w) (l : ∀ w, X w ≤ 1)
    (d : ∀ᵐ z ∂μ.prod ν, R z.1 → K z * ENNReal.ofReal (X z.1) ≤ bill S G Y z)
    (b : δ + B * (∫ w, Y w ∂μ) ≤ u) :
    ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∀ᵐ ω ∂μ, 0 ≤ Z ω ∧ (R ω → X ω ≤ Z ω)) ∧
      (∫ w, Z w ∂μ) ≤ u := by
  obtain ⟨im,u⟩ := h.input
  obtain ⟨f,iv,v⟩ := h.output m i p
  let Z (w) := 1 - (amount ν K w).toReal + (amount ν (bill S G Y) w).toReal
  have iz : Integrable (fun w => 1 - (amount ν K w).toReal) μ :=
    (integrable_const _).sub im
  refine ⟨Z,iz.add iv,?_,?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod d,f] with w hw fw
    have h₁ : (amount ν K w).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (h.cap w)
    refine ⟨add_nonneg (sub_nonneg.mpr h₁) ENNReal.toReal_nonneg,fun a => ?_⟩
    have y : amount ν K w * ENNReal.ofReal (X w) ≤ amount ν (bill S G Y) w := by
      unfold amount
      rw [← lintegral_mul_const (f := fun v => K (w,v)) _ (h.first.comp measurable_prodMk_left)]
      exact lintegral_mono_ae (hw.mono fun z hz => hz a)
    have r := ENNReal.toReal_mono fw.ne y
    rw [ENNReal.toReal_mul] at r
    have h₀ : X w ≤ (ENNReal.ofReal (X w)).toReal := by
      rcases le_total (X w) 0 with z|z
      · exact z.trans ENNReal.toReal_nonneg
      exact (ENNReal.toReal_ofReal z).symm.le
    have t := (mul_le_mul_of_nonneg_left h₀
      (ENNReal.toReal_nonneg (a := amount ν K w))).trans r
    have k := mul_le_mul_of_nonneg_left (l w) (sub_nonneg.mpr h₁)
    unfold Z
    linarith only [k,t]
  unfold Z
  rw [integral_add iz iv,integral_sub (integrable_const _) im,integral_const,probReal_univ,
    one_smul]
  linarith only [u,v,b]

theorem Permit.pays_add (h : Permit μ ν S K G B δ) (m : Measurable Y) (i : Integrable Y μ)
    (p : ∀ w, 0 ≤ Y w) (l : ∀ w, X w ≤ 1) (he : 0 ≤ e)
    (d : ∀ᵐ z ∂μ.prod ν, R z.1 → K z * ENNReal.ofReal (X z.1) ≤
      bill S G (fun w => e + Y w) z)
    (b : δ + B * e ≤ C * ε) (c : B ≤ C) : Pays μ R X Y C ε := by
  have mm : Measurable (fun w => e + Y w) := measurable_const.add m
  have ii : Integrable (fun w => e + Y w) μ := (integrable_const e).add i
  let F := fun w => e + Y w
  have E : (∫ w, F w ∂μ) = e + ∫ w, Y w ∂μ := by
    unfold F
    rw [integral_add (integrable_const e) i,integral_const,probReal_univ,one_smul]
  have g : 0 ≤ ∫ w, Y w ∂μ := integral_nonneg p
  apply h.majorize mm ii (fun w => add_nonneg he (p w)) l d
  rw [show (∫ w, e + Y w ∂μ) = _ from E]
  linarith only [b,mul_le_mul_of_nonneg_right c g]


def skip (U₀ : Set Ω) (K : Ω × U → ℝ≥0∞) (z : Ω × U) :=
  if z.1 ∈ U₀ then 0 else K z

omit [IsProbabilityMeasure μ] in
theorem Permit.skip_bad (h : Permit μ ν S K G B δ) {V : Set Ω}
    (m : MeasurableSet V) (p : μ V ≤ ENNReal.ofReal ε) (he : 0 ≤ ε) :
    Permit μ ν S (skip V K) G B (δ + ε) := by
  have f : Measurable (skip V K) :=
    Measurable.ite (m.preimage measurable_fst) measurable_const h.first
  refine ⟨h.image,f,h.other,?_,h.back,?_,h.pos,add_nonneg h.small he⟩
  · intro w
    exact (lintegral_mono (f := fun v => skip V K (w,v))
      (g := fun v => K (w,v)) (fun _ => by simp only [skip];split <;> simp)).trans (h.cap w)
  have a (w : Ω) : amount ν K w ≤ amount ν (skip V K) w + V.indicator 1 w := by
    by_cases e : w ∈ V
    · apply (h.cap _).trans
      simp [e]
    simp [e,amount,skip]
  apply h.mass.trans
  rw [lintegral_prod _ h.first.aemeasurable,lintegral_prod _ f.aemeasurable,
    ENNReal.ofReal_add h.small he,add_comm (ENNReal.ofReal δ),← add_assoc]
  refine add_le_add ((lintegral_mono a).trans ?_) le_rfl
  rw [lintegral_add_left (amount_meas f ν),lintegral_indicator_one m]
  exact add_le_add le_rfl p

def carry (K : Kernel) (z : JointDraw) := K (z.1.1,z.2)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem carry_meas {K : Kernel} (h : Measurable K) :
    Measurable (carry K) :=
  h.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

theorem Permit.marks {K G : Kernel} {s : ℝ} {J : Finset Edge}
    (h : Permit (law s) (law s) (Refresh.swap J) K G B δ) (t : ℝ) :
    Permit (joint s t) (law s) (fresh J) (carry K) (carry G) B δ := by
  refine ⟨fresh_mp _ _ _,carry_meas h.first,carry_meas h.other,
    fun w => h.cap w.1,fun w => h.back w.1,?_,h.pos,h.small⟩
  exact h.mass.trans (add_le_add (activated_mp s t |>.lintegral_comp h.first).symm.le le_rfl)

end Cover
end Bands
end Marks
end Toth
