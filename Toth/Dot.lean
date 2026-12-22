module

public import Toth.Fields

/-! Score relative to a common origin and the control by fourth displacement moments. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {s t : ℝ}

def dot (s : ℝ) (x : Site) (w : World) :=
  field s false false x w * field s true false x w +
  field s false true x w * field s true true x w

theorem measurable_field (s : ℝ) (p d : Bool) (x : Site) : Measurable (field s p d x) :=
  (measurable_z s x).mul ((measurable_of_countable (co d)).comp (measurable_endpt s p x))

theorem measurable_dot (s : ℝ) (x : Site) : Measurable (dot s x) :=
  ((measurable_field _ _ _ _).mul (measurable_field _ _ _ _)).add
    ((measurable_field _ _ _ _).mul (measurable_field _ _ _ _))

def offset (s : ℝ) (d : Bool) (x : Site) (w : World) :=
  co d x * (field s false d x w + field s true d x w) - (co d x)^2 * z s x w

theorem offset_mean (hs : 0 < s) (ht : 1 ≤ t) (d : Bool) (x : Site) :
    Integrable (offset s d x) (joint s t) ∧
    ∫ w, offset s d x w ∂joint s t = (co d x)^2 * density s t := by
  have h (p : Bool) := (field_mem hs ht p d x).integrable (by norm_num)
  have a : Integrable (fun w => field s false d x w + field s true d x w) (joint s t) :=
    (h false).add (h true)
  have b := (z_mem s t x).integrable (by norm_num)
  refine ⟨(a.const_mul _).sub (b.const_mul _),?_⟩
  unfold offset
  rw [integral_sub (a.const_mul _) (b.const_mul _),integral_const_mul,integral_const_mul,
    integral_add (h false) (h true),field_mean hs ht,field_mean hs ht,z_mean hs]
  ring

theorem dot_shift (hs : 0 < s) (ht : 1 ≤ t) (x : Site) :
    ∀ᵐ w ∂joint s t, dot s x w = score s 0 (translate x w) +
      offset s false x w + offset s true x w := by
  have he (d : Bool) : ∀ᵐ w ∂joint s t, field s false d x w * field s true d x w =
      co d (endpt s false 0 (translate x w)) * co d (endpt s true 0 (translate x w)) +
      offset s d x w := by
    filter_upwards [field_ae hs ht false d x,field_ae hs ht true d x] with w a b
    rw [show co d (endpt s false 0 (translate x w)) = _ from eq_sub_of_add_eq a.symm,
      show co d (endpt s true 0 (translate x w)) = _ from eq_sub_of_add_eq b.symm]
    unfold offset field z
    split <;> ring
  filter_upwards [he false,he true] with w a b
  rw [dot,a,b,score,co_inner]
  simp only [endpt,↓reduceIte,Bool.false_eq_true]
  ring

theorem dot_mean (hs : 0 < s) (ht : 1 ≤ t) (x : Site) :
    ∫ w, dot s x w ∂joint s t =
      -(1-t⁻¹)*t^2*deriv (diffusion s) t / 2 + density s t * sqDist 0 x := by
  obtain ⟨ha,e⟩ := score_deriv hs ht
  obtain ⟨hb,f⟩ := offset_mean hs ht false x
  obtain ⟨hc,g⟩ := offset_mean hs ht true x
  have hi : Integrable (fun w => score s 0 (translate x w)) (joint s t) :=
    (measure_translate s t x).integrable_comp_of_integrable ha
  have h : Integrable (fun w => score s 0 (translate x w) + offset s false x w) (joint s t) :=
    hi.add hb
  rw [integral_congr_ae (dot_shift hs ht x),integral_add h hc,integral_add hi hb,
    integral_translate s t x ha,e,f,g]
  simp [co,sqDist]
  ring

theorem norm_co (x : Site) : sqDist 0 x = (co false x)^2+(co true x)^2 := by simp [co,sqDist]

theorem dot_square (hs : 0 < s) (t : ℝ) (x : Site) :
    ∀ᵐ w ∂joint s t, dot s x w ^ 2 ≤ 4 *
      (sqDist 0 (previous s false 0 (translate x w)) ^ 2 +
       sqDist 0 (forward s false 0 (translate x w)) ^ 2 + 2 * sqDist 0 x ^ 2) := by
  filter_upwards [endpt_shift hs t false x,endpt_shift hs t true x] with w a b
  let u := previous s false 0 (translate x w)
  let v := forward s false 0 (translate x w)
  have le (d : Bool) :
      |field s false d x w * field s true d x w| ≤ co d u ^ 2 + co d v ^ 2 + 2 * co d x ^ 2 := by
    unfold field
    rw [a,b,co_add,co_add]
    unfold z
    split
    · change |1 * (co d u + co d x) * (1 * (co d v + co d x))| ≤ _
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (co d u - co d x),sq_nonneg (co d v - co d x),
        sq_nonneg (co d u + co d v + 2 * co d x),sq_nonneg (co d u - co d v)]
    simp only [zero_mul,abs_zero]
    positivity
  have h : |dot s x w| ≤ sqDist 0 u + sqDist 0 v + 2 * sqDist 0 x := by
    rw [norm_co u,norm_co v,norm_co x,dot]
    exact (abs_add_le _ _).trans (by linarith [le false,le true])
  apply (sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2).trans
  change _ ≤ 4 * (sqDist 0 u ^ 2 + sqDist 0 v ^ 2 + 2 * sqDist 0 x ^ 2)
  nlinarith [sq_nonneg (sqDist 0 u-sqDist 0 v),sq_nonneg (sqDist 0 u-sqDist 0 x),
    sq_nonneg (sqDist 0 v-sqDist 0 x)]


def scale4 (s t : ℝ) := t * fourth s t

theorem scale4_eq (s : ℝ) (ht : 1 ≤ t) : scale4 s t = t + Real.sqrt (moment s 2 t) := by
  rw [scale4,fourth,mul_add,mul_one,mul_div_cancel₀ _ (zero_lt_one.trans_le ht).ne']

theorem scale4_ge (s : ℝ) (ht : 1 ≤ t) : t ≤ scale4 s t := by
  rw [scale4_eq s ht]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem scale4_pos (s : ℝ) (ht : 1 ≤ t) : 0 < scale4 s t :=
  (zero_lt_one.trans_le ht).trans_le (scale4_ge s ht)

theorem moment_scale (s : ℝ) (ht : 1 ≤ t) : moment s 2 t ≤ scale4 s t ^ 2 := by
  rw [scale4_eq s ht]
  exact (Real.sq_sqrt (moment_nonneg s 2 ht)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left (zero_le_one.trans ht)) _)

theorem dot_bound (hs : 0 < s) (ht : 1 ≤ t) (x : Site) (hx : sqDist 0 x ≤ t) :
    MemLp (dot s x) 2 (joint s t) ∧
    ∫ w, dot s x w ^ 2 ∂joint s t ≤ (4 * scale4 s t)^2 := by
  let a := fun w => sqDist 0 (previous s false 0 (translate x w))^2
  let b := fun w => sqDist 0 (forward s false 0 (translate x w))^2
  let c := fun _ : World => 2 * sqDist 0 x^2
  let u := fun w => 4 * (a w + b w + c w)
  obtain ⟨h₁,e₁⟩ := past_moment hs ht false (k := 2) (by decide)
  obtain ⟨h₂,e₂⟩ := point_moment hs ht false (k := 2) (by decide)
  have ha : Integrable a (joint s t) := (measure_translate s t x).integrable_comp_of_integrable h₁
  have hb : Integrable b (joint s t) := (measure_translate s t x).integrable_comp_of_integrable h₂
  have hc : Integrable c (joint s t) := integrable_const _
  have ab : Integrable (fun w => a w + b w) (joint s t) := ha.add hb
  have hu : Integrable u (joint s t) := (ab.add hc).const_mul _
  have hz : Integrable (fun w => dot s x w ^ 2) (joint s t) := by
    refine hu.mono' ((measurable_dot s x).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [dot_square hs t x] with w h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h
  refine ⟨(memLp_two_iff_integrable_sq (measurable_dot s x).aestronglyMeasurable).mpr hz,
    (integral_mono_ae hz hu (dot_square hs t x)).trans ?_⟩
  have e : prob t false * moment s 2 t ≤ scale4 s t ^ 2 :=
    (mul_le_of_le_one_left (moment_nonneg s 2 ht) (sub_le_self _
      (inv_nonneg.mpr (zero_le_one.trans ht)))).trans (moment_scale s ht)
  have xx := pow_le_pow_left₀ (sqDist_nonneg 0 x) (hx.trans (scale4_ge s ht)) 2
  unfold u
  rw [integral_const_mul,integral_add ab hc,integral_add ha hb,
    show ∫ w, a w ∂joint s t = _ from (integral_translate s t x h₁).trans e₁,
    show ∫ w, b w ∂joint s t = _ from (integral_translate s t x h₂).trans e₂]
  simp [c]
  linarith

end Marks
end Toth
