module

public import Toth.Delta

/-! Fourth moments around a common origin, with and without masking. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {s t : ℝ}

theorem fourth_end (hs : 0 < s) (ht : 1 ≤ t) (p : Bool) (x : Site)
    (hx : sqDist 0 x ≤ t) :
    Integrable (fun w => sqDist 0 (endpt s p x w)^2) (joint s t) ∧
      ∫ w, sqDist 0 (endpt s p x w)^2 ∂joint s t ≤ (4 * scale4 s t)^2 := by
  have e : Integrable (fun w => sqDist 0 (endpt s p 0 w)^2) (joint s t) ∧
      ∫ w, sqDist 0 (endpt s p 0 w)^2 ∂joint s t = prob t false * moment s 2 t := by
    cases p
    · exact past_moment hs ht false (by decide)
    exact point_moment hs ht false (by decide)
  let a := fun w => sqDist 0 (endpt s p 0 (translate x w))^2
  let b := fun _ : World => sqDist 0 x^2
  let c := fun w => 8 * (a w + b w)
  have ha : Integrable a (joint s t) := (measure_translate s t x).integrable_comp_of_integrable e.1
  have hb : Integrable b (joint s t) := integrable_const _
  have hc : Integrable c (joint s t) := (ha.add hb).const_mul _
  have bound : ∀ᵐ w ∂joint s t, sqDist 0 (endpt s p x w)^2 ≤ c w := by
    filter_upwards [endpt_shift hs t p x] with w h
    rw [h]
    let y := endpt s p 0 (translate x w)
    have le : sqDist 0 (y+x) ≤ 2*(sqDist 0 y + sqDist 0 x) := by
      rw [norm_co,norm_co,norm_co,co_add,co_add]
      nlinarith [sq_nonneg (co false y - co false x),sq_nonneg (co true y - co true x)]
    apply (pow_le_pow_left₀ (sqDist_nonneg ..) le 2).trans
    change _ ≤ 8 * (sqDist 0 y^2+sqDist 0 x^2)
    nlinarith [sq_nonneg (sqDist 0 y-sqDist 0 x)]
  have m := ((measurable_of_countable (sqDist 0)).comp (measurable_endpt s p x)).pow_const (2:ℕ)
  have hi : Integrable (fun w => sqDist 0 (endpt s p x w)^2) (joint s t) :=
    hc.mono' m.aestronglyMeasurable (bound.mono fun _ h => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h)
  refine ⟨hi,(integral_mono_ae hi hc bound).trans ?_⟩
  unfold c
  rw [integral_const_mul,integral_add ha hb,show ∫ w, a w ∂joint s t = _ from
    (integral_translate s t x e.1).trans e.2]
  have l : prob t false * moment s 2 t ≤ scale4 s t ^ 2 :=
    (mul_le_of_le_one_left (moment_nonneg s 2 ht) (sub_le_self _
      (inv_nonneg.mpr (zero_le_one.trans ht)))).trans (moment_scale s ht)
  have xx := pow_le_pow_left₀ (sqDist_nonneg 0 x) (hx.trans (scale4_ge s ht)) 2
  simp [b]
  linarith

theorem fourth_field (hs : 0 < s) (ht : 1 ≤ t) (p d : Bool) (x : Site)
    (hx : sqDist 0 x ≤ t) :
    Integrable (fun w => field s p d x w ^ 4) (joint s t) ∧
      ∫ w, field s p d x w ^ 4 ∂joint s t ≤ (4 * scale4 s t)^2 := by
  obtain ⟨hi,h⟩ := fourth_end hs ht p x hx
  have b (w : World) : field s p d x w ^ 4 ≤ sqDist 0 (endpt s p x w)^2 := by
    unfold field z
    split
    · rw [one_mul,show 4 = 2*2 by decide,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (co_sq ..) _
    simp [sq_nonneg]
  have k : Integrable (fun w => field s p d x w ^ 4) (joint s t) := by
    refine hi.mono' ((measurable_field s p d x).pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ field s p d x w ^ 4)]
    exact b w
  exact ⟨k,(integral_mono k hi b).trans h⟩

theorem delta_meas (s : ℝ) (x y : Site) : Measurable (delta s x y) := by
  have m (a b : Site) : Measurable (pair s a b) :=
    ((measurable_field ..).mul (measurable_field ..)).add
      ((measurable_field ..).mul (measurable_field ..))
  simp_rw [show delta s x y = _ from funext (delta_expand s x y)]
  exact ((((measurable_z ..).mul (measurable_dot ..)).add
    ((measurable_z ..).mul (measurable_dot ..))).sub (m x y)).sub (m y x)

theorem delta_bound (hs : 0 < s) (ht : 1 ≤ t) (x y : Site)
    (hx : sqDist 0 x ≤ t) (hy : sqDist 0 y ≤ t) :
    MemLp (delta s x y) 2 (joint s t) ∧
    ∫ w, delta s x y w ^ 2 ∂joint s t ≤ (16 * scale4 s t)^2 := by
  let u := fun p x w => sqDist 0 (endpt s p x w)^2
  let v := fun w => 4 * (u false x w + u true x w + u false y w + u true y w)
  have e (p : Bool) (x : Site) (h : sqDist 0 x ≤ t) :
      Integrable (u p x) (joint s t) ∧ ∫ w, u p x w ∂joint s t ≤ (4 * scale4 s t)^2 :=
    fourth_end hs ht p x h
  obtain ⟨a,a'⟩ := e false x hx
  obtain ⟨b,b'⟩ := e true x hx
  obtain ⟨c,c'⟩ := e false y hy
  obtain ⟨d,d'⟩ := e true y hy
  have i : Integrable (fun w => u false x w + u true x w) (joint s t) := a.add b
  have j : Integrable (fun w => u false x w + u true x w + u false y w) (joint s t) := i.add c
  have k : Integrable v (joint s t) := (j.add d).const_mul _
  have l : ∀ w, delta s x y w ^ 2 ≤ v w := delta_sq s x y
  have m := mem_sq_mono (delta_meas s x y) k l
  refine ⟨m,(integral_mono m.integrable_sq k l).trans ?_⟩
  unfold v
  rw [integral_const_mul,integral_add j d,integral_add i c,integral_add a b]
  linarith only [a',b',c',d']

end Marks
end Toth
