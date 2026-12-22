module

public import Toth.MarkSymmetry
public import Toth.Averages

/-! Translation of marked observables and integrability of the two endpoint fields. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {s t : ℝ}

def co (d : Bool) (x : Site) : ℝ := if d then x.2 else x.1

@[simp] theorem co_neg (d : Bool) (x : Site) : co d (-x) = -co d x := by
  cases d <;> simp [co]

@[simp] theorem co_add (d : Bool) (x y : Site) : co d (x+y) = co d x + co d y := by
  cases d <;> simp [co]

@[simp] theorem co_zero (d : Bool) : co d 0 = 0 := by simp [co]

@[simp] theorem co_sub (d : Bool) (x y : Site) : co d (x-y) = co d x - co d y := by
  simp [sub_eq_add_neg]

theorem co_sq (d : Bool) (x : Site) : co d x ^ 2 ≤ sqDist 0 x := by
  cases d <;> simp [co,sqDist] <;> positivity

theorem co_inner (a b : Site) :
    inner 0 a b = co false a * co false b + co true a * co true b := by
  simp [inner,co]

def endpt (s : ℝ) (p : Bool) (x : Site) :=
  if p then forward s false x else previous s false x

@[fun_prop] theorem measurable_endpt (s : ℝ) (p : Bool) (x : Site) :
    Measurable (endpt s p x) := by
  cases p
  · exact measurable_previous ..
  exact measurable_forward ..

theorem endpt_shift (hs : 0 < s) (t : ℝ) (p : Bool) (x : Site) :
    ∀ᵐ w ∂joint s t, endpt s p x w = endpt s p 0 (translate x w) + x := by
  filter_upwards [shift_valid s t hs] with w h
  cases p
  · exact (show forward s false x (flip s w) = forward s false 0 (translate x (flip s w)) + x
      by simpa using (forward_shift (s := s) (w := flip s w) (h x).2 false 0).symm)
  simpa [endpt] using (forward_shift (s := s) (w := w) (h x).1 false 0).symm

theorem z_shift (hs : 0 < s) (t : ℝ) (x : Site) :
    ∀ᵐ w ∂joint s t, z s x w = z s 0 (translate x w) := by
  filter_upwards [endpt_shift hs t false x,endpt_shift hs t true x] with w a b
  have a' : previous s false x w = previous s false 0 (translate x w) + x := a
  have b' : forward s false x w = forward s false 0 (translate x w) + x := b
  have he : active s x w ↔ active s 0 (translate x w) := by simp [active,a',b']
  by_cases k : active s x w
  · exact (ite_eq_left k).trans (ite_eq_left (he.mp k)).symm
  exact (ite_eq_right k).trans (ite_eq_right (mt he.mpr k)).symm

theorem z_square (s : ℝ) (x : Site) (w : World) : z s x w ^ 2 = z s x w := by
  unfold z
  split <;> norm_num

theorem z_mem (s t : ℝ) (x : Site) : MemLp (z s x) 2 (joint s t) := by
  apply MemLp.of_bound (measurable_z s x).aestronglyMeasurable 1
  exact ae_of_all _ fun w => by unfold z; split <;> norm_num

theorem integral_translate (s t : ℝ) (x : Site) {f : World → ℝ}
    (h : Integrable f (joint s t)) :
    ∫ w, f (translate x w) ∂joint s t = ∫ w, f w ∂joint s t := by
  have mp := measure_translate s t x
  conv_rhs =>
    rw [← mp.map_eq,integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact h.1)]

theorem z_mean (hs : 0 < s) (t : ℝ) (x : Site) :
    ∫ w, z s x w ∂joint s t = density s t := by
  rw [integral_congr_ae (z_shift hs t x),
    integral_translate s t x ((z_mem s t _).integrable (by norm_num)),density_eq]

theorem co_mem (hs : 0 < s) (ht : 1 ≤ t) (p d : Bool) :
    MemLp (fun w => co d (endpt s p 0 w)) 2 (joint s t) := by
  have hi : Integrable (fun w => sqDist 0 (endpt s p 0 w)) (joint s t) := by
    cases p
    · simpa only [endpt,Bool.false_eq_true,↓reduceIte,pow_one] using
        (past_moment hs ht false (k := 1) le_rfl).1
    simpa only [endpt,↓reduceIte,pow_one] using (point_moment hs ht false (k := 1) le_rfl).1
  exact mem_sq_mono ((measurable_of_countable (co d)).comp (measurable_endpt _ _ _)) hi
    (fun _ => co_sq _ _)

theorem co_mean (hs : 0 < s) (ht : 1 ≤ t) (p d : Bool) :
    ∫ w, co d (endpt s p 0 w) ∂joint s t = 0 := by
  cases p
  · exact past_centered hs ht false _ (co_neg d)
  exact centered hs ht false _ (co_neg d)

/-- Coordinate of the mark, assigned only to unmarked points in open intervals. -/
def field (s : ℝ) (p d : Bool) (x : Site) (w : World) :=
  z s x w * co d (endpt s p x w)

theorem field_ae (hs : 0 < s) (ht : 1 ≤ t) (p d : Bool) (x : Site) :
    ∀ᵐ w ∂joint s t, field s p d x w =
      co d (endpt s p 0 (translate x w)) + co d x * z s x w := by
  filter_upwards [endpt_shift hs t p x,live_both hs ht x] with w a h
  by_cases e : active s x w
  · simp [field,a,z,e]
  have b : forward s false x w = x := by_contra fun v => e ⟨h.mp v,v⟩
  have c : previous s false x w = x := by_contra fun v => e ⟨v,h.mpr v⟩
  have k : endpt s p x w = x := by unfold endpt; split <;> assumption
  have l : endpt s p 0 (translate x w) = 0 :=
    add_right_cancel (a.symm.trans (k.trans (zero_add x).symm))
  simp [field,z,e,l]

theorem field_mem (hs : 0 < s) (ht : 1 ≤ t) (p d : Bool) (x : Site) :
    MemLp (field s p d x) 2 (joint s t) :=
  (((co_mem hs ht p d).comp_measurePreserving (measure_translate s t x)).add
    ((z_mem s t x).const_mul (co d x))).ae_eq (field_ae hs ht p d x |>.mono fun _ h => h.symm)

theorem field_mean (hs : 0 < s) (ht : 1 ≤ t) (p d : Bool) (x : Site) :
    ∫ w, field s p d x w ∂joint s t = co d x * density s t := by
  have hi := (co_mem hs ht p d).integrable (by norm_num)
  have hj := (z_mem s t x).integrable (by norm_num)
  have a : Integrable (fun w => co d (endpt s p 0 (translate x w))) (joint s t) :=
    (measure_translate s t x).integrable_comp_of_integrable hi
  rw [integral_congr_ae (field_ae hs ht p d x),integral_add a (hj.const_mul _),
    integral_const_mul,z_mean hs,integral_translate s t x hi,co_mean hs ht,zero_add]

end Marks
end Toth
