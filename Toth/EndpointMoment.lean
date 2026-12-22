module

public import Toth.Grouped
public import Toth.EndFourth
public import Toth.Window

/-! Reduction of endpoint fluctuations to the third occupation moment, in infinite volume. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {s t e : ℝ} {F : Finset Site}

theorem endpoint_sum (hs : 0 < s) (ht : 1 ≤ t) (hf : F.Nonempty)
    (hx : ∀ x ∈ F, sqDist 0 x ≤ t) (he : 0 < e) (hc : cubic s t F ≤ e^2)
    (A : Finset Site) (p d : Bool) :
    ∑ a ∈ A, ∫ w, subtotal s F p d a w ^ 2 ∂joint s t ≤ 9 * e * scale4 s t := by
  let H := scale4 s t
  have hH : 0 < H := scale4_pos s ht
  let r := fun x w => field s p d x w ^ 4
  have m (x : Site) (k : x ∈ F) : Integrable (r x) (joint s t) :=
    (fourth_field hs ht p d x (hx x k)).1
  have mr : ∫ w, avg F r w ∂joint s t ≤ (4*H)^2 := by
    rw [avg_integral m]
    exact Finset.expect_le hf fun x h => (fourth_field hs ht p d x (hx x h)).2
  have i (a : Site) (_ : a ∈ A) : Integrable (fun w => subtotal s F p d a w ^ 2) (joint s t) :=
    (subtotal_mem hs ht F p d a).integrable_sq
  have j := (avg_integrable (F := F) (fun x _ => portion_integrable s t F x)).const_mul (H^2)
  have k := (avg_integrable m).const_mul (e^2)
  have u := integral_mono_ae ((integrable_finsetSum A i).const_mul (2*H*e)) (j.add k)
    ((proper hs t).mono fun w h => subtotal_square F A p d h H e)
  simp only [Pi.add_apply,integral_const_mul] at u
  rw [integral_finsetSum _ i,integral_add j k,integral_const_mul,integral_const_mul] at u
  have b := add_le_add (mul_le_mul_of_nonneg_left hc (sq_nonneg H))
    (mul_le_mul_of_nonneg_left mr (sq_nonneg e))
  unfold cubic at b
  change _ ≤ 9*e*H
  apply le_of_mul_le_mul_left _ (show 0 < 2*H*e by positivity)
  linarith only [u,b,sq_nonneg (H*e)]

theorem endpoint_variance (hs : 0 < s) (ht : 1 ≤ t) (hf : F.Nonempty)
    (hx : ∀ x ∈ F, sqDist 0 x ≤ t) (he : 0 < e) (hc : cubic s t F ≤ e^2)
    (p d : Bool) :
    Readers.Var (joint s t) (avg F (field s p d)) ≤ 144 * e * scale4 s t := by
  apply le_of_tendsto (subtotal_limit hs ht F p d)
  refine Eventually.of_forall fun n => ?_
  have h := reader_var (X := coordPay F p d) hs ht Set.univ (square n)
    (fun a _ => subtotal_mem hs ht F p d a)
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (endpoint_sum hs ht hf hx he hc (square n) p d)
    (by norm_num : (0:ℝ) ≤ 16)).trans
  exact le_of_eq (by ring)

theorem sq_field_mean (hs : 0 < s) (ht : 1 ≤ t) (F : Finset Site) (p d : Bool) :
    (∫ w, avg F (field s p d) w ∂joint s t)^2 ≤ F.expect (sqDist 0) := by
  rw [avg_integral fun x _ => (field_mem hs ht p d x).integrable (by norm_num)]
  apply (avg_sq _ _).trans
  apply Finset.expect_le_expect
  intro x _
  rw [field_mean hs ht,mul_pow]
  exact (mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (show 0 ≤ density s t from measureReal_nonneg) (density_le s t))).trans (co_sq ..)

theorem endpoint_second (hs : 0 < s) (ht : 1 ≤ t) (hf : F.Nonempty)
    (hx : ∀ x ∈ F, sqDist 0 x ≤ t) (he : 0 < e) (hc : cubic s t F ≤ e^2)
    (hr : F.expect (sqDist 0) ≤ e * scale4 s t) (p d : Bool) :
    ∫ w, avg F (field s p d) w ^ 2 ∂joint s t ≤ 145 * e * scale4 s t := by
  have h := endpoint_variance hs ht hf hx he hc p d
  unfold Readers.Var at h
  linarith only [h,(sq_field_mean hs ht F p d).trans hr]

structure Occupation (s t : ℝ) (F : Finset Site) (e : ℝ) : Prop where
  pos : 0 < e
  points : F.Nonempty
  inside : ∀ x ∈ F, sqDist 0 x ≤ t
  radius : F.expect (sqDist 0) ≤ e * scale4 s t
  frequency : ∫ w, (avg F (z s) w - density s t)^2 ∂joint s t ≤ e^2
  third : cubic s t F ≤ e^2

theorem Occupation.window (a : Occupation s t F e) (hs : 0 < s) (ht : 1 ≤ t)
    {r : ℝ} (hr : 145*e ≤ r)
    (b : |∫ w, deltaMean s F w ∂joint s t| ≤ r * scale4 s t) : Window s t F r := by
  have he := a.pos
  have k : e ≤ r := by linarith
  exact ⟨a.points,a.inside,a.radius.trans (mul_le_mul_of_nonneg_right k (scale4_pos s ht).le),b,
    a.frequency.trans (pow_le_pow_left₀ he.le k _),fun p d =>
      (endpoint_second hs ht a.points a.inside he a.third a.radius p d).trans
        (mul_le_mul_of_nonneg_right hr (scale4_pos s ht).le)⟩

end Marks
end Toth
