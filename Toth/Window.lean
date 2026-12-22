module

public import Toth.Delta

/-! A derivative estimate from four local moment tests. All windows may depend on time. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

open Finset

variable {s t e : ℝ} {F : Finset Site}

/-- The same error e is used at every time in one dyadic band. -/
structure Window (s t : ℝ) (F : Finset Site) (e : ℝ) : Prop where
  points : F.Nonempty
  inside : ∀ x ∈ F, sqDist 0 x ≤ t
  radius : F.expect (sqDist 0) ≤ e * scale4 s t
  exchange : |∫ w, deltaMean s F w ∂joint s t| ≤ e * scale4 s t
  frequency : ∫ w, (avg F (z s) w - density s t)^2 ∂joint s t ≤ e^2
  endpoint : ∀ p d, ∫ w, avg F (field s p d) w ^ 2 ∂joint s t ≤ e * scale4 s t

theorem avg_field_mem (hs : 0 < s) (ht : 1 ≤ t) (p d : Bool) (F : Finset Site) :
    MemLp (avg F (field s p d)) 2 (joint s t) :=
  avg_lp fun x _ => field_mem hs ht p d x

theorem coupled_integrable (hs : 0 < s) (ht : 1 ≤ t) (d : Bool) (F : Finset Site) :
    Integrable (coupled s F d) (joint s t) :=
  (avg_field_mem hs ht false d F).integrable_mul (avg_field_mem hs ht true d F)

theorem Window.coupled_le (h : Window s t F e) (hs : 0 < s) (ht : 1 ≤ t) (he : 0 ≤ e)
    (d : Bool) : |∫ w, coupled s F d w ∂joint s t| ≤ e * scale4 s t := by
  refine (cs_integral (avg_field_mem hs ht false d F) (avg_field_mem hs ht true d F)).trans ?_
  have m := Real.mul_self_sqrt (mul_nonneg he (scale4_pos s ht).le)
  exact (mul_le_mul (Real.sqrt_le_sqrt (h.endpoint false d)) (Real.sqrt_le_sqrt (h.endpoint true d))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans m.le

def fluct (s t : ℝ) (F : Finset Site) (w : World) := avg F (z s) w - density s t

theorem fluct_mem (s t : ℝ) (F : Finset Site) : MemLp (fluct s t F) 2 (joint s t) :=
  (avg_lp (F := F) fun x _ => z_mem s t x).sub (memLp_const _)

theorem Window.dot_mem (h : Window s t F e) (hs : 0 < s) (ht : 1 ≤ t) :
    MemLp (avg F (dot s)) 2 (joint s t) :=
  avg_lp fun x hx => (dot_bound hs ht _ (h.inside x hx)).1

theorem Window.noise (h : Window s t F e) (hs : 0 < s) (ht : 1 ≤ t) (he : 0 ≤ e) :
    |∫ w, fluct s t F w * avg F (dot s) w ∂joint s t| ≤ e*(4*scale4 s t) :=
  cs_le (fluct_mem s t F) (h.dot_mem hs ht) he
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (scale4_pos s ht).le) h.frequency
    (avg_sq_integral h.points (fun x hx => (dot_bound hs ht _ (h.inside x hx)).1)
      fun x hx => (dot_bound hs ht _ (h.inside x hx)).2)

theorem Window.main (h : Window s t F e) (hs : 0 < s) (ht : 1 ≤ t) :
    ∫ w, avg F (dot s) w ∂joint s t = -(1-t⁻¹)*t^2*deriv (diffusion s) t/2 +
      density s t * F.expect (sqDist 0) := by
  rw [avg_integral fun x hx => (dot_bound hs ht _ (h.inside x hx)).1.integrable (by norm_num)]
  simp only [dot_mean hs ht,expect_add_distrib,expect_const h.points,← mul_expect]

theorem Window.balance (h : Window s t F e) (hs : 0 < s) (ht : 1 ≤ t) :
    (∫ w, deltaMean s F w ∂joint s t) / 2 =
    (∫ w, fluct s t F w * avg F (dot s) w ∂joint s t) +
    density s t * (-(1-t⁻¹)*t^2*deriv (diffusion s) t/2 + density s t * F.expect (sqDist 0)) -
    (∫ w, coupled s F false w ∂joint s t) - ∫ w, coupled s F true w ∂joint s t := by
  have hd := h.dot_mem hs ht
  have a : Integrable (fun w => fluct s t F w * avg F (dot s) w) (joint s t) :=
    (fluct_mem s t F).integrable_mul hd
  have b := (hd.integrable (by norm_num)).const_mul (density s t)
  have ab : Integrable (fun w => fluct s t F w * avg F (dot s) w +
      density s t * avg F (dot s) w) (joint s t) := a.add b
  have c := coupled_integrable hs ht false F
  have d := coupled_integrable hs ht true F
  have abc : Integrable (fun w => fluct s t F w * avg F (dot s) w +
      density s t * avg F (dot s) w - coupled s F false w) (joint s t) := ab.sub c
  have eq (w : World) : deltaMean s F w / 2 =
      fluct s t F w * avg F (dot s) w + density s t * avg F (dot s) w -
      coupled s F false w - coupled s F true w := by
    rw [delta_avg,fluct]
    ring
  rw [← integral_div]
  simp only [eq]
  rw [integral_sub abc d,integral_sub ab c,integral_add a b,integral_const_mul,h.main hs ht]

theorem Window.product (h : Window s t F e) (hs : 0 < s) (ht : 1 ≤ t) (he : 0 ≤ e) :
    |density s t * (1-t⁻¹) * t^2 * deriv (diffusion s) t / 2| ≤ 8 * e * scale4 s t := by
  have p : 0 ≤ F.expect (sqDist 0) := expect_nonneg fun _ _ => sqDist_nonneg _ _
  have d : 0 ≤ density s t := measureReal_nonneg
  have up := mul_le_of_le_one_left p (density_le s t)
  have le := (mul_le_of_le_one_left (mul_nonneg d p) (density_le s t)).trans
    (up.trans h.radius)
  have lo := mul_nonneg d (mul_nonneg d p)
  have nn := mul_nonneg he (scale4_pos s ht).le
  obtain ⟨a,b⟩ := abs_le.mp (h.noise hs ht he)
  obtain ⟨c,f⟩ := abs_le.mp (h.coupled_le hs ht he false)
  obtain ⟨g,i⟩ := abs_le.mp (h.coupled_le hs ht he true)
  obtain ⟨j,k⟩ := abs_le.mp h.exchange
  rw [abs_le]
  constructor <;> linarith only [h.balance hs ht,nn,lo,le,a,b,c,f,g,i,j,k]

theorem half_gap (ht : 2 ≤ t) : 1/2 ≤ 1-t⁻¹ := by
  have h := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) ht)
  rw [one_div t] at h
  linarith

theorem Window.derivative (h : Window s t F e) (hs : 0 < s) (ht : 2 ≤ t) (he : 0 ≤ e)
    (hp : 0 < theta s) : |t * deriv (diffusion s) t| ≤ 64 / theta s * e * fourth s t := by
  have ht' : 1 ≤ t := by linarith
  have h₀ : 0 < t := by linarith
  have q := half_gap ht
  have d := density_lower hs ht'
  have l : theta s * (1/2) ≤ density s t := (mul_le_mul_of_nonneg_left q hp.le).trans d
  have hq : 0 ≤ 1-t⁻¹ := by linarith
  have u := mul_le_mul l q (by norm_num) (show 0 ≤ density s t from measureReal_nonneg)
  have eq : density s t * (1-t⁻¹) * t^2 * deriv (diffusion s) t / 2 =
      density s t * (1-t⁻¹) * t * (t * deriv (diffusion s) t) / 2 := by ring
  have m := h.product hs ht' he
  rw [eq,abs_div,abs_mul,abs_of_nonneg
    (mul_nonneg (mul_nonneg (show 0 ≤ density s t from measureReal_nonneg) hq) h₀.le),
    abs_of_pos (by norm_num : (0 : ℝ) < 2),scale4] at m
  have r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u h₀.le)
    (abs_nonneg (t * deriv (diffusion s) t))
  apply le_of_mul_le_mul_left _ h₀
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hp]
  linarith only [m,r]

theorem crude_slope (hs : 0 < s) (ht : 2 ≤ t) :
    |t * deriv (diffusion s) t| ≤ 16 * fourth s t := by
  have ht' : 1 ≤ t := by linarith
  have h₀ : 0 < t := by linarith
  have q := half_gap ht
  obtain ⟨m,a⟩ := dot_bound hs ht' 0 (by simpa [sqDist] using h₀.le)
  have u := cs_le (memLp_const (μ := joint s t) (1 : ℝ)) m zero_le_one
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (scale4_pos s ht').le) (by simp) a
  have eq : -(1-t⁻¹) * t ^ 2 * deriv (diffusion s) t / 2 =
      -((1-t⁻¹)*t*(t * deriv (diffusion s) t)) / 2 := by ring
  simp only [one_mul,dot_mean hs ht',eq,sqDist,Int.cast_zero,Prod.fst_zero,
    Prod.snd_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at u
  rw [abs_div,abs_neg,abs_mul,abs_of_nonneg
    (mul_nonneg (show 0 ≤ 1-t⁻¹ by linarith) h₀.le),
    abs_of_pos (by norm_num : (0 : ℝ) < 2),scale4] at u
  have r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q h₀.le)
    (abs_nonneg (t * deriv (diffusion s) t))
  apply le_of_mul_le_mul_left _ h₀
  linarith only [u,r]

end Marks
end Toth
