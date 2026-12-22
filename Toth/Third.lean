module

public import Toth.Concentrated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! From the exponential inequality at a fixed threshold to a comparison of third moments. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


open Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {a c D C : ℝ}

theorem Concentrated.upper64 (h : Concentrated μ Y) (ha : 0 < a)
    (he : (∫ w, Y w ∂μ) ≤ a) : μ.real {w | 64 ≤ Y w} ≤ exp 1 * a^4 := by
  by_cases h1 : 1 ≤ a
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le
      (one_le_exp (by norm_num)) (one_le_pow₀ h1))
  let z := -(log a)/16
  have hz : 0 ≤ z := div_nonneg (neg_nonneg.mpr (log_nonpos ha.le (le_of_not_ge h1))) (by norm_num)
  have e : exp (16*z) = a⁻¹ := by
    rw [show 16*z = -log a by unfold z; ring,exp_neg,exp_log ha]
  have b : (a⁻¹ - 1) * a ≤ 1 := by rw [sub_mul,inv_mul_cancel₀ ha.ne',one_mul]; linarith
  have l : 0 ≤ exp (16*z)-1 := sub_nonneg.mpr (one_le_exp (by positivity))
  have k := mul_le_mul_of_nonneg_left he l
  rw [e] at k
  refine (h.prob_event z 64 (fun _ hw => mul_le_mul_of_nonneg_left hw hz)).trans ?_
  have eq : a^4 = exp (4 * log a) := by
    simpa [exp_log ha] using (exp_nat_mul (log a) 4).symm
  rw [e,eq,← exp_add,exp_le_exp]
  norm_num
  unfold z
  linarith only [k,b]

namespace Third

def bad (X Y : Ω → ℝ) (D r : ℝ) := {w | r ≤ Y w ∧ X w < D*r}

def price (X Y : Ω → ℝ) (D c : ℝ) (i : ℕ) (w : Ω) :=
  (bad X Y D (2^i*c)).indicator (fun _ => (2*(2^i*c))^3) w

omit [MeasurableSpace Ω] in
theorem split_cube (hD : 0 < D) (hc : 0 < c) {w : Ω} (hx : 0 ≤ X w)
    {n : ℕ} (hy : Y w ≤ 2^n*c) :
    Y w ^ 3 ≤ (2/D)^3 * X w^3 + c^3 + ∑ i ∈ Finset.range n, price X Y D c i w := by
  induction n with
  | zero =>
    simp only [pow_zero,one_mul] at hy
    rw [Finset.range_zero,Finset.sum_empty,add_zero]
    have h : Y w ^ 3 ≤ c^3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone hy
    exact h.trans (le_add_of_nonneg_left (by positivity))
  | succ n ih =>
    have nn (i) : 0 ≤ price X Y D c i w :=
      Set.indicator_nonneg (fun _ _ => by positivity) _
    rw [Finset.sum_range_succ,← add_assoc]
    by_cases hs : Y w ≤ 2^n*c
    · exact (ih hs).trans (le_add_of_nonneg_right (nn _))
    by_cases h : X w < D*(2^n*c)
    · rw [price,Set.indicator_of_mem (show w ∈ bad X Y D (2^n*c) from
        ⟨(lt_of_not_ge hs).le,h⟩)]
      refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (by positivity)
        (Finset.sum_nonneg (fun i _ => nn i))))
      rw [pow_succ',mul_assoc] at hy
      exact (Odd.strictMono_pow (by decide : Odd 3)).monotone hy
    have hxy : Y w ≤ 2/D * X w := by
      refine hy.trans ?_
      rw [pow_succ',mul_assoc,div_mul_eq_mul_div,le_div_iff₀ hD]
      linarith only [le_of_not_gt h]
    have h3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone hxy
    rw [mul_pow] at h3
    linarith only [h3,nn n,Finset.sum_nonneg (s := Finset.range n) fun i _ => nn i,
      pow_nonneg hc.le 3]


theorem costs (hC : 0 ≤ C) (hc : 0 < c) (hx : Measurable X) (hy : Measurable Y)
    (hb : ∀ r, 0 < r → μ.real (bad X Y D r) ≤ C * (c/r)^4) (n : ℕ) :
    Integrable (fun w => ∑ i ∈ Finset.range n, price X Y D c i w) μ ∧
    (∫ w, ∑ i ∈ Finset.range n, price X Y D c i w ∂μ) ≤ 16*C*c^3 := by
  have hm (r) : MeasurableSet (bad X Y D r) :=
    (measurableSet_le measurable_const hy).inter (measurableSet_lt hx measurable_const)
  have hi (i) : Integrable (price X Y D c i) μ := (integrable_const _).indicator (hm _)
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  refine le_trans (b := ∑ i ∈ Finset.range n, (1/2:ℝ)^i * (8*C*c^3))
    (Finset.sum_le_sum fun i _ => ?_) ?_
  · unfold price
    rw [integral_indicator_const _ (hm _),smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hb _ (by positivity)) (by positivity)).trans ?_
    rw [div_pow (1:ℝ),one_pow]
    field_simp
    exact le_of_eq (by ring)
  rw [← Finset.sum_mul]
  have h : (∑ i ∈ Finset.range n, (1/2:ℝ)^i) ≤ 2 := by
    linarith [geom_sum_mul (1/2:ℝ) n,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]
  exact (mul_le_mul_of_nonneg_right h (show 0 ≤ 8*C*c^3 by positivity)).trans
    (le_of_eq (by ring))

theorem compare (hC : 0 ≤ C) (hD : 0 < D) (hc : 0 < c)
    (hx : Measurable X) (hy : Measurable Y) (hn : ∀ w, 0 ≤ X w)
    (hi : Integrable (fun w => X w ^ 3) μ) (hj : Integrable (fun w => Y w ^ 3) μ)
    {B : ℝ} (hu : ∀ w, Y w ≤ B)
    (hb : ∀ r, 0 < r → μ.real (bad X Y D r) ≤ C * (c/r)^4) :
    (∫ w, Y w ^ 3 ∂μ) ≤ (2/D)^3 * (∫ w, X w ^ 3 ∂μ) + (1+16*C)*c^3 := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (B/c) (by norm_num : (1:ℝ) < 2)
  obtain ⟨hj',a⟩ := costs hC hc hx hy hb n
  have g : Integrable (fun w => (2/D)^3*X w^3 + c^3) μ := (hi.const_mul ((2/D)^3)).add (integrable_const (c^3))
  refine le_trans (integral_mono hj (g.add hj') fun w => split_cube hD hc (hn w)
    ((hu w).trans ((div_lt_iff₀ hc).mp h).le)) ?_
  simp only [Pi.add_apply]
  rw [integral_add g hj',integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  linarith only [a]

end Third
end Toth
