module

public import Toth.TwoIntervals

/-! Comparing two subwords, possibly from different slabs, in a full product of Poisson word weights. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Panel

open Real Function

open ENNReal

variable {J E : Type*} {i j : J} {r : J → ℝ} {P Q : (J → List E) → Prop}

def trade (i : J) (x : (J → List E) × List E) :=
  (Function.update x.1 i x.2,x.1 i)

theorem trade_inv (i : J) : Involutive (trade (E := E) i) := by
  rintro ⟨w,u⟩
  simp [trade]

theorem single_sum (F : (J → List E) → ℝ≥0∞) (i : J) :
    ∑' w, F w = ∑' w, if w i = [] then ∑' u, F (Function.update w i u) else 0 := by
  let g (x : (J → List E) × List E) := if x.2 = [] then F x.1 else 0
  have e : (∑' x, g x) = ∑' w, F w := by
    rw [_root_.tsum_prod' ]
    simp [g]
  rw [← e,← (trade_inv i).toPerm.tsum_eq g,_root_.tsum_prod']
  apply tsum_congr
  intro w
  change (∑' u, if w i = [] then F (Function.update w i u) else 0) = _
  split <;> simp_all

def series (r : J → ℝ) (P : (J → List E) → Prop) [Fintype J] :=
  ∑' w, if P w then ∏ i, price (r i) (w i) else 0

variable [Fintype J]

theorem price_at (i : J) (w : J → List E) (u : List E) (r : J → ℝ)
    (h : w i = []) :
    (∏ j, price (r j) (Function.update w i u j)) = price (r i) u * ∏ j, price (r j) (w j) := by
  rw [Fintype.prod_eq_mul_prod_compl i,Fintype.prod_eq_mul_prod_compl i (fun j => price (r j) (w j)),
    Function.update_self,h,show price (r i) ([] : List E) = 1 by simp [price,atom],one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (by simpa using hj)]

theorem series_single (r : J → ℝ) (P : (J → List E) → Prop) (i : J) :
    series r P = ∑' w, if w i = [] then value (r i) (fun u => P (Function.update w i u)) *
      (∏ j, price (r j) (w j)) else 0 := by
  rw [series,single_sum _ i]
  refine tsum_congr fun w => ?_
  split
  · rename_i h
    rw [value,← ENNReal.tsum_mul_right]
    exact tsum_congr fun u => by simp [charge,price_at i w u r h,ite_mul]
  rfl

theorem series_pair (r : J → ℝ) (P : (J → List E) → Prop) (k : i ≠ j) :
    series r P = ∑' w, if w j = [] then
      (if w i = [] then pairValue (r i) (r j)
        (fun u v => P (Function.update (Function.update w i u) j v)) *
      (∏ z, price (r z) (w z)) else 0) else 0 := by
  rw [series_single r P i,single_sum _ j]
  refine tsum_congr fun w => ?_
  split
  · rename_i hj
    simp only [Function.update_of_ne k]
    split
    · rename_i hi
      simp_rw [price_at j w _ r hj]
      rw [pairValue,← ENNReal.tsum_mul_right]
      unfold value
      simp_rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      refine tsum_congr fun u => tsum_congr fun v => ?_
      simp only [charge,Function.update_comm k,ite_mul,mul_ite,zero_mul,mul_zero]
      split <;> [ac_rfl;rfl]
    exact tsum_zero
  rfl


theorem compare_one {C : ℝ≥0∞} (i : J)
    (h : ∀ w : J → List E, value (r i) (fun u => P (Function.update w i u)) ≤
      C * value (r i) (fun u => Q (Function.update w i u))) :
    series r P ≤ C * series r Q := by
  rw [series_single r P i,series_single r Q i,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  split
  · rw [← mul_assoc]
    exact mul_le_mul_left (h w) _
  simp

theorem compare_two {C : ℝ≥0∞} (k : i ≠ j)
    (h : ∀ w : J → List E, pairValue (r i) (r j)
      (fun u v => P (Function.update (Function.update w i u) j v)) ≤
      C * pairValue (r i) (r j) (fun u v => Q (Function.update (Function.update w i u) j v))) :
    series r P ≤ C * series r Q := by
  rw [series_pair r P k,series_pair r Q k,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  split_ifs
  · rw [← mul_assoc]
    exact mul_le_mul_left (h w) _
  all_goals simp


end Panel
end Toth
