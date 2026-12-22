module

public import Toth.Cascade
import Mathlib.Tactic.Linarith

/-! The marked-pair comparison reduces the open-window contraction to one local operation. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


variable {s t q C K d η : ℝ} {m n b r L H : ℕ} {g : ℕ → ℝ}

def percentage (s : ℝ) (I : Finset Site) (x : Site) (w : World) :=
  if active s x w then share s I (previous s false x w) w else 0

def second (s : ℝ) (I : Finset Site) := avg I (percentage s I)

theorem percentage_meas (s : ℝ) (I : Finset Site) (x : Site) :
    Measurable (percentage s I x) := by
  have e : percentage s I x = fun w => Real.sqrt (portion s I x w) := by
    funext w
    unfold percentage portion
    split
    · exact (Real.sqrt_sq (share_nonneg ..)).symm
    exact Real.sqrt_zero.symm
  rw [e]
  exact (measurable_portion s I x).sqrt

theorem percentage_sq (s : ℝ) (I : Finset Site) (x : Site) (w : World) :
    percentage s I x w ^ 2 = portion s I x w := by
  unfold percentage portion
  split <;> simp

theorem second_sum (s : ℝ) (I : Finset Site) (w : World) :
    second s I w = ∑ a ∈ roots s I w, share s I a w ^ 2 := by
  have u := shares_sum I (roots s I w) s w (fun a => share s I a w) (fun x => percentage s I x w)
    (fun _ _ h => by simp [percentage,h.1,h.2]) (fun _ h => by simp [percentage,h])
  simp only [← pow_two] at u
  rw [u]
  exact Finset.expect_congr rfl fun x hx =>
    (ite_eq_left (show previous s false x w ∈ roots s I w from
      Finset.mem_image.mpr ⟨x,hx,rfl⟩)).symm

theorem second_sq (s t : ℝ) (n : ℕ) :
    Squared (joint s t) (second s (cell n)) (T s t n) := by
  let I := cell n
  have h (w) : second s I w ^ 2 ≤ avg I (portion s I) w := by
    simpa only [second,avg,percentage_sq] using avg_sq I (fun x => percentage s I x w)
  have m : Measurable (second s I) := by
    unfold second avg
    simp only [Finset.expect_eq_sum_div_card]
    exact (Finset.measurable_fun_sum I fun x _ => percentage_meas s I x).div_const _
  have v := mem_sq_mono m (cube_int s t I) h
  exact ⟨v,integral_mono v.integrable_sq (cube_int ..) h⟩

def jointTerm (s η : ℝ) (n b : ℕ) (w : World) :=
  bandShare s η n b w.1 * second s (cell n) w

theorem jointTerm_nn (s η : ℝ) (n b : ℕ) (w : World) : 0 ≤ jointTerm s η n b w := by
  rw [jointTerm,second_sum]
  exact mul_nonneg (band_nn ..) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem jointTerm_int (s t η : ℝ) (n b : ℕ) : Integrable (jointTerm s η n b) (joint s t) :=
  ((show MemLp (bandShare s η n b) 2 (law s) from
    by
      unfold bandShare
      simp only [div_eq_mul_inv]
      exact (Cycles.raw_mem ..).mul_const _).comp_measurePreserving
      (show MeasurePreserving Prod.fst (joint s t) (law s) from measurePreserving_fst)).integrable_mul
        (second_sq ..).mem

theorem jointTerm_bound (hs : 0 < s) (t : ℝ) (_hc : 0 < C) (z : Inputs s η d q n b)
    (h : S s n b ≤ d^3) :
    2*C*(∫ w, jointTerm s η n b w ∂joint s t) ≤
      C^2 * Cycles.price2 * d^2 + T s t n := by
  have a : Squared (joint s t) (fun w => C * bandShare s η n b w.1)
      (C^2*(Cycles.price2*d^2)) := ((z.square hs h).fst (ν := fieldLaw t)).mul C
  have e := second_sq s t n
  have k := integral_mono ((jointTerm_int s t η n b).const_mul (2*C))
    (a.mem.integrable_sq.add e.mem.integrable_sq) (fun w => by
      simp only [jointTerm,Pi.add_apply]
      linarith only [sq_nonneg (C*bandShare s η n b w.1 - second s (cell n) w)])
  simp only [Pi.add_apply,integral_const_mul,integral_add a.mem.integrable_sq e.mem.integrable_sq]
    at k
  rw [mul_assoc (C^2)]
  exact k.trans (add_le_add a.bound e.bound)

def ArcComparison (s C : ℝ) (L H : ℕ) (g : ℕ → ℝ) (r : ℕ) : Prop :=
  ∀ (t η d : ℝ) (b b' : ℕ), 2 ≤ t → 4 ≤ b → b + H*2^(2*(r+L)) ≤ b' →
    Inputs s η d (g r) (r+L) b' → vol (r+L)/t ≤ η → 2*t/b ≤ η →
    T s t (r+L) ≤ C*(T s t (r-1)-T s t (r+L)+d^2 +
      ∫ w, jointTerm s η (r+L) b' w ∂joint s t)

def openFee (C : ℝ) := 2*C+C^2*Cycles.price2

theorem openFee_pos (hc : 0 < C) : 0 < openFee C := by
  have := Cycles.price2_pos
  unfold openFee
  positivity

theorem arc_contract (hc : 0 < C) (hk : openFee C ≤ K) (hs : 0 < s)
    (h : ArcComparison s C L H g r) : OpenStep s (ratio K) 1 L (63*H) g r := by
  intro t η d b b' ht hb hg a hp hq hS
  have l : r-1 ≤ r+L := by omega
  have lt := T_anti hs l t
  have hd := (S_anti hs l _).trans hS
  have h₁ : b + H*2^(2*(r+L)) ≤ b' :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show H ≤ 63*H by omega)) b) hg
  have e := h t η d _ _ ht hb h₁ a hp hq
  have e' := jointTerm_bound hs t hc a hd
  rw [one_mul]
  apply contract (openFee_pos hc) hk lt (sq_nonneg _)
  unfold openFee
  linarith only [e,e',T_nn s t (r-1),
    mul_nonneg (mul_nonneg (sq_nonneg C) Cycles.price2_pos.le) (sub_nonneg.mpr lt)]

structure LocalBounds (s C : ℝ) (u w L H : ℕ) (g : ℕ → ℝ) : Prop where
  pos : 0 < C
  nn : ∀ n, 0 ≤ g n
  sum : Summable g
  split : ∀ᶠ r in atTop, Dyadic.good s u w r →
    RankComparison s C L H g r ∧ ArcComparison s C L H g r

theorem LocalBounds.steps {u w : ℕ} (a : LocalBounds s C u w L H g) (hs : 0 < s) :
    ∃ q, Steps s q 1 u w L (63*H) g := by
  obtain ⟨B,hB,h⟩ := rank_contract a.pos
  let K := max B (openFee C)
  have h1 : B ≤ K := le_max_left ..
  have h2 : openFee C ≤ K := le_max_right ..
  obtain ⟨pq,uq⟩ := ratio_bounds (hB.trans_le h1)
  refine ⟨_,pq,uq,zero_le_one,a.nn,a.sum,?_⟩
  filter_upwards [a.split] with r hr
  intro hw
  exact ⟨h K h1 s hs _ _ _ _ (hr hw).1,arc_contract a.pos h2 hs (hr hw).2⟩

def LocalSplitting (s : ℝ) : Prop :=
  ∃ C u w L H M g, LocalBounds s C u w L H g ∧ 4 ≤ M ∧ Access s u w M g

theorem LocalSplitting.comparisons (a : LocalSplitting s) (hs : 0 < s) : Comparisons s := by
  obtain ⟨C,u,w,L,H,M,g,h,e,k⟩ := a
  obtain ⟨q,hq⟩ := h.steps hs
  exact ⟨q,1,u,w,L,63*H,M,g,hq,e,k⟩

end Bands
end Marks
end Toth
