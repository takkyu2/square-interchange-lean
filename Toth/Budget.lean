module

public import Toth.Window

/-! Summing local errors up to the observed spatial scale, including the initial bands. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

open Finset

variable {K e g : ℕ → ℝ} {C s : ℝ}

structure Budget (K e : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ e i
  small : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, ∀ i : ℕ, ∀ R : ℝ, 1 ≤ R →
    (∀ k ≤ i, K k ≤ R) →
    ∑ j ∈ range (2*i), e j ≤ b + ε * (Real.log (i + 1) + Real.log R)

theorem Budget.add (a : Budget K e) (b : Budget K g) :
    Budget K (fun i => e i + g i) := by
  refine ⟨fun i => add_nonneg (a.nn i) (b.nn i),fun ε he => ?_⟩
  obtain ⟨u,h⟩ := a.small (ε/2) (by positivity)
  obtain ⟨v,k⟩ := b.small (ε/2) (by positivity)
  refine ⟨u+v,fun i R hR hx => ?_⟩
  rw [sum_add_distrib]
  linarith only [h i R hR hx,k i R hR hx]

theorem Budget.mul (a : Budget K e) (hc : 0 < C) : Budget K (fun i => C * e i) := by
  refine ⟨fun i => mul_nonneg hc.le (a.nn i),fun ε he => ?_⟩
  obtain ⟨u,h⟩ := a.small (ε/C) (by positivity)
  refine ⟨C*u,fun i R hR hx => ?_⟩
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (h i R hR hx) hc.le).trans
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hc.ne']

theorem Budget.summable (K : ℕ → ℝ) (h : ∀ i, 0 ≤ e i) (he : Summable e) :
    Budget K e := by
  refine ⟨h,fun ε hε => ⟨∑' i, e i,fun i R hR _ => ?_⟩⟩
  have hn := Real.log_nonneg (show 1 ≤ (i:ℝ)+1 by simp)
  exact (he.sum_le_tsum _ (fun i _ => h i)).trans
    (le_add_of_nonneg_right (mul_nonneg hε.le (add_nonneg hn (Real.log_nonneg hR))))

theorem Budget.of_le (a : Budget K e) (hg : ∀ i, 0 ≤ g i) (h : ∀ᶠ i in atTop, g i ≤ e i) :
    Budget K g := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  let r := fun i => if i < n then g i else 0
  have sr : Summable r := summable_of_ne_finset_zero (s := range n) (by simp [r]; grind)
  have hr : ∀ i, 0 ≤ r i := fun i => by unfold r; split <;> simp [hg]
  have le (i : ℕ) : g i ≤ e i + r i := by
    unfold r
    split
    · exact le_add_of_nonneg_left (a.nn i)
    · simpa using hn i (by omega)
  refine ⟨hg,fun ε hε => ?_⟩
  obtain ⟨b,k⟩ := (a.add (.summable K hr sr)).small ε hε
  exact ⟨b,fun i R hR hx => (sum_le_sum fun j _ => le j).trans (k i R hR hx)⟩

def Windows (s : ℝ) (K : ℕ → ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Budget K e ∧ ∀ᶠ j : ℕ in atTop,
    ∀ t ∈ Icc (2^(j+1) : ℝ) (2^(j+2)), ∃ F : Finset Site, Window s t F (e j)

theorem Windows.variation (h : Windows s K) (hs : 0 < s) (hp : 0 < theta s) :
    Variation K (diffusion s) (fourth s) := by
  obtain ⟨e,a,f⟩ := h
  obtain ⟨n,hn⟩ := eventually_atTop.1 f
  have b := a.mul (by positivity : 0 < 64 / theta s)
  let g := fun j => if j < n then (16 : ℝ) else 64 / theta s * e j
  have k : Budget K g := by
    refine b.of_le (fun i => ?_) ?_
    · unfold g
      split
      · norm_num
      · exact b.nn i
    · filter_upwards [eventually_ge_atTop n] with j hj
      simp [g,hj.not_gt]
  refine ⟨g,k.nn,fun j t ht => ?_,k.small⟩
  have ht' : 2 ≤ t := le_trans (by
    rw [pow_succ]
    exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))) ht.1
  refine ⟨diffusion_differentiable s hs (by linarith),?_⟩
  unfold g
  split
  · exact crude_slope hs ht'
  · obtain ⟨_,h⟩ := hn j (by omega) t ht
    exact h.derivative hs ht' (a.nn j) hp

end Marks
end Toth
