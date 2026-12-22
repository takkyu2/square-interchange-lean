module

public import Toth.Strings

/-! Uniform measure domination for prefix insertions chosen after seeing the entire record. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Panel

open Real Function

variable {E : Type*} {r : ℝ} {k N L : ℕ} {P Q : List E → Prop}

def unitCost (r : ℝ) (N L : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((max 1 (((N+L : ℕ):ℝ) / r))^L)

def fee (r : ℝ) (N L : ℕ) : ℝ≥0∞ :=
  2 * (unitCost r N L * ((L+1:ℕ):ℝ≥0∞))

theorem prepend_price (hr : 0 < r) {w u : List E} (h : w.length ≤ N) (f : u.length ≤ L) :
    price r w ≤ unitCost r N L * price r (u ++ w) := by
  rw [unitCost,price,price,← ENNReal.ofReal_mul (by positivity),List.length_append,
    Nat.add_comm u.length]
  apply ENNReal.ofReal_le_ofReal
  apply (insert_more hr (Nat.add_le_add h f)).trans
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
    (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) f)) (atom_nn hr.le _)

theorem cost_ne_top (r : ℝ) (N L : ℕ) : fee r N L ≠ ∞ := by
  unfold fee unitCost
  finiteness

theorem prefix_bound (hr : 0 < r) (N : ℕ)
    (f : ∀ w, P w → ∃ u : List E, u.length ≤ L ∧ Q (u ++ w)) :
    value r (fun w => P w ∧ w.length ≤ N) ≤
      unitCost r N L * (L+1 : ℕ) * value r Q := by
  have ex (w) : ∃ u : List E, u.length ≤ L ∧ (P w → Q (u ++ w)) := by
    by_cases h : P w
    · obtain ⟨u,i,b⟩ := f w h
      exact ⟨u,i,fun _ => b⟩
    exact ⟨[],Nat.zero_le _,fun t => (h t).elim⟩
  choose p hp hc using ex
  let g := fun w => ((⟨(p w).length,Nat.lt_succ_of_le (hp w)⟩ : Fin (L+1)),p w ++ w)
  have inj : Injective g := by
    intro w v e
    exact List.append_inj_right (Prod.mk.inj e).2 (congrArg Fin.val (Prod.mk.inj e).1)
  let W (z : Fin (L+1) × List E) := unitCost r N L * charge r Q z.2
  have bound (w : List E) : charge r (fun w => P w ∧ w.length ≤ N) w ≤ W (g w) := by
    by_cases a : P w ∧ w.length ≤ N
    · simpa [W,g,charge,a.1,a.2,hc w a.1] using prepend_price hr a.2 (hp w)
    simp [charge,a]
  apply (tsum_le_tsum bound).trans
  apply (tsum_comp_le_tsum_of_injective inj W).trans
  unfold W
  rw [ENNReal.tsum_mul_left,tsum_prod (f := fun _ : Fin (L+1) => charge r Q),tsum_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  exact le_rfl

theorem transmit [Fintype E] (hr : 0 < r) (en : Adequate (Fintype.card E) k r N)
    (small : ∀ w, P w → ∃ v, P v ∧ v.length ≤ k)
    (f : ∀ w, P w → ∃ u : List E, u.length ≤ L ∧ Q (u ++ w)) :
    value r P ≤ fee r N L * value r Q := by
  by_cases ne : ∃ w, P w
  · obtain ⟨v,hv,b⟩ := ne.elim small
    rw [fee,mul_assoc 2]
    exact (truncate hr.le en hv b).trans (mul_le_mul_right (prefix_bound hr N f) _)
  push Not at ne
  simp [value,charge,ne]


def pairValue (r s : ℝ) (P : List E → List E → Prop) : ℝ≥0∞ :=
  ∑' u : List E, price r u * value s (P u)

theorem pair_flip (r s : ℝ) (P : List E → List E → Prop) :
    pairValue r s P = pairValue s r (fun u v => P v u) := by
  unfold pairValue value
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun u => tsum_congr fun v => by
    simp only [charge]; split <;> simp [mul_comm]

theorem pair_transfer [Fintype E] {P Q : List E → List E → Prop}
    {s : ℝ} {N' L' : ℕ} (hr : 0 < r) (hs : 0 < s)
    (e : Adequate (Fintype.card E) k r N) (e' : Adequate (Fintype.card E) k s N')
    (small : ∀ u v, P u v → ∃ t, P t v ∧ t.length ≤ k)
    (small' : ∀ u v (t : List E), t.length ≤ L' → Q u (t ++ v) →
      ∃ w, Q u (t ++ w) ∧ w.length ≤ k)
    (f : ∀ u v, P u v → ∃ w t : List E, w.length ≤ L ∧ t.length ≤ L' ∧ Q (w ++ u) (t ++ v)) :
    pairValue r s P ≤ fee r N L * fee s N' L' * pairValue r s Q := by
  let R (u v : List E) := ∃ t : List E, t.length ≤ L' ∧ Q u (t ++ v)
  have step : pairValue r s P ≤ fee r N L * pairValue r s R := by
    rw [pair_flip,pair_flip r s R]
    unfold pairValue
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro v
    dsimp only
    rw [mul_left_comm]
    refine mul_le_mul_right (transmit hr e (fun u => small u v) ?_) _
    intro u h
    obtain ⟨w,t,a,b,d⟩ := f u v h
    exact ⟨w,a,t,b,d⟩
  rw [mul_assoc]
  apply step.trans
  apply mul_le_mul_right
  unfold pairValue
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro u
  dsimp only
  rw [mul_left_comm]
  refine mul_le_mul_right (transmit hs e' ?_ (fun _ h => h)) _
  rintro v ⟨t,ht,k⟩
  obtain ⟨w,hw,d⟩ := small' u v t ht k
  exact ⟨w,⟨t,ht,hw⟩,d⟩


end Panel
end Toth
