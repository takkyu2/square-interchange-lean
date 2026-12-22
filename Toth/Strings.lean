module

public import Toth.Labels
public import Toth.Program

/-! Poisson weights of words of internal edges. A uniform truncation relative to one short representative. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Panel

open Real Function

variable {E : Type*} [Fintype E] {r s : ℝ} {k j l N : ℕ}

/-- The common no-ring factor is omitted in comparisons within one interval. -/
def atom (r : ℝ) (n : ℕ) := r^n / n.factorial

def price (r : ℝ) (w : List E) : ℝ≥0∞ := ENNReal.ofReal (atom r w.length)

theorem price_sum (E : Type*) [Fintype E] (hr : 0 ≤ r) :
    ∑' w : List E, price r w = ENNReal.ofReal (exp (Fintype.card E * r)) := by
  rw [← tsum_fiberwise _ (List.length (α := E))]
  have hs := NormedSpace.expSeries_div_hasSum_exp ((Fintype.card E:ℝ)*r)
  rw [← Real.exp_eq_exp_ℝ] at hs
  have hf (n : ℕ) : 0 ≤ ((Fintype.card E:ℝ)*r)^n / n.factorial := by positivity
  rw [← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg hf hs.summable]
  apply tsum_congr
  intro n
  let X := ↥((List.length (α := E)) ⁻¹' {n})
  have e : X ≃ (Fin n → E) := Equiv.vectorEquivFin E n
  rw [← e.symm.tsum_eq,tsum_fintype]
  have h (f : Fin n → E) : price r (e.symm f).val = ENNReal.ofReal (atom r n) := by
    rw [price,show (e.symm f).val.length = n from (e.symm f).property]
  rw [Finset.sum_congr rfl (fun f _ => h f),Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_fun,Fintype.card_fin,mul_pow,mul_div_assoc,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card E:ℝ)^n)]
  simp [atom,ENNReal.ofReal_pow]

theorem atom_nn (hr : 0 ≤ r) (k : ℕ) : 0 ≤ atom r k := by unfold atom; positivity

theorem insert_more (hr : 0 < r) (h : k + l ≤ N) :
    atom r k ≤ ((N:ℝ) / r)^l * atom r (k+l) := by
  simpa [Slots.weight,atom] using Slots.weight_insert hr 0 k l N h

theorem factorial_bound (hj : j ≤ k) : (j.factorial:ℝ) ≤ exp ((k:ℝ)^2) := by
  have e : (j.factorial:ℝ) ≤ (k:ℝ)^k := by
    exact_mod_cast (Nat.factorial_le hj).trans (Nat.factorial_le_pow k)
  apply e.trans
  rw [pow_two,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) _

theorem tail_atom (hr : 0 ≤ r) (hj : j ≤ k) (hk : k ≤ N) (hn : N ≤ l) :
    atom r l ≤ (atom r j * exp ((k:ℝ)^2 - N)) * atom (max r 1 * exp 1) l := by
  let R := max r 1
  have rp : 0 ≤ R := hr.trans (le_max_left _ _)
  have m : r^l ≤ r^j * R^l := by
    rw [← Nat.add_sub_of_le ((hj.trans hk).trans hn),pow_add]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hr (le_max_left r 1) _).trans
        (pow_le_pow_right₀ (le_max_right r 1) (by omega))) (by positivity)
  have b : (j.factorial:ℝ) ≤ exp ((k:ℝ)^2 - N) * (exp 1)^l := by
    rw [← exp_nat_mul,← exp_add]
    exact (factorial_bound hj).trans (exp_le_exp.mpr (by
      linarith [show (N:ℝ) ≤ l by exact_mod_cast hn]))
  unfold atom
  rw [mul_pow]
  change r^l / _ ≤ _ * (R^l * _ / _)
  field_simp
  linarith only [mul_le_mul m b (by positivity) (by positivity)]


def charge (r : ℝ) (P : List E → Prop) (w : List E) : ℝ≥0∞ :=
  if P w then price r w else 0

def value (r : ℝ) (P : List E → Prop) : ℝ≥0∞ :=
  ∑' w : List E, charge r P w

def Adequate (m k : ℕ) (r : ℝ) (N : ℕ) :=
  k ≤ N ∧ (k:ℝ)^2 + m * (max r 1 * exp 1) ≤ (N:ℝ)

omit [Fintype E] in
theorem price_le_value {P : List E → Prop} {w : List E} (h : P w) : price r w ≤ value r P :=
  by exact le_trans (by simp [charge,h]) (le_tsum (charge r P) w)

theorem truncate (hr : 0 ≤ r) (en : Adequate (Fintype.card E) k r N)
    {P : List E → Prop} {u : List E} (hu : P u) (bu : u.length ≤ k) :
    value r P ≤ 2 * value r (fun w => P w ∧ w.length ≤ N) := by
  let R := max r 1 * exp 1
  let H := atom r u.length * exp ((k:ℝ)^2 - N)
  have hR : 0 ≤ R := mul_nonneg (hr.trans (le_max_left _ _)) (exp_pos _).le
  have hH : 0 ≤ H := mul_nonneg (atom_nn hr _) (exp_pos _).le
  let f := charge r (fun w => P w ∧ w.length ≤ N)
  have e : value r P ≤ ∑' w : List E, (f w + ENNReal.ofReal H * price R w) := by
    apply tsum_le_tsum
    intro w
    simp only [charge]
    split
    next hw =>
      by_cases m : w.length ≤ N
      · exact le_add_right (by simp [f,charge,hw,m])
      apply le_add_left
      rw [price,price,← ENNReal.ofReal_mul hH]
      exact ENNReal.ofReal_le_ofReal (tail_atom hr bu en.1 (Nat.le_of_not_ge m))
    exact zero_le
  apply e.trans
  rw [tsum_add,ENNReal.tsum_mul_left,price_sum E hR,two_mul]
  apply add_le_add le_rfl
  rw [← ENNReal.ofReal_mul hH]
  apply le_trans _ (price_le_value (r := r) (P := fun w => P w ∧ w.length ≤ N)
    (w := u) ⟨hu,bu.trans en.1⟩)
  refine ENNReal.ofReal_le_ofReal ?_
  unfold H
  rw [mul_assoc,← exp_add]
  exact mul_le_of_le_one_right (atom_nn hr _) (exp_le_one_iff.mpr (by
    unfold R; linarith only [en.2]))


end Panel
end Toth
