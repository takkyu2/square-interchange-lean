module

public import Toth.Span
public import Toth.Lengths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Uniform summation over all usable widths and all possible finite periods in a time band. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


def charged (s : ℝ) (A : ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) (j n : ℕ) :=
  if near s A j (f n) then w n else 0

def collect (s : ℝ) (A : ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) (j : ℕ) :=
  ∑' n, charged s A f w j n

variable {s R : ℝ} {A i j n : ℕ} {f : ℕ → ℕ} {w : ℕ → ℝ}

theorem charge_nn (hw : ∀ n, 0 ≤ w n) (n : ℕ) : 0 ≤ charged s A f w j n := by
  unfold charged; split <;> simp [hw]

theorem charge_sum (hw : ∀ n, 0 ≤ w n) (hs : Summable w) (j : ℕ) :
    Summable (charged s A f w j) :=
  Summable.of_nonneg_of_le (charge_nn hw) (fun n => by unfold charged; split <;> simp [hw]) hs

theorem collect_nn (hw : ∀ n, 0 ≤ w n) : 0 ≤ collect s A f w j := tsum_nonneg (charge_nn hw)

theorem collect_single (hw : ∀ n, 0 ≤ w n) (hs : Summable w) (hn : near s A j (f n)) :
    w n ≤ collect s A f w j := by
  simpa only [collect,charged,ite_eq_left hn] using
    (charge_sum (s := s) (A := A) (f := f) hw hs j).le_tsum n (fun k _ => charge_nn hw k)

theorem charge_times (s : ℝ) (A i : ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range (2*i), charged s A f w j n) =
      ((range (2*i)).filter (fun j => near s A j (f n))).card * w n := by
  simp only [charged,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem collect_budget (s : ℝ) (A : ℕ) (f : ℕ → ℕ) (hw : ∀ n, 0 ≤ w n) (hs : Summable w) :
    Budget (scale s) (collect s A f w) := by
  refine ⟨fun _ => collect_nn hw,fun ε he => ?_⟩
  have hp := multiple_pos A
  obtain ⟨N,hN⟩ := ((tendsto_sum_nat_add w).eventually (gt_mem_nhds (div_pos he hp))).exists
  let B := ∑ n ∈ range N, ((2*f n+1:ℕ):ℝ) * w n
  refine ⟨B+ε,fun i R hR hx => ?_⟩
  let V := fun n => ∑ j ∈ range (2*i), charged s A f w j n
  have g (j : ℕ) (_ : j ∈ range (2*i)) := charge_sum (s := s) (A := A) (f := f) hw hs j
  have hv : Summable V := summable_sum g
  have h0 : (∑ n ∈ range N, V n) ≤ B := by
    refine Finset.sum_le_sum fun n _ => ?_
    unfold V
    rw [charge_times]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_finite ..)) (hw n)
  let L := log (i+1) + log R
  have h1 : (∑' n, V (n+N)) ≤ ε * (1+L) := by
    have e : Summable fun n => w (n+N) := (summable_nat_add_iff N).mpr hs
    have u : (∑' n, V (n+N)) ≤ ∑' n, (multiple A*(1+L)) * w (n+N) := by
      refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff N).mpr hv) (e.mul_left _)
      unfold V
      rw [charge_times]
      exact mul_le_mul_of_nonneg_right (count_prefix A _ hR hx) (hw _)
    rw [tsum_mul_left] at u
    have hL : 0 ≤ L := add_nonneg (log_nonneg (by simp)) (log_nonneg hR)
    refine u.trans ((mul_le_mul_of_nonneg_left hN.le (by positivity)).trans ?_)
    exact le_of_eq (by field_simp)
  unfold collect
  rw [← Summable.tsum_finsetSum g,← hv.sum_add_tsum_nat_add N]
  change _ ≤ B + ε + ε * L
  linarith only [h0,h1]


open Cycles

def weight (s : ℝ) (n : ℕ) := lengths s {n}
theorem weight_nn (s : ℝ) (n : ℕ) : 0 ≤ weight s n := lengths_nn ..

theorem length_sum (s : ℝ) (D : Finset ℕ) :
    lengths s D = ∑ n ∈ D, weight s n := by
  let B := fun n : ℕ => {ω | minimalPeriod (plane s ω) 0 ∈ ({n} : Set ℕ)}
  have e : {ω | minimalPeriod (plane s ω) 0 ∈ (↑D : Set ℕ)} = ⋃ n ∈ D, B n := by
    ext
    simp [B]
  have hd : (↑D : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ h
    exact Set.disjoint_left.mpr fun ω hi hj => h
      ((Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj))
  rw [lengths,e,measureReal_biUnion_finset hd (fun _ _ => length_meas ..)]
  rfl

theorem weight_sum (s : ℝ) : Summable (weight s) :=
  summable_of_sum_range_le (c := 1) (weight_nn _) fun i => by
    rw [← length_sum]; exact lengths_le ..

theorem collect_length {a : ℝ} {b : ℕ}
    (h : ∀ n ∈ band a b, near s A j (Nat.log 2 n)) :
    lengths s (band a b) ≤ collect s A (Nat.log 2) (weight s) j := by
  let D := (range (b+1)).filter (fun n => n ∈ band a b)
  have e : band a b = ↑D := by
    ext n
    exact ⟨fun hn => Finset.mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le hn.2.2),hn⟩,fun hn => (mem_filter.mp hn).2⟩
  rw [e,length_sum]
  refine le_trans ?_ ((charge_sum (weight_nn s) (weight_sum s) j).sum_le_tsum D
    (fun n _ => charge_nn (weight_nn s) _))
  exact Finset.sum_le_sum fun n hn => by rw [charged,ite_eq_left (h n (e.symm ▸ hn))]

def tinyCost (j : ℕ) := ((2:ℝ)^(2*span j))⁻¹

theorem tiny_pos (j : ℕ) : 0 < tinyCost j := by unfold tinyCost; positivity

theorem tiny_sum : Summable tinyCost := by
  have a := (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine Summable.of_nonneg_of_le (fun j => (tiny_pos j).le) (fun j => ?_) a
  rw [tinyCost,mul_comm 2,pow_mul,one_div]
  exact inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (span_above j).le) _)

def outlay (s : ℝ) (A : ℕ) (g : ℕ → ℝ) (j : ℕ) :=
  tinyCost j + collect s A (fun r => 2*r) g j + collect s A (Nat.log 2) (weight s) j

theorem outlay_budget (s : ℝ) (A : ℕ) (hw : ∀ n, 0 ≤ w n) (hs : Summable w) :
    Budget (scale s) (outlay s A w) :=
  ((Budget.summable _ (fun j => (tiny_pos j).le) tiny_sum).add
    (collect_budget s A _ hw hs)).add (collect_budget s A _ (weight_nn s) (weight_sum s))


theorem outlay_low (s : ℝ) (A : ℕ) (hw : ∀ n, 0 ≤ w n) (j : ℕ) :
    tinyCost j ≤ outlay s A w j := by
  unfold outlay
  exact (le_add_of_nonneg_right (collect_nn hw)).trans
    (le_add_of_nonneg_right (collect_nn (weight_nn s)))

theorem outlay_pos (s : ℝ) (A : ℕ) (hw : ∀ n, 0 ≤ w n) (j : ℕ) :
    0 < outlay s A w j := (tiny_pos _).trans_le (outlay_low s A hw j)

theorem outlay_scale (hw : ∀ n, 0 ≤ w n) (hs : Summable w)
    (h : near s A j (2*n)) : w n ≤ outlay s A w j := by
  unfold outlay
  exact (collect_single (f := fun r => 2*r) hw hs h).trans
    ((le_add_of_nonneg_left (tiny_pos _).le).trans (le_add_of_nonneg_right
      (collect_nn (weight_nn s))))

theorem outlay_length {a : ℝ} {b : ℕ} (hw : ∀ n, 0 ≤ w n)
    (h : ∀ n ∈ band a b, near s A j (Nat.log 2 n)) :
    lengths s (band a b) ≤ outlay s A w j :=
  (collect_length h).trans (le_add_of_nonneg_left (add_nonneg (tiny_pos _).le (collect_nn hw)))

end Bands
end Marks
end Toth
