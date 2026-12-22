module

public import Toth.Contractions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The two ends of the rank recursion and the mixed term at an intermediate rank. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


open Cycles

def rankShare (s : ℝ) (n b i : ℕ) (ω : Sample) :=
  ranked s (cell n) b Set.univ i ω / vol n

def rank3 (s : ℝ) (n b i : ℕ) :=
  ∫ ω, rankShare s n b i ω ^ 3 ∂law s

def bandShare (s η : ℝ) (n b : ℕ) (ω : Sample) :=
  raw s (cell n) b (Cycles.large (η^2*vol n)) ω / vol n

def mixed (s η : ℝ) (n b b' i : ℕ) (ω : Sample) :=
  bandShare s η n b' ω ^ 2 * rankShare s n b i ω

variable {s g η d H : ℝ} {n b i b' : ℕ}

theorem rank3_nn (s : ℝ) (n b i : ℕ) : 0 ≤ rank3 s n b i :=
  integral_nonneg fun _ => pow_nonneg (div_nonneg (place_nn ..) (vol_pos _).le) _

theorem rank3_eq (s : ℝ) (n b i : ℕ) :
    rank3 s n b i = (∫ ω, ranked s (cell n) b Set.univ i ω ^ 3 ∂law s)/vol n^3 := by
  simp only [rank3,rankShare,div_pow,integral_div]

theorem rank3_int (s : ℝ) (n b i : ℕ) :
    Integrable (fun ω => rankShare s n b i ω ^ 3) (law s) := by
  simp only [rankShare,div_pow]
  exact (ranked_pow ..).div_const _

theorem band3_int (s η : ℝ) (n b : ℕ) :
    Integrable (fun ω => bandShare s η n b ω ^ 3) (law s) := by
  simp only [bandShare,div_pow]
  exact (raw_pow ..).div_const _

theorem Inputs.mean (h : Inputs s η d g n b) (hs : 0 < s) :
    Cycles.mean s (cell n) b (Cycles.large (η^2*vol n)) ≤ vol n*d :=
  (mass_le h.mass hs (cell n)).trans (by rw [cell_vol])

theorem Inputs.cube (h : Inputs s η d g n b) (hs : 0 < s) :
    (∫ ω, bandShare s η n b ω ^ 3 ∂law s) ≤
      (2/fraction)^3*S s n b + expense*d^3 := by
  have e := (total_cube hs (mul_pos (vol_pos n) h.pos) (h.mean hs)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (mean_rank_le (by decide : 0 < 1) ..)
      (by have := fraction_pos; positivity)) _)
  simp only [bandShare,div_pow,integral_div]
  rw [S,div_le_iff₀ (pow_pos (vol_pos n) _)]
  apply e.trans
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ (pow_pos (vol_pos n) 3).ne',mul_pow]
  exact le_of_eq (by ring)

theorem Inputs.square (h : Inputs s η d g n b) (hs : 0 < s) (hd : S s n b ≤ d^3) :
    Squared (law s) (bandShare s η n b) (price2*d^2) := by
  have p := vol_pos n
  have j := middle_sq hs (mul_pos p h.pos) (h.mean hs)
    (by rw [← cell_vol]; exact S_le.mp hd)
  have k := j.mul (vol n)⁻¹
  simp only [inv_mul_eq_div] at k
  exact k.relax (le_of_eq (by field_simp))

theorem Inputs.first (h : Inputs s η d g n b) (hs : 0 < s) :
    S s n b ≤ (1+expense)*d^3 + (2/fraction)^3*rank3 s n b 1 := by
  have p := vol_pos n
  have e := closed_first hs (mul_nonneg (sq_nonneg η) p.le)
    (mul_pos p h.pos) (h.mean hs)
  have hη : η^4 ≤ d^3 :=
    (pow_le_of_le_one h.eta.le h.small (by decide : 4 ≠ 0)).trans h.power
  rw [S,rank3_eq,div_le_iff₀ (pow_pos p _)]
  apply e.trans
  rw [cell_vol,add_mul,mul_assoc ((2/fraction)^3),div_mul_cancel₀ _ (pow_pos p 3).ne']
  linarith only [mul_le_mul_of_nonneg_right hη (pow_nonneg p.le 3)]

theorem Inputs.last (h : Inputs s η d g n b) (hs : 0 < s) (hH : 1 ≤ H) :
    rank3 s n b 64 ≤ (2/H)^3*S s n b + (2+16*fee H)*d^3 := by
  have p := vol_pos n
  have e := closed_last hs (mul_nonneg (sq_nonneg η) p.le)
    (mul_pos p h.pos) hH (h.mean hs)
  have hη : η^6 ≤ d^3 :=
    (pow_le_of_le_one h.eta.le h.small (by decide : 6 ≠ 0)).trans h.power
  rw [S,rank3_eq,div_le_iff₀ (pow_pos p _)]
  apply e.trans
  rw [add_mul _ _ (vol n ^ 3),mul_assoc ((2/H)^3),div_mul_cancel₀ _ (pow_pos p 3).ne']
  linarith only [mul_le_mul_of_nonneg_right hη (pow_nonneg p.le 3)]


theorem band_nn (s η : ℝ) (n b : ℕ) (ω : Sample) : 0 ≤ bandShare s η n b ω :=
  div_nonneg (total_nn ..) (vol_pos n).le

theorem rank_nn (s : ℝ) (n b i : ℕ) (ω : Sample) : 0 ≤ rankShare s n b i ω :=
  div_nonneg (place_nn ..) (vol_pos n).le

theorem mixed_nn (s η : ℝ) (n b b' i : ℕ) (ω : Sample) : 0 ≤ mixed s η n b b' i ω :=
  mul_nonneg (sq_nonneg _) (rank_nn ..)

theorem young {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 < u) :
    x^2*y ≤ u*x^3 + u⁻¹^2*y^3 := by
  rcases le_total y (u*x) with a|a
  · exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans
      (le_of_eq (by ring))) (by positivity)
  have e : x ≤ u⁻¹*y := by rw [inv_mul_eq_div,le_div_iff₀ hu,mul_comm]; exact a
  exact le_add_of_nonneg_of_le (by positivity)
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx e 2) hy).trans (le_of_eq (by ring)))

theorem mixed_int (s η : ℝ) (n b b' i : ℕ) :
    Integrable (mixed s η n b b' i) (law s) := by
  have m : Measurable (mixed s η n b b' i) :=
    (((raw_meas ..).div_const _).pow_const _).mul ((ranked_meas ..).div_const _)
  refine ((band3_int s η n b').add (rank3_int s n b i)).mono' m.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (mixed_nn ..)]
  simpa only [inv_one,one_pow,one_mul,Pi.add_apply,mixed] using
    young (band_nn s η n b' ω) (rank_nn s n b i ω) zero_lt_one

theorem Inputs.mixed_bound {u : ℝ} (h : Inputs s η d g n b') (hs : 0 < s)
    (hu : 0 < u) (b i : ℕ) :
    (∫ ω, mixed s η n b b' i ω ∂law s) ≤
      u*((2/fraction)^3*S s n b'+expense*d^3)+u⁻¹^2*rank3 s n b i := by
  have h1 := (band3_int s η n b').const_mul u
  have h2 := (rank3_int s n b i).const_mul (u⁻¹^2)
  refine (integral_mono (mixed_int ..) (h1.add h2)
    fun ω => young (band_nn ..) (rank_nn ..) hu).trans ?_
  simp only [Pi.add_apply,integral_add h1 h2,integral_const_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (h.cube hs) hu.le) _

end Bands
end Marks
end Toth
