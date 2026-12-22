module

public import Toth.Place
public import Toth.ManyMarks
public import Toth.Third
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Comparing the total mass and the 64th largest mass to the first order statistic. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Cycles


open Real

def raw (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) (ω : Sample) :=
  total I (loops (plane s ω) I b E)

def ranked (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) (i : ℕ) (ω : Sample) :=
  place I (loops (plane s ω) I b E) i

def mean (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) :=
  ∫ ω, raw s I b E ω ∂law s

variable {s t r H c : ℝ} {I : Finset Site} {b : ℕ} {E : Set Loop}

theorem raw_meas (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) :
    Measurable (raw s I b E) := measurable_observation s I b E (total I)

theorem ranked_meas (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) (i : ℕ) :
    Measurable (ranked s I b E i) := measurable_observation s I b E (fun L => place I L i)

theorem raw_int (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) :
    Integrable (raw s I b E) (law s) :=
  (integrable_const (I.card:ℝ)).mono' (raw_meas ..).aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [raw,norm_eq_abs,abs_of_nonneg (total_nn ..)]
    exact total_bound ..)

theorem raw_pow (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) (n : ℕ) :
    Integrable (fun ω => raw s I b E ω ^ n) (law s) :=
  (integrable_const ((I.card:ℝ)^n)).mono' ((raw_meas ..).pow_const n).aestronglyMeasurable
    (ae_of_all _ fun _ => by
      rw [raw,norm_eq_abs,abs_of_nonneg (pow_nonneg (total_nn ..) _)]
      exact pow_le_pow_left₀ (total_nn ..) (total_bound ..) _)

theorem ranked_pow (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) (i n : ℕ) :
    Integrable (fun ω => ranked s I b E i ω ^ n) (law s) :=
  (integrable_const ((I.card:ℝ)^n)).mono' ((ranked_meas ..).pow_const n).aestronglyMeasurable
    (ae_of_all _ fun _ => by
      rw [ranked,norm_eq_abs,abs_of_nonneg (pow_nonneg (place_nn ..) _)]
      exact pow_le_pow_left₀ (place_nn ..) (place_le ..) _)

theorem mean_marks (hs : 0 < s) (ht : 1 ≤ t) (hm : mean s I b E ≤ c) :
    (∫ ω, marks s t I b E ω ∂law s) ≤ c/t := by
  refine le_trans (b := (∫ ω, raw s I b E ω * t⁻¹ ∂law s)) ?_ ?_
  · refine integral_mono (marks_concentrated hs ht I b E).finite ((raw_int ..).mul_const _)
      fun ω => ?_
    rw [raw,total,Finset.sum_mul]
    exact Finset.sum_le_sum fun C _ => chance_le ht _ _
  rw [integral_mul_const,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr (zero_le_one.trans ht))

theorem given_lower {A : Set Sample} {G : Set World} {p : ℝ}
    (hA : MeasurableSet A) (hG : MeasurableSet G)
    (h : ∀ ω ∈ A, p ≤ (fieldLaw t).real {ξ | (ω,ξ) ∈ G}) :
    (law s).real A * p ≤ (joint s t).real G := by
  have ht : Integrable (G.indicator (1 : World → ℝ)) ((law s).prod (fieldLaw t)) :=
    (integrable_const (1:ℝ)).indicator hG
  rw [← smul_eq_mul,← integral_indicator_const (μ := law s) p hA,
    ← integral_indicator_one hG,joint,integral_prod _ ht]
  refine integral_mono ((integrable_const _).indicator hA) ht.integral_prod_left fun ω => ?_
  have hg : MeasurableSet {ξ | (ω,ξ) ∈ G} := hG.preimage (measurable_const.prodMk (measurable_id (α := Mask)) :
    Measurable fun ξ => (ω,ξ))
  change _ ≤ (∫ ξ, {ξ | (ω,ξ) ∈ G}.indicator (1 : Mask → ℝ) ξ ∂fieldLaw t)
  rw [integral_indicator_one hg]
  by_cases e : ω ∈ A
  · rw [indicator_of_mem e]
    exact h ω e
  rw [indicator_of_notMem e]
  exact measureReal_nonneg


def fee (H : ℝ) := exp 1 / ((2*H)⁻¹*exp (-2))^64

theorem rank_tail (hs : 0 < s) (hH : 1 ≤ H) (hc : 0 < c) (hr : 0 < r)
    (hm : mean s I b E ≤ c) :
    (law s).real (Third.bad (ranked s I b E 1) (ranked s I b E 64) H r)
      ≤ fee H * (c/r)^4 := by
  let t := max 2 (2*H*r)
  have ht : 2 ≤ t := le_max_left _ _
  have ht' : 1 ≤ t := by linarith
  have hp : 0 < H := by linarith
  have htr : r ≤ t := (le_mul_of_one_le_left hr.le (show 1 ≤ 2*H by linarith)).trans
    (le_max_right _ _)
  let Y := wins s I b E (fun _ => 1)
  have hh : Concentrated (joint s t) Y := wins_concentrated hs ht' I b E
  have u := hh.upper64 (div_pos hc hr)
    ((mean_unmark hs ht' I b E).le.trans ((mean_marks hs ht' hm).trans
      (div_le_div_of_nonneg_left hc.le hr htr)))
  rw [fee,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine le_trans (given_lower ((measurableSet_le measurable_const (ranked_meas ..)).inter
    (measurableSet_lt (ranked_meas ..) measurable_const)) (measurableSet_le measurable_const
      hh.meas) ?_) u
  rintro ω ⟨hx,hy⟩
  obtain ⟨L,hL,hn,hk⟩ := place_extract hr (show r ≤ place I (loops (plane s ω) I b E) 64 from hx)
  have ha : 1 ≤ H*r := by
    obtain ⟨C,hC⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
    exact (top_at_least (hL hC)).trans hy.le
  have e : t = 2*H*r := max_eq_right (by linarith)
  refine enough_given ht hr.le hL (fun C hC => ⟨hk C hC, ?_⟩) hn ?_
  · exact (le_top I (hL hC)).trans (hy.le.trans (by rw [e]; linarith))
  rw [e]
  field_simp


def fraction := exp (-2) / 128

theorem fraction_pos : 0 < fraction := by unfold fraction; positivity

theorem total_tail (hs : 0 < s) (hc : 0 < c) (hr : 0 < r)
    (hm : mean s I b E ≤ c) :
    (law s).real (Third.bad (ranked s I b E 1) (raw s I b E) fraction r)
      ≤ (exp 1 * (2*fraction)⁻¹^4) * (c/r)^4 := by
  let t := 2*fraction*r
  have hp := fraction_pos
  rcases (Third.bad (ranked s I b E 1) (raw s I b E) fraction r).eq_empty_or_nonempty with e|ne
  · rw [e,measureReal_empty]
    positivity
  have ht : 2 ≤ t := by
    obtain ⟨ω,hx,hy⟩ := ne
    have hn : (loops (plane s ω) I b E).Nonempty := by
      by_contra! h
      simp [raw,total,h,not_le.mpr hr] at hx
    obtain ⟨C,hC⟩ := hn
    have := (top_at_least hC).trans hy.le
    unfold t
    linarith
  have ht' : 1 ≤ t := by linarith
  have he := (marks_concentrated hs ht' I b E).upper64 (div_pos hc (by linarith : 0 < t))
    (mean_marks hs ht' hm)
  have hu : exp 1 * (c/t)^4 = exp 1 * (2*fraction)⁻¹^4 * (c/r)^4 := by
    rw [show c/t = (2*fraction)⁻¹*(c/r) by unfold t; field_simp,mul_pow,mul_assoc]
  rw [← hu]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) he
  rintro ω ⟨hx,hy⟩
  change 64 ≤ marks s t I b E ω
  have eq : (64:ℝ) = r*t⁻¹*exp (-2) := by
    unfold t fraction
    field_simp
    norm_num
  rw [eq]
  refine le_trans (b := raw s I b E ω*t⁻¹*exp (-2)) ?_ ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx
      (inv_nonneg.mpr (zero_le_one.trans ht'))) (exp_pos _).le
  rw [raw,total,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun C hC => chance_ge ht
    ((le_top I hC).trans (hy.le.trans ?_))
  unfold t
  linarith [mul_pos hp hr]

def expense := 1 + 16*(exp 1 * (2*fraction)⁻¹^4)

theorem total_cube (hs : 0 < s) (hc : 0 < c) (hm : mean s I b E ≤ c) :
    (∫ ω, raw s I b E ω ^ 3 ∂law s) ≤
      (2/fraction)^3 * (∫ ω, ranked s I b E 1 ω ^ 3 ∂law s) + expense * c^3 :=
  Third.compare (by have := fraction_pos; positivity) fraction_pos hc (ranked_meas ..)
    (raw_meas ..) (fun _ => place_nn ..) (ranked_pow ..) (raw_pow ..)
    (B := I.card) (fun _ => total_bound ..) (fun _ hr => total_tail hs hc hr hm)

theorem rank_cube (hs : 0 < s) (hH : 1 ≤ H) (hc : 0 < c) (hm : mean s I b E ≤ c) :
    (∫ ω, ranked s I b E 64 ω ^ 3 ∂law s) ≤
      (2/H)^3 * (∫ ω, ranked s I b E 1 ω ^ 3 ∂law s) + (1+16*fee H) * c^3 :=
  Third.compare (by unfold fee; positivity) (zero_lt_one.trans_le hH) hc (ranked_meas ..)
    (ranked_meas ..) (fun _ => place_nn ..) (ranked_pow ..) (ranked_pow ..)
    (B := I.card) (fun _ => place_le ..) (fun _ hr => rank_tail hs hH hc hr hm)

end Cycles
end Marks
end Toth
