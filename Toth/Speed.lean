module

public import Toth.Fourth
import Mathlib.Tactic.FieldSimp

/-! Counting widely separated pairs on a crossing suffices for the speed comparison. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Transit

/-- A crossing of width 4r either gives a fast r crossing at one end, takes
more than N steps, or contains at least l² ordered pairs at distance ≥ 2r.
The summands are stopped at first return. -/
def CountsPairs (s : ℝ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ i l N : ℕ, 1 ≤ l →
    scale s (i+2) ≤ 8 * F i l + ((2:ℝ)^(i+2))^2 / (N+1) +
      4 * (∑ m ∈ Finset.range N, stoppedMoment s 1 (m+1)) / (l:ℝ)^2

theorem small_fast {s : ℝ} {i l : ℕ} {C F : ℝ} (hc : 1 ≤ C)
    (hl : (l:ℝ) ≤ 2 * (time s (i+2) / (1024*C)))
    (h : F ≤ C * record s i * ((l:ℝ) / time s i)^4) : 8 * F ≤ record s (i+2) / 4 := by
  have hc' : 0 < C := by linarith
  have hi := time_pos s i
  have he := (time_succ s i).2
  have he' := (time_succ s (i+1)).2
  have e : (l:ℝ) / time s i ≤ 1 / (32*C) := by
    field_simp at hl ⊢
    linarith
  have e' : (l:ℝ) / time s i ≤ 1 :=
    e.trans ((div_le_one (by positivity : 0 < 32*C)).mpr (by linarith))
  have e4 := (pow_le_of_le_one (by positivity : 0 ≤ (l:ℝ)/time s i)
    e' (by decide : (4:ℕ) ≠ 0)).trans e
  have hp := record_pos s i
  have hq := h.trans (mul_le_mul_of_nonneg_left e4 (by positivity))
  have hq' : F ≤ record s i / 32 := by
    apply hq.trans_eq
    field_simp
  linarith [record_inc s (show i ≤ i+2 by omega)]

theorem pair_error (s : ℝ) (hs : 0 < s) {i l j : ℕ} {C : ℝ} (hc : 1 ≤ C)
    (ht : 2 ≤ time s i) (hj : time s i ≤ 2^j) (hl : time s i / (1024*C) ≤ (l:ℝ)) :
    4 * (∑ m ∈ Finset.range ⌊4*time s i⌋₊, stoppedMoment s 1 (m+1)) / (l:ℝ)^2 ≤
      (4 * Real.exp 8 * (1024*C)^2) * peak s j := by
  have hp := time_pos s i
  have hc' : 0 < C := by linarith
  have hn := Nat.floor_le (show 0 ≤ 4*time s i by positivity)
  have hl' : 0 < (l:ℝ) := lt_of_lt_of_le (by positivity) hl
  have h := stopped_prefix s hs ht hj hn
  have hpk := (peak_envelope s hs).one j
  have hp' : 0 < peak s j := by linarith
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
    (by positivity : 0 ≤ (l:ℝ)^2)).trans
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hl 2)).trans_eq
  norm_num
  field_simp

theorem Rapid.large_records {s : ℝ} (hs : 0 < s) {F : ℕ → ℕ → ℝ}
    (h : Rapid s F) (g : CountsPairs s F) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ i in atTop, record s i = scale s i →
      ∀ j : ℕ, time s i ≤ 2^j → record s i ≤ B * peak s j := by
  obtain ⟨C,hc,h⟩ := h
  let a := 4 * Real.exp 8 * (1024*C)^2
  have hc' : 0 < C := by linarith
  have ha : 0 < a := by unfold a; positivity
  refine ⟨1+2*a,by linarith,?_⟩
  rw [Filter.eventually_atTop]
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (time_large s ((1024*C)^2))
  obtain ⟨P,hP⟩ := eventually_atTop.mp ((time_tendsto s).eventually (eventually_ge_atTop 2))
  refine ⟨M+Q+P+2,fun n hn hr j hj => ?_⟩
  obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
  let t := time s (i+2)
  let l := ⌈t / (1024*C)⌉₊
  have ht : 2 ≤ t := hP (i+2) (by omega)
  have ht' : 0 < t := by linarith
  have h1 : (2:ℝ)^i ≤ (t / (1024*C))^2 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show i ≤ i+2 by omega)) (sq_nonneg _)).trans (hQ _ (by omega))
  have h2 : 1 ≤ t / (1024*C) := by
    have hh : 0 < t / (1024*C) := by positivity
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i)]
  have hl : t / (1024*C) ≤ (l:ℝ) := Nat.le_ceil _
  have hl' : 1 ≤ l := by exact_mod_cast h2.trans hl
  have hu : (l:ℝ) ≤ 2 * (t / (1024*C)) := by
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ t / (1024*C))).le.trans (by linarith)
  have ef := small_fast hc hu (hM i (by omega) l (h1.trans
    (pow_le_pow_left₀ (by positivity) hl 2)))
  have es : ((2:ℝ)^(i+2))^2 / (⌊4*t⌋₊+1) ≤ record s (i+2)/4 := by
    rw [← record_time s (i+2)]
    apply (div_le_div_of_nonneg_left
      (mul_nonneg (record_pos s (i+2)).le (time_pos s (i+2)).le) (by positivity : 0 < 4*t)
      (Nat.lt_floor_add_one _).le).trans_eq
    change record s (i+2) * t / (4*t) = _
    field_simp
  have ee : 4 * (∑ m ∈ Finset.range ⌊4*t⌋₊, stoppedMoment s 1 (m+1)) / (l:ℝ)^2
      ≤ a * peak s j := pair_error s hs hc ht hj hl
  have eg := g i l ⌊4*t⌋₊ hl'
  linarith only [eg,ef,es,ee,hr,(peak_envelope s hs).one j]

theorem Rapid.records {s : ℝ} (hs : 0 < s) {F : ℕ → ℕ → ℝ}
    (h : Rapid s F) (g : CountsPairs s F) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j : ℕ, record s (front s j) ≤ B * peak s j := by
  obtain ⟨B,hb,h⟩ := h.large_records hs g
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨max B (record s M),hb.trans (le_max_left ..),fun j => ?_⟩
  have hp := (peak_envelope s hs).one j
  have hm := one_record s M
  have e : record s M ≤ max B (record s M) * peak s j :=
    (le_max_right ..).trans (le_mul_of_one_le_right (by linarith [le_max_right B (record s M)]) hp)
  rcases record_attained s (front s j) with he|⟨k,hk,he,hr⟩
  · exact he.le.trans (hm.trans e)
  rw [he,← hr]
  rcases le_total M k with a|a
  · exact (hM k a hr j ((time_inc s hk).trans (front_le ..))).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith))
  exact (record_inc s a).trans e

theorem speed {s : ℝ} (hs : 0 < s) {F : ℕ → ℕ → ℝ}
    (h : Rapid s F) (a : CountsEscape s F) (b : CountsPairs s F) :
    Speed (scale s) (diffusion s) (fourth s) := by
  obtain ⟨C,hc,hC⟩ := (h.tail hs a).fourth_bound hs
  obtain ⟨B,hb,hB⟩ := h.records hs b
  refine ⟨peak s,peak_envelope s hs,C*B,one_le_mul_of_one_le_of_one_le hc hb,?_,?_⟩
  · intro j i hi
    rw [mul_assoc]
    exact (le_record s i).trans ((record_inc s (front_lower s hi)).trans ((hB j).trans
      (le_mul_of_one_le_left (by linarith [record_pos s (front s j),hB j]) hc)))
  intro j t ht
  rw [mul_assoc]
  exact (hC j t ht).trans (mul_le_mul_of_nonneg_left (hB j) (by linarith))

end Transit
end Toth
