module

public import Toth.Tempo
public import Toth.Geometric
import Mathlib.Tactic.FieldSimp

/-! From an all-integer time tail to the fourth moment at an independent geometric time. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Transit

theorem tail_to_fourth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (mf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hf : Integrable (fun x => f x ^ 4) μ)
    {R B : ℝ} (hr : 0 < R) (hb : 0 ≤ B)
    (h : ∀ k : ℕ, μ.real {x | R * 2^k ≤ f x} ≤ B / (2^k)^5) :
    (∫ x, f x ^ 4 ∂μ) ≤ R^4 * (1 + 32 * B) := by
  let Y (m : ℕ) := {x | f x < R * 2^m}.indicator fun x => f x ^ 4
  have int (m : ℕ) : Integrable (Y m) μ :=
    hf.indicator (measurableSet_lt mf measurable_const)
  have hy (m : ℕ) (x : Ω) : ‖Y m x‖ ≤ f x ^ 4 := by
    simp only [Y,indicator,Real.norm_eq_abs]
    split
    · exact (abs_of_nonneg (by positivity)).le
    simp
    positivity
  have ht : Tendsto (fun m => ∫ x, Y m x ∂μ) atTop (𝓝 (∫ x, f x ^ 4 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => f x ^ 4)
      (fun m => (int m).aestronglyMeasurable) hf (fun m => ae_of_all _ (hy m))
      (ae_of_all _ fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).const_mul_atTop hr).eventually (eventually_gt_atTop (f x))]
      with m hm
    exact (indicator_of_mem (show x ∈ {x | f x < R*2^m} from hm) (fun x => f x ^ 4)).symm
  have bound (m : ℕ) : ∫ x, Y m x ∂μ ≤ R^4 * (1 + 32 * B * (1 - 1/2^m)) := by
    induction m with
    | zero =>
      simp only [pow_zero,div_one,sub_self,mul_zero,add_zero,mul_one]
      have eq : (∫ _ : Ω, R^4 ∂μ) = R^4 := by simp
      rw [← eq]
      apply integral_mono (int 0) (integrable_const _)
      intro x
      simp only [Y,pow_zero,mul_one,indicator,mem_ofPred_eq]
      split
      · exact pow_le_pow_left₀ (hn x) (by assumption : f x < R).le _
      positivity
    | succ m ih =>
      have hm := measurableSet_le (measurable_const (a := R*2^m)) mf
      let Z := {x | R*2^m ≤ f x}.indicator fun _ => (R*2^(m+1))^4
      have zi : Integrable Z μ := (integrable_const _).indicator hm
      have hz : Y (m+1) ≤ Y m + Z := by
        intro x
        simp only [Pi.add_apply,Y,Z,indicator,mem_ofPred_eq]
        split_ifs with a b c d e <;> first | positivity | linarith |
          simpa only [zero_add] using pow_le_pow_left₀ (hn x) a.le 4
      apply (integral_mono (int _) ((int m).add zi) hz).trans
      simp only [Pi.add_apply]
      rw [integral_add (int _) zi]
      unfold Z
      rw [integral_indicator_const _ hm,smul_eq_mul]
      apply (add_le_add ih (mul_le_mul_of_nonneg_right (h m)
        (by positivity : 0 ≤ (R*2^(m+1))^4))).trans
      rw [pow_succ (2:ℝ) m]
      field_simp
      linarith
  refine le_of_tendsto ht (Eventually.of_forall fun m => (bound m).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [show 0 ≤ B*(1/2^m) by positivity]

def escape (s : ℝ) (l i : ℕ) := (law s).real {ω | 8 * (2:ℝ)^i ≤ walkSize s l ω}

def Tail (s : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ l i : ℕ, 1 ≤ l → escape s l i ≤ C * ((l:ℝ) / time s i)^5

theorem Tail.at_front {s : ℝ} (hs : 0 < s) (h : Tail s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, ∀ t ∈ Icc ((2:ℝ)^j) (2^(j+1)), ∀ l : ℕ, 1 ≤ l →
      stoppedMoment s 2 l ≤ C * ((2:ℝ)^front s j)^4 * (1 + ((l:ℝ)/t)^5) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨8^4 * (1 + 32 * C * 8^5),by linarith,fun j t ht l hl => ?_⟩
  let i := front s j
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have hc : 0 < C := by linarith
  have H : t ≤ 8 * time s i := by
    apply ht.2.trans
    rw [pow_succ']
    have e : (2:ℝ)^j ≤ 4*time s i := (lt_front_succ s j).le.trans (time_succ _ _).2
    linarith
  let R := 8 * (2:ℝ)^i
  let B := C * 8^5 * ((l:ℝ)/t)^5
  have hh (k : ℕ) : (law s).real {ω | R * 2^k ≤ walkSize s l ω} ≤ B / (2^k)^5 := by
    unfold R
    rw [mul_assoc,← pow_add]
    apply (h l (i+k) hl).trans
    have e : 2^k*t ≤ 8*time s (i+k) := by
      have a := mul_le_mul_of_nonneg_left H (show (0:ℝ) ≤ 2^k by positivity)
      linarith [time_mul s i k]
    have e' : (l:ℝ) / time s (i+k) ≤ 8 * (l:ℝ) / t / 2^k := by
      have hp := time_pos s (i+k)
      rw [div_div,div_le_div_iff₀ hp (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg l)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (Nat.cast_nonneg _) (time_pos _ _).le) e' 5) hc.le).trans
    unfold B
    exact le_of_eq (by ring)
  have int := (walk_moment s hs l 4 (by decide)).1
  apply (integral_mono (integrable_stopped s hs 2 l (by decide)) int (stopped_le s 2 l)).trans
  apply (tail_to_fourth (measurable_walkSize s l) (walkSize_nonneg s l) int
    (by unfold R; positivity) (by unfold B; positivity) hh).trans
  change (8 * (2:ℝ)^i)^4 * (1 + 32 * (C*8^5*((l:ℝ)/t)^5)) ≤
    8^4 * (1 + 32*C*8^5) * (2^i)^4 * (1 + ((l:ℝ)/t)^5)
  rw [mul_pow,mul_right_comm _ (1 + _),mul_assoc (8^4 * ((2:ℝ)^i)^4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [show (0:ℝ) ≤ ((l:ℝ)/t)^5 by positivity]

theorem Tail.fourth_bound {s : ℝ} (hs : 0 < s) (h : Tail s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, ∀ t ∈ Icc ((2:ℝ)^j) (2^(j+1)),
      fourth s t ≤ C * record s (front s j) := by
  obtain ⟨C,hC,H⟩ := h.at_front hs
  let a := Real.sqrt (C * geomFactor 5)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  refine ⟨1+a,by linarith,fun j t ht => ?_⟩
  have ht' := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)).trans ht.1
  have ht0 : 0 < t := by linarith
  have hc : 0 < C := by linarith
  have hG := geom_average s hs ht' 5
    (C := C * ((2:ℝ)^front s j)^4) (by positivity)
    (fun i => by simpa using H j t ht (i+1) (by omega))
  have he : Real.sqrt (moment s 2 t) ≤ a * ((2:ℝ)^front s j)^2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,hG.trans_eq ?_⟩
    rw [mul_pow,show a^2 = C * geomFactor 5 from Real.sq_sqrt
      (mul_nonneg hc.le (geomFactor_pos _).le)]
    ring
  rw [fourth,add_mul,one_mul]
  apply add_le_add (one_record ..)
  rw [div_le_iff₀ ht0]
  apply he.trans
  rw [← record_time,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((front_le s j).trans ht.1) (record_pos ..).le) ha


theorem escape_short (s : ℝ) (hs : 0 < s) {l i : ℕ} (hl : (l:ℝ)^2 ≤ 2^i) :
    escape s l i ≤ stepMoment s 15 * ((l:ℝ) / time s i)^5 := by
  have h0 := stepMoment_nonneg s 15
  have hr := time_pos s i
  have ht : time s i ≤ ((2:ℝ)^i)^2 := div_le_self (by positivity) (one_record ..)
  have hi := (walk_moment s hs l 15 (by decide))
  have hn : (0:ℝ) < 2^i := by positivity
  have sub : escape s l i ≤ (law s).real {ω | (2^i:ℝ)^15 ≤ walkSize s l ω ^ 15} := by
    refine measureReal_mono ?_
    exact fun ω hω => pow_le_pow_left₀ hn.le ((show (2:ℝ)^i ≤ 8 * 2^i by linarith).trans hω) _
  apply sub.trans
  apply (le_div_iff₀ (pow_pos hn 15)).mpr ?_ |>.trans
      (show (l:ℝ)^15 * stepMoment s 15 / (2^i:ℝ)^15 ≤ _ from ?_)
  · rw [mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ => pow_nonneg (walkSize_nonneg ..) _) hi.1 _).trans hi.2
  rw [mul_comm _ (stepMoment ..),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ h0
  apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ (l:ℝ)/((2:ℝ)^i)^2)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr ht) 5)
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 5)
    (by positivity : 0 ≤ (l:ℝ)^5*((2:ℝ)^i)^10) using 1 <;> ring

def Rapid (s : ℝ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, ∀ l : ℕ, (2:ℝ)^i ≤ (l:ℝ)^2 →
    F i l ≤ C * record s i * ((l:ℝ)/time s i)^4

def CountsEscape (s : ℝ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ l i : ℕ, 1 ≤ l →
    escape s l i ≤ D * l * F i l / ((2:ℝ)^i)^2

theorem Rapid.tail {s : ℝ} (hs : 0 < s) {F : ℕ → ℕ → ℝ}
    (h : Rapid s F) (g : CountsEscape s F) : Tail s := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  let A := 1 + stepMoment s 15 + C*D + (time s m)^5
  have h0 := stepMoment_nonneg s 15
  have hc : 0 < C := by linarith
  have hd : 0 < D := by linarith
  have ht := time_pos s m
  refine ⟨A,by unfold A; linarith [show 0 < C*D by positivity,show 0 < time s m ^ 5 by positivity],
    fun l i hl => ?_⟩
  have hi := time_pos s i
  rcases le_or_gt m i with e|e
  · rcases le_total ((l:ℝ)^2) (2^i) with t|t
    · apply (escape_short s hs t).trans
      exact mul_le_mul_of_nonneg_right
        (by unfold A; linarith [show 0 < C*D by positivity,show 0 < time s m ^ 5 by positivity])
        (by positivity)
    apply (g l i hl).trans
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hm i e l t)
      (by positivity : 0 ≤ D * (l:ℝ))) (by positivity : 0 ≤ ((2:ℝ)^i)^2)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show C*D ≤ A by unfold A; linarith [show 0 < time s m ^ 5 by positivity])
      (show 0 ≤ ((l:ℝ)/time s i)^5 by positivity))
    have hp := record_pos s i
    rw [← record_time s i]
    apply le_of_eq
    field_simp
  apply (show escape s l i ≤ 1 from measureReal_le_one).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show time s m ^ 5 ≤ A by unfold A; linarith [show 0 < C*D by positivity])
    (show 0 ≤ ((l:ℝ)/time s i)^5 by positivity))
  rw [← mul_pow]
  apply one_le_pow₀
  rw [← mul_div_assoc,one_le_div hi]
  apply (time_inc s e.le).trans
  exact le_mul_of_one_le_right ht.le (by exact_mod_cast hl)

end Transit
end Toth
