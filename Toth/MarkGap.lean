module

public import Toth.Segments
public import Toth.MarkMoment

/-! Counting interior sites on a marked interval gives the differentiated geometric series. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {s t : ℝ}

def piece (s : ℝ) (i j : ℕ) (w : World) : ℝ :=
  if First (plane s (Reversal.backward s w.1)) w.2 0 false i ∧
      First (plane s w.1) w.2 0 false j then
    sqDist (pos s (i+1) (Reversal.backward s w.1)) (pos s (j+1) w.1)
  else 0

theorem joint_mask {a b : World → Prop} {d : World → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hd : Measurable d) :
    Measurable fun w => if a w ∧ b w then d w else 0 :=
  Measurable.ite (ha.and hb).setOf hd measurable_const

theorem sq_meas {Ω : Type*} [MeasurableSpace Ω] {a b : Ω → Site}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun w => sqDist (a w) (b w) := by
  have m₁ : Measurable fun v : Site => (v.1 : ℝ) := measurable_of_countable _
  have m₂ : Measurable fun v : Site => (v.2 : ℝ) := measurable_of_countable _
  exact (((m₁.comp hb).sub (m₁.comp ha)).pow_const 2).add
    (((m₂.comp hb).sub (m₂.comp ha)).pow_const 2)

theorem pair_meas (p q : World → Site → Site)
    (mp : ∀ x, Measurable fun w => p w x) (mq : ∀ x, Measurable fun w => q w x) (i j : ℕ) :
    Measurable fun w : World =>
      if First (p w) w.2 0 false i ∧ First (q w) w.2 0 false j then
        sqDist ((p w)^[i+1] 0) ((q w)^[j+1] 0)
      else 0 := by
  apply joint_mask (first_meas mp measurable_snd 0 false i) (first_meas mq measurable_snd 0 false j)
  exact sq_meas (measurable_iterate mp 0 (i+1)) (measurable_iterate mq 0 (j+1))

theorem piece_meas (s : ℝ) (i j : ℕ) : Measurable (piece s i j) :=
  pair_meas (fun w => plane s (Reversal.backward s w.1)) (fun w => plane s w.1)
    (fun x => (measurable_plane s x).comp
      ((Reversal.measure_backward s).measurable.comp measurable_fst))
    (fun x => (measurable_plane s x).comp measurable_fst) i j

theorem piece_nonneg (s : ℝ) (i j : ℕ) (w : World) : 0 ≤ piece s i j w :=
  ite_nonneg (sqDist_nonneg _ _) le_rfl

theorem piece_shift (hs : 0 < s) (t : ℝ) (i j : ℕ) :
    piece s i j ∘ advance s (i+1) =ᵐ[joint s t] prize s true 1 (i+j+1) := by
  have ha : ∀ᵐ w ∂joint s t, LeftInverse (plane s (Reversal.backward s w.1)) (plane s w.1) :=
    measurePreserving_fst.quasiMeasurePreserving.ae (Reversal.inverse s hs)
  filter_upwards [shift_valid s t hs,ha] with w hr inv
  let v := pos s (i+1) w.1
  let u := Reversal.backward s w.1
  obtain ⟨h,g⟩ := hr v
  have m₁ := translated_iterate (s := s) (v := v) (ω := u) g
  have m₂ := translated_iterate (s := s) (v := v) (ω := w.1) h
  have b₁ := First.translate (x := 0) (b := false) (n := i) (ξ := w.2)
    (ξ' := draw v w.2) v m₁ (fun _ => rfl)
  have b₂ := First.translate (x := 0) (b := false) (n := j) (ξ := w.2)
    (ξ' := draw v w.2) v m₂ (fun _ => rfl)
  change (if First (plane s (shift v u)) (draw v w.2) 0 false i ∧
      First (plane s (shift v w.1)) (draw v w.2) 0 false j then
    sqDist ((plane s (shift v u))^[i+1] 0) ((plane s (shift v w.1))^[j+1] 0)
    else 0) = _
  rw [← sq_shift _ _ v,m₁,m₂,zero_add]
  simp only [b₁,b₂,zero_add]
  have hg := gap_det inv w.2 0 i j
  change (if First (plane s u) w.2 v false i ∧ First (plane s w.1) w.2 v false j then
    sqDist ((plane s u)^[i+1] v) ((plane s w.1)^[j+1] v) else 0) = _ at hg
  rw [hg]
  by_cases e : First (plane s w.1) w.2 0 true (i+j+1)
  · rw [ite_eq_left e,prize,indicator_of_mem e,comp_apply,stopped,ite_eq_left e.1,pow_one]
    rfl
  rw [ite_eq_right e,prize,indicator_of_notMem e]

theorem piece_integral (hs : 0 < s) (ht : 1 ≤ t) (i j : ℕ) :
    Integrable (piece s i j) (joint s t) ∧
    ∫ w, piece s i j w ∂joint s t =
      t⁻¹ * (t⁻¹ * (1-t⁻¹)^(i+j+1) * coeff s 1 (i+j+1)) := by
  have mp := measure_advance s t hs (i+1)
  have hm := (piece_meas s i j).aestronglyMeasurable (μ := joint s t)
  have e := piece_shift hs t i j
  obtain ⟨hi,he⟩ := prize_integral hs ht true (k := 1) le_rfl (i+j+1)
  refine ⟨(mp.integrable_comp hm).mp (hi.congr e.symm),?_⟩
  conv_lhs => rw [← mp.map_eq,integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact hm)]
  exact (integral_congr_ae e).trans he


def totalGap (s : ℝ) (n : ℕ) (w : World) : ℝ := ∑ i ∈ Finset.range n, piece s i (n-1-i) w

theorem total_nonneg (s : ℝ) (n : ℕ) : 0 ≤ totalGap s n :=
  fun _ => Finset.sum_nonneg fun _ _ => piece_nonneg ..

theorem total_integral (hs : 0 < s) (ht : 1 ≤ t) (n : ℕ) :
    Integrable (totalGap s n) (joint s t) ∧
    ∫ w, totalGap s n w ∂joint s t = (1-t⁻¹)*t⁻¹^2 *
      ((n:ℝ) * (1-t⁻¹)^(n-1) * coeff s 1 n) := by
  have hi (i : ℕ) (_ : i ∈ Finset.range n) := (piece_integral hs ht i (n-1-i)).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  have step (i : ℕ) (h : i ∈ Finset.range n) :
      ∫ w, piece s i (n-1-i) w ∂joint s t = t⁻¹ * (t⁻¹ * (1-t⁻¹)^n * coeff s 1 n) := by
    have lt := Finset.mem_range.mp h
    rw [(piece_integral hs ht i (n-1-i)).2,show i+(n-1-i)+1 = n by omega]
  unfold totalGap
  rw [integral_finsetSum _ hi,Finset.sum_congr rfl step,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,pow_succ]; ring


def active (s : ℝ) (x : Site) (w : World) :=
  previous s false x w ≠ x ∧ forward s false x w ≠ x

def width (s : ℝ) (w : World) : ℝ :=
  if active s 0 w then sqDist (previous s false 0 w) (forward s false 0 w) else 0

theorem width_series (s : ℝ) (w : World) : width s w = ∑' n, totalGap s n w := by
  by_cases h : active s 0 w
  · obtain ⟨i,hi⟩ := moved_iff.mp h.1
    obtain ⟨j,hj⟩ := moved_iff.mp h.2
    have z (n l : ℕ) (hl : l ∈ Finset.range n) (d : n ≠ i+j+1 ∨ l ≠ i) :
        piece s l (n-1-l) w = 0 := by
      refine ite_eq_right ?_
      intro ha
      have a := hi.unique ha.1
      have b := hj.unique ha.2
      have lt := Finset.mem_range.mp hl
      omega
    have hz (n : ℕ) (hn : n ≠ i+j+1) : totalGap s n w = 0 :=
      Finset.sum_eq_zero fun l hl => z n l hl (.inl hn)
    rw [tsum_eq_single (i+j+1) hz,totalGap,Finset.sum_eq_single_of_mem i
      (Finset.mem_range.mpr (by omega)) (fun l hl d => z _ l hl (.inr d)),
      show i+j+1-1-i = j by omega,width,ite_eq_left h,piece,ite_eq_left ⟨hi,hj⟩]
    unfold previous forward
    rw [comp_apply,hi.point_eq,hj.point_eq]
    rfl
  have hz (i j : ℕ) : piece s i j w = 0 :=
    ite_eq_right (fun e => h ⟨e.1.moved,e.2.moved⟩)
  simp [width,h,totalGap,hz]


theorem width_integral (hs : 0 < s) (ht : 1 ≤ t) :
    Integrable (width s) (joint s t) ∧
    ∫ w, width s w ∂joint s t = (1-t⁻¹)*t⁻¹^2 * seriesSlope (coeff s 1) (1-t⁻¹) := by
  have hq := geom_param ht
  obtain ⟨r,hq',hr⟩ := exists_between hq
  obtain ⟨u,hu,hb⟩ := (coeff_bound s hs 1 le_rfl).slope_bound
    ((norm_nonneg _).trans_lt hq') hr
  have su : Summable fun n : ℕ => (n:ℝ) * (1-t⁻¹)^(n-1) * coeff s 1 n :=
    Summable.of_norm_bounded hu fun n => hb _ _ (mem_ball_zero_iff.mpr hq')
  have sum : Summable fun n => ∫ w, totalGap s n w ∂joint s t := by
    simp_rw [fun n => (total_integral hs ht n).2]
    exact su.mul_left _
  obtain ⟨hi,he⟩ := split_integral (total_nonneg s) (fun n => (total_integral hs ht n).1)
    sum (ae_of_all _ (width_series s))
  refine ⟨hi,he.trans ?_⟩
  simp_rw [fun n => (total_integral hs ht n).2]
  rw [tsum_mul_left,seriesSlope]

end Marks
end Toth
