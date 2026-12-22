module

public import Toth.Marks

/-! Exact displacement moments for a marked or an unmarked root on the plane. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Countable ι]
    {s t : ℝ} {k : ℕ}

theorem split_integral {F : ι → Ω → ℝ} {g : Ω → ℝ} (nn : ∀ i, 0 ≤ F i)
    (hi : ∀ i, Integrable (F i) μ) (hs : Summable fun i => ∫ w, F i w ∂μ)
    (eq : ∀ᵐ w ∂μ, g w = ∑' i, F i w) :
    Integrable g μ ∧ ∫ w, g w ∂μ = ∑' i, ∫ w, F i w ∂μ := by
  have su : Summable fun i => ∫ w, ‖F i w‖ ∂μ := by
    simpa only [Real.norm_of_nonneg (nn _ _)] using hs
  have e := (integral_congr_ae (show g =ᵐ[μ] _ from eq)).trans
    (integral_tsum_of_summable_integral_norm hi su).symm
  refine ⟨?_,e⟩
  by_contra h
  have he := (integral_undef h).symm.trans e
  have h₀ (i : ι) : F i =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg (nn i) (hi i)).mp
    exact le_antisymm ((hs.le_tsum i fun j _ => integral_nonneg (nn j)).trans he.ge)
      (integral_nonneg (nn i))
  apply h
  exact (integrable_zero Ω ℝ μ).congr (by
    filter_upwards [eq,ae_all_iff.mpr h₀] with w hw hz
    rw [hw]
    simp [hz])

theorem integrate_mask {E : Set World} {G : Sample → ℝ} {c : ℝ}
    (hm : MeasurableSet E) (hg : Integrable G (law s))
    (hc : ∀ᵐ ω ∂law s, G ω ≠ 0 → (fieldLaw t).real {ξ | (ω,ξ) ∈ E} = c) :
    Integrable (E.indicator (G ∘ Prod.fst)) (joint s t) ∧
    ∫ w, E.indicator (G ∘ Prod.fst) w ∂joint s t = c * ∫ ω, G ω ∂law s := by
  have hi : Integrable (E.indicator (G ∘ Prod.fst)) (joint s t) :=
    (measurePreserving_fst.integrable_comp_of_integrable hg).indicator hm
  refine ⟨hi,?_⟩
  rw [joint,integral_prod _ hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hc] with ω h
  let A := {ξ | (ω,ξ) ∈ E}
  have ha : MeasurableSet A := hm.preimage measurable_prodMk_left
  have e (ξ : Mask) : E.indicator (G ∘ Prod.fst) (ω,ξ) = A.indicator (fun _ => G ω) ξ := rfl
  simp only [e,integral_indicator_const _ ha,smul_eq_mul]
  by_cases hz : G ω = 0
  · simp [hz]
  rw [show (fieldLaw t).real A = c from h hz]

def prize (s : ℝ) (b : Bool) (k i : ℕ) :=
  {w : World | First (plane s w.1) w.2 0 b i}.indicator (stopped s k (i+1) ∘ Prod.fst)

theorem prize_integral (hs : 0 < s) (ht : 1 ≤ t) (b : Bool) (hk : 1 ≤ k) (i : ℕ) :
    Integrable (prize s b k i) (joint s t) ∧
    ∫ w, prize s b k i w ∂joint s t =
      prob t b * (t⁻¹ * (1-t⁻¹)^i * stoppedMoment s k (i+1)) := by
  have eq : prob t b * (t⁻¹ * (1-t⁻¹)^i * stoppedMoment s k (i+1)) =
      prob t b * (1-t⁻¹)^i * t⁻¹ * ∫ ω, stopped s k (i+1) ω ∂law s := by
    change _ = _ * stoppedMoment s k (i+1)
    ring
  rw [eq]
  apply integrate_mask (first_meas (fun x => (measurable_plane s x).comp measurable_fst)
    measurable_snd 0 b i).setOf (integrable_stopped s hs k (i+1) hk)
  filter_upwards [(construction s hs).2.2] with ω hu
  intro he
  have hl : Long (plane s ω) 0 (i+1) :=
    by_contra fun h => he (ite_eq_right h)
  exact first_prob ht hu.1.1 hl b

theorem point_prize (s : ℝ) (b : Bool) (hk : 1 ≤ k) (w : World) :
    sqDist 0 (forward s b 0 w)^k = ∑' i, prize s b k i w := by
  by_cases he : ∃ i, First (plane s w.1) w.2 0 b i
  · obtain ⟨i,h⟩ := he
    rw [tsum_eq_single i]
    · unfold prize forward
      rw [indicator_of_mem h,comp_apply,stopped,ite_eq_left h.1,h.point_eq]
      rfl
    intro j hj
    exact indicator_of_notMem (fun hj' => hj (First.unique hj' h)) _
  have hz (i : ℕ) : prize s b k i w = 0 :=
    indicator_of_notMem (fun h => he ⟨i,h⟩) _
  simp [hz,forward,point,he,sqDist,zero_pow (by omega : k ≠ 0)]

theorem point_moment (hs : 0 < s) (ht : 1 ≤ t) (b : Bool) (hk : 1 ≤ k) :
    Integrable (fun w => sqDist 0 (forward s b 0 w)^k) (joint s t) ∧
    ∫ w, sqDist 0 (forward s b 0 w)^k ∂joint s t = prob t b * moment s k t := by
  have hi (i : ℕ) := prize_integral hs ht b hk i
  have nn (i : ℕ) : 0 ≤ prize s b k i :=
    indicator_nonneg fun _ _ => stopped_nonneg ..
  have su : Summable fun i => ∫ w, prize s b k i w ∂joint s t := by
    simp_rw [fun i => (hi i).2]
    exact (summable_moment s hs k hk ht).mul_left _
  obtain ⟨h,e⟩ := split_integral nn (fun i => (hi i).1) su (g := fun w =>
    sqDist 0 (forward s b 0 w)^k) (ae_of_all _ (point_prize s b hk))
  refine ⟨h,e.trans ?_⟩
  simp_rw [fun i => (hi i).2]
  rw [tsum_mul_left,moment]


theorem past_moment (hs : 0 < s) (ht : 1 ≤ t) (b : Bool) (hk : 1 ≤ k) :
    Integrable (fun w => sqDist 0 (previous s b 0 w)^k) (joint s t) ∧
    ∫ w, sqDist 0 (previous s b 0 w)^k ∂joint s t = prob t b * moment s k t := by
  obtain ⟨hi,he⟩ := point_moment hs ht b hk
  have mf := measure_flip s t
  exact ⟨mf.integrable_comp_of_integrable hi, by
    rw [← he]
    conv_rhs => rw [← mf.map_eq,integral_map mf.measurable.aemeasurable (by rw [mf.map_eq]; exact hi.1)]
    rfl⟩

end Marks
end Toth
