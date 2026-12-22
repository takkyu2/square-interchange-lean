module

public import Toth.Segments

/-! A mark is seen in both directions or in neither, including the infinite-orbit case. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {π ρ : Site → Site} {s t : ℝ} {ξ : Mask} {x : Site}

def Seen (π : Site → Site) (ξ : Mask) (x : Site) := ∃ n : ℕ, ξ (π^[n] x) = true

theorem opened_iff : point π ξ x false ≠ x ↔ ξ x = false ∧ Seen π ξ x := by
  rw [moved_iff]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨hn.2.1,_,hn.2.2.2⟩
  rintro ⟨h,e⟩
  have a : ∃ n : ℕ, ξ (π^[n+1] x) = true := by
    obtain ⟨_|n,m⟩ := e
    · rw [iterate_zero_apply,h] at m; contradiction
    exact ⟨n,m⟩
  refine ⟨Nat.find a,of_unmarked h (fun j hj => ?_) (Nat.find_spec a)⟩
  exact Bool.eq_false_iff.mpr (Nat.find_min a hj)

theorem seen_infinite (ht : 1 ≤ t) (hp : Injective π) (h : InfiniteAt π x) :
    ∀ᵐ ξ ∂fieldLaw t, Seen π ξ x := by
  let D := {ξ | ¬ Seen π ξ x}
  rw [ae_iff,← measureReal_eq_zero_iff (measure_ne_top _ _)]
  have le (n : ℕ) : (fieldLaw t).real D ≤ (1-t⁻¹)^n := by
    have a : InjOn (fun j => π^[j] x) (↑(Finset.range n) : Set ℕ) :=
      (long_distinct hp (show Long π x n from fun i _ => h i)).mono
        (Finset.coe_subset.mpr (Finset.range_mono (Nat.le_succ n)))
    have e := field_pattern ht _ _ a (fun _ => false)
    refine (measureReal_mono (μ := fieldLaw t)
      (show D ⊆ {ξ | ∀ j ∈ Finset.range n, ξ (π^[j] x) = false} from
        fun ξ he j _ => Bool.eq_false_iff.mpr fun m => he ⟨j,m⟩)).trans ?_
    rw [e,Finset.prod_const,Finset.card_range]
    exact le_rfl
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht))
      (sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans_le ht)))) (Eventually.of_forall le))
    measureReal_nonneg


theorem seen_of_cycle (h : LeftInverse ρ π) (n : ℕ) (e : π^[n+1] x = x)
    (a : Seen ρ ξ x) : Seen π ξ x := by
  obtain ⟨j,hj⟩ := a
  have hi : ρ^[j] x = π^[j*n] x := by
    clear hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply',ih,Nat.succ_mul,iterate_add_apply]
      have ec : π (π^[j*n] (π^[n] x)) = π^[j*n] x := by
        rw [← iterate_succ_apply' π (j*n),iterate_succ_apply π (j*n),← iterate_succ_apply' π n x,e]
      exact (congrArg ρ ec).symm.trans (h _)
  exact ⟨j*n,by rwa [hi] at hj⟩

theorem seen_both (ht : 1 ≤ t) (hf : Bijective π) (h : LeftInverse ρ π) (x : Site) :
    ∀ᵐ ξ ∂fieldLaw t, Seen π ξ x ↔ Seen ρ ξ x := by
  have g : LeftInverse π ρ := h.rightInverse_of_surjective hf.2
  by_cases e : InfiniteAt π x
  · have k : InfiniteAt ρ x := by
      intro i eq
      apply e i
      exact (congrArg (π^[i+1]) eq.symm).trans (g.iterate (i+1) x)
    filter_upwards [seen_infinite ht hf.1 e,seen_infinite ht g.injective k] with ξ a b
    exact iff_of_true a b
  simp only [InfiniteAt,not_forall,not_not] at e
  obtain ⟨n,hn⟩ := e
  have b : ρ^[n+1] x = x := (congrArg (ρ^[n+1]) hn.symm).trans (h.iterate _ _)
  exact ae_of_all _ fun _ => ⟨seen_of_cycle g n b,seen_of_cycle h n hn⟩

theorem live_both (hs : 0 < s) (ht : 1 ≤ t) (x : Site) :
    ∀ᵐ w ∂joint s t, forward s false x w ≠ x ↔ previous s false x w ≠ x := by
  have h : MeasurableSet {w | forward s false x w ≠ x ↔ previous s false x w ≠ x} :=
    ((measurable_forward s false x).eq_const x).not.iff
      ((measurable_previous s false x).eq_const x).not |>.setOf
  refine (Measure.ae_prod_iff_ae_ae h).mpr ?_
  filter_upwards [(construction s hs).2.2,Reversal.inverse s hs] with ω h₁ h₂
  filter_upwards [seen_both ht h₁.1 h₂ x] with ξ e
  exact opened_iff.trans ((and_congr_right fun _ => e).trans opened_iff.symm)

end Marks
end Toth
