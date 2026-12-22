module

public import Toth.Root
import Mathlib.Tactic.Choose

/-! A mass transport inequality by finite tests. The chosen finite sets need no measurability. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


theorem transport {I : Type*} [Countable I] (s : ℝ) (v : I → Site) (W : I → Sample → ℝ)
    {X A Y : Sample → ℝ}
    (iw : ∀ i, Integrable (W i) (law s)) (nw : ∀ i ω, 0 ≤ W i ω)
    (ix : Integrable X (law s)) (nx : ∀ ω, 0 ≤ X ω)
    (ia : Integrable A (law s)) (na : ∀ ω, 0 ≤ A ω) (iy : Integrable Y (law s))
    (cover : ∀ᵐ ω ∂law s, ∃ D : Finset I, X ω ≤ A ω + ∑ i ∈ D, W i ω)
    (cap : ∀ᵐ ω ∂law s, ∀ D : Finset I, ∑ i ∈ D, W i (shift (v i) ω) ≤ Y ω) :
    (∫ ω, X ω ∂law s) ≤ (∫ ω, A ω ∂law s) + ∫ ω, Y ω ∂law s := by
  let Z (D : Finset I) (ω : Sample) := min (X ω) (A ω + ∑ i ∈ D, W i ω)
  have int (D : Finset I) : Integrable (Z D) (law s) :=
    ix.inf (ia.add (integrable_finsetSum _ fun i _ => iw i))
  have ht : Tendsto (fun D => ∫ ω, Z D ω ∂law s) atTop (𝓝 (∫ ω, X ω ∂law s)) := by
    refine tendsto_integral_filter_of_dominated_convergence X
      (Eventually.of_forall (fun D => (int D).aestronglyMeasurable))
      (Eventually.of_forall (fun D => ae_of_all _ fun ω => ?_)) ix ?_
    · rw [Real.norm_of_nonneg (show 0 ≤ Z D ω from le_min (nx ω)
        (add_nonneg (na ω) (Finset.sum_nonneg fun i _ => nw i ω)))]
      exact min_le_left ..
    filter_upwards [cover] with ω hw
    obtain ⟨D,hD⟩ := hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop D] with E he
    exact (min_eq_left (hD.trans (add_le_add_right
      (Finset.sum_le_sum_of_subset_of_nonneg he (fun i _ _ => nw i ω)) _))).symm
  refine le_of_tendsto ht (Eventually.of_forall fun D => ?_)
  have iw' (i : I) : Integrable (fun ω => W i (shift (v i) ω)) (law s) :=
    (measure_shift s _).integrable_comp_of_integrable (iw i)
  have hw (i : I) : (∫ ω, W i ω ∂law s) = ∫ ω, W i (shift (v i) ω) ∂law s := by
    have mp := measure_shift s (v i)
    rw [← integral_map mp.measurable.aemeasurable (f := W i)
      (by rw [mp.map_eq]; exact (iw i).aestronglyMeasurable),mp.map_eq]
  have hi := integrable_finsetSum D fun i _ => iw i
  apply (integral_mono (int D) (ia.add hi) (fun ω => min_le_right ..)).trans
  simp only [Pi.add_apply]
  rw [integral_add ia hi,integral_finsetSum D (fun i _ => iw i)]
  apply add_le_add_right
  simp_rw [hw]
  rw [← integral_finsetSum D (fun i _ => iw' i)]
  exact integral_mono_ae (integrable_finsetSum D fun i _ => iw' i) iy
    (cap.mono fun _ h => h D)

theorem disjoint_payments {I J : Type*} {S : Finset I}
    (owner : J → I) (f : J → ℝ)
    (h : ∀ i ∈ S, ∃ D : Finset J, (∀ j ∈ D, owner j = i) ∧ 1 ≤ ∑ j ∈ D, f j) :
    ∃ D : Finset J, (S.card:ℝ) ≤ ∑ j ∈ D, f j := by
  have obs (i : S) := h i i.prop
  choose D ho hp using obs
  have hd : (S.attach : Set S).PairwiseDisjoint D := by
    intro i _ j _ e
    exact Finset.disjoint_left.mpr fun t a b => e (Subtype.ext ((ho _ _ a).symm.trans (ho _ _ b)))
  refine ⟨S.attach.biUnion D,?_⟩
  exact (show (S.card:ℝ) ≤ ∑ j ∈ S.attach.biUnion D, f j from by
    rw [Finset.sum_biUnion hd]
    simpa only [Finset.sum_const,Finset.card_attach,nsmul_eq_mul,mul_one]
      using Finset.sum_le_sum (s := S.attach) (fun i _ => hp i))

theorem capacity {I J : Type*} {D : Finset I} {S : Finset J} (e : I → J)
    (P : I → Prop) [DecidablePred P] {C : ℝ} (hC : 0 ≤ C)
    (inside : ∀ i, P i → e i ∈ S)
    (unique : ∀ i, P i → ∀ j, P j → e i = e j → i = j) :
    (∑ i ∈ D, if P i then C else 0) ≤ S.card * C := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  exact Nat.cast_le.mpr (Finset.card_le_card_of_injOn e
    (fun i hi => inside i (Finset.mem_filter.mp hi).2)
    (fun i hi j hj => unique i (Finset.mem_filter.mp hi).2 j (Finset.mem_filter.mp hj).2))

end Toth
