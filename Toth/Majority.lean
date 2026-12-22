module

public import Toth.Alarms
public import Toth.Conditional

/-! Independence across separate boundaries, and a quantitative majority estimate. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Records
namespace Given

open Marks Function


variable {I : Type*} {s : ℝ} {F : Finset I} {E : I → Set Sample}
  {B : I → Finset Edge}

theorem independent_outside {A U : Set Sample} {J : Finset Edge}
    (m : MeasurableSet A) (n : MeasurableSet U) (a : OnEdges J (fun ω => ω ∈ A))
    (b : ∀ ω ξ : Sample, (∀ i e, e ∉ J → ω i e = ξ i e) → (ω ∈ U ↔ ξ ∈ U)) (s : ℝ) :
    (law s).real (A ∩ U) = (law s).real A * (law s).real U := by
  have v : uncurry (replace J) ⁻¹' (A ∩ U) = U ×ˢ A := by
    ext ⟨ω,ξ⟩
    have h := a (replace J ω ξ) ξ fun i e m => by simp [replace,m]
    have l := b (replace J ω ξ) ω fun i e m => by simp [replace,m]
    exact (and_congr (iff_of_eq h) l).trans and_comm
  rw [← (measure_replace s J).measureReal_preimage (m.inter n).nullMeasurableSet,
    v,pairLaw,measureReal_prod_prod,mul_comm]

theorem simultaneous (s : ℝ) (d : (↑F : Set I).PairwiseDisjoint B)
    (m : ∀ i ∈ F, MeasurableSet (E i)) (h : ∀ i ∈ F, OnEdges (B i) (fun ω => ω ∈ E i)) :
    (law s).real (⋂ i ∈ F, E i) = ∏ i ∈ F, (law s).real (E i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F k ih =>
    have y : F ⊆ insert i F := Finset.subset_insert ..
    have m' := fun j l => m j (y l)
    have h' := fun j l => h j (y l)
    have v : MeasurableSet (⋂ j ∈ F, E j) := MeasurableSet.biInter F.countable_toSet m'
    rw [Finset.prod_insert k,← ih (Set.Pairwise.mono y d) m' h',Finset.set_biInter_insert]
    apply independent_outside (m _ (Finset.mem_insert_self ..)) v (h _ (Finset.mem_insert_self ..))
    intro ω ζ e
    simp only [mem_iInter]
    refine forall_congr' fun j => forall_congr' fun l => iff_of_eq (h' _ l _ _ ?_)
    intro z f a
    exact e z f (Finset.disjoint_right.mp (d (Finset.mem_insert_self ..) (y l)
      (show i ≠ j by rintro rfl;exact k l)) a)

def bad (F : Finset I) (E : I → Set Sample) (ω : Sample) := F.filter fun i => ω ∈ E i

theorem majority (d : (↑F : Set I).PairwiseDisjoint B)
    (m : ∀ i ∈ F, MeasurableSet (E i)) (h : ∀ i ∈ F, OnEdges (B i) (fun ω => ω ∈ E i))
    (a : ∀ i ∈ F, (law s).real (E i) ≤ 1/16) :
    (law s).real {ω | F.card ≤ 2*(bad F E ω).card} ≤ (1/2:ℝ)^F.card := by
  let L := F.powerset.filter fun W => F.card ≤ 2*W.card
  have sub : {ω | F.card ≤ 2*(bad F E ω).card} ⊆ ⋃ W ∈ L, ⋂ i ∈ W, E i := by
    intro ω j
    refine mem_iUnion₂.mpr ⟨bad F E ω,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),j⟩,?_⟩
    exact mem_iInter₂.mpr fun _ l => (Finset.mem_filter.mp l).2
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  apply le_trans (b := ∑ _W ∈ L, (1/4:ℝ)^F.card)
  · refine Finset.sum_le_sum fun W j => ?_
    obtain ⟨y,r⟩ := Finset.mem_filter.mp j
    have k := Finset.mem_powerset.mp y
    rw [simultaneous s (Set.Pairwise.mono (show (↑W:Set I) ⊆ ↑F from k) d) (fun i l => m i (k l)) (fun i l => h i (k l))]
    refine (Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
      (fun i l => a i (k l))).trans ?_
    rw [Finset.prod_const,show (1/16:ℝ)=(1/4:ℝ)^2 by norm_num,← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) r
  rw [Finset.sum_const,nsmul_eq_mul]
  have le : L.card ≤ 2^F.card := by simpa using (Finset.card_filter_le
    F.powerset (fun W : Finset I => F.card ≤ 2*W.card))
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by positivity)) ?_
  push_cast
  rw [← mul_pow];norm_num
end Given
end Records
end Toth
