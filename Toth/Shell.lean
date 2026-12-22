module

public import Toth.Majority
public import Toth.Stages

/-! Independent perimeter tests, volume estimates and stability under edits in a smaller shell. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Account

open Slots Slots.Cuts MeasureTheory Wiring Records Records.Given
open scoped ENNReal

namespace Shell

open Filter Real

variable {A M D : Finset Site} {F : Finset Edge} {ω ξ ζ : Sample} {i m n h d : ℕ}
  {s a b : ℝ} {C : Set Site} {L : Finset (Finset Site)}

def Bound (s : ℝ) (F : Finset Edge) (n : ℕ) (ω : Sample) :=
  ∀ i < pieces s, Capped F n (ω i)

def Clean (s : ℝ) (n : ℕ) (a : ℝ) (M : Finset Site) (ω : Sample) :=
  ∀ i < pieces s, Spaced (walls M) n a (ω i)

def failed (s : ℝ) (n : ℕ) (a : ℝ) (M : Finset Site) := {ω | ¬ Clean s n a M ω}

theorem clean_meas (s : ℝ) (n : ℕ) (a : ℝ) (M : Finset Site) :
    MeasurableSet {ω | Clean s n a M ω} :=
  (Measurable.forall fun i => Measurable.forall fun _ =>
    measurableSet_setOfPred.mp ((spaced_meas _ _ _).preimage (measurable_pi_apply i))).setOf

theorem bound_meas (s : ℝ) (n : ℕ) (F : Finset Edge) :
    MeasurableSet {ω | Bound s F n ω} :=
  (Measurable.forall fun i => Measurable.forall fun _ => Measurable.forall fun e =>
    Measurable.forall fun _ => measurableSet_setOfPred.mp (measurableSet_le
      ((measurable_pi_apply e).comp (measurable_pi_apply i)).fst measurable_const)).setOf

theorem Clean.copy (h : Clean s n a M ω) (e : ∀ i, Fixed (walls M) (ω i) (ξ i)) :
    Clean s n a M ξ :=
  fun i l => (h i l).fixed (e i)

theorem failed_local (s : ℝ) (n : ℕ) (a : ℝ) (M : Finset Site) :
    OnEdges (walls M) (fun ω => ω ∈ failed s n a M) :=
  fun _ _ e => propext (not_congr (Iff.intro (fun k => Clean.copy k e)
    (fun k => Clean.copy k (fun i t l => (e i t l).symm))))

theorem failed_bound (ha : 0 ≤ a) (s : ℝ) (n : ℕ) (M : Finset Site) :
    (law s).real (failed s n a M) ≤ pieces s * (((walls M).card * (n:ℝ))^2 * (2*a)) := by
  let E := {c | ¬Spaced (walls M) n a c}
  have t : failed s n a M ⊆ ⋃ i ∈ Finset.range (pieces s), (fun ω : Sample => ω i) ⁻¹' E := by
    intro ω h
    by_contra e
    exact h fun i l => by_contra fun y => e (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr l,y⟩)
  refine (measureReal_mono t (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  apply le_trans (b := ∑ _i ∈ Finset.range (pieces s), ((walls M).card * (n:ℝ))^2 * (2*a))
  · refine Finset.sum_le_sum fun i _ => ?_
    have u : MeasurePreserving (fun ω : Sample => ω i) (law s) (layerLaw s) :=
      measurePreserving_eval_infinitePi _ i
    rw [u.measureReal_preimage (s := E) (spaced_meas (walls M) n a).compl.nullMeasurableSet]
    exact spacing_loss ha ..
  simp

theorem failure (ha : 0 ≤ a)
    (d : (↑L : Set (Finset Site)).PairwiseDisjoint walls)
    (e : ∀ M ∈ L, pieces s * (((walls M).card * (n:ℝ))^2 * (2*a)) ≤ 1/16) :
    (law s).real {ω | L.card ≤ 2*(bad L (failed s n a) ω).card} ≤ (1/2:ℝ)^L.card :=
  majority d (fun _ _ => (clean_meas ..).compl) (fun M _ => failed_local s n a M)
    (fun M h => (failed_bound ha s n M).trans (e M h))

theorem Bound.mono {F' : Finset Edge} (k : Bound s F n ω) (i : F' ⊆ F) (l : n ≤ h) :
    Bound s F' h ω := fun _ r _ y => (k _ r _ (i y)).trans l

theorem Clean.credit (k : Clean s n a M ω) (l : Bound s (walls M) n ω)
    (ha : 0 < a) (ha' : a ≤ 1) (r : 0 < (rate s:ℝ)) (hb : 0 ≤ b)
    (cost : (h:ℝ)*h ≤ b * ((rate s:ℝ)*a)) : Cue.Credit (windows s M ω) b h := by
  intro i j
  have u := Finset.mem_range.mp i.property
  have f : (rate s:ℝ)*a ≤ mass s (windows s M ω i j) :=
    mul_le_mul_of_nonneg_left ((k i u).width (l i u) ha ha' j) r.le
  exact ⟨(mul_pos r ha).trans_le f,cost.trans (mul_le_mul_of_nonneg_left f hb)⟩

theorem small (k : Bound s (core M) n (replace (core M) ω ζ)) :
    Cue.Small (Cue.summary s M ω ζ) ((1+(core M).card)*n) := by
  have t (i : Block s) : Capped (core M) n (ζ i) :=
    (k i (Finset.mem_range.mp i.property)).fixed (fun _ f => (fixed_inside M ω ζ i _ f).symm)
  constructor
  · intro i e
    refine (t i e e.property).trans ?_
    rw [add_mul,one_mul];omega
  intro z
  rw [Cue.line,List.length_map]
  exact (List.length_filter_le ..).trans ((t z.1).size.trans
    (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))

def usable (s : ℝ) (n : ℕ) (a : ℝ) (L : Finset (Finset Site)) (ω : Sample) :=
  L.filter fun M => Clean s n a M ω

theorem tally (s : ℝ) (n : ℕ) (a : ℝ) (L : Finset (Finset Site)) (ω : Sample) :
    (usable s n a L ω).card + (bad L (failed s n a) ω).card = L.card := by
  have e : bad L (failed s n a) ω = L.filter (fun M => ¬ Clean s n a M ω) := by
    unfold bad
    exact Finset.filter_congr fun _ _ => Iff.rfl
  rw [e]
  exact Finset.card_filter_add_card_filter_not (s := L) (fun M => Clean s n a M ω)

theorem usable_meas (s : ℝ) (n : ℕ) (a : ℝ) (L : Finset (Finset Site)) :
    Measurable (usable s n a L) := by
  apply measurable_to_countable'
  intro S
  have h : Measurable (fun ω => ∀ M, M ∈ usable s n a L ω ↔ M ∈ S) := by
    simp only [usable,Finset.mem_filter]
    exact Measurable.forall fun M => Measurable.iff
      (measurable_const.and (measurableSet_setOfPred.mp (clean_meas s n a M))) measurable_const
  change MeasurableSet {ω | usable s n a L ω = S}
  simp_rw [Finset.ext_iff]; exact h.setOf

def spoilt (L : Finset (Finset Site)) (A : Finset Site) :=
  L.filter fun M => ¬ Disjoint (walls M) (core A)

theorem remaining (e : ∀ i e, e ∉ core A → ω i e = ξ i e)
    (s : ℝ) (n : ℕ) (a : ℝ) (L : Finset (Finset Site)) :
    (usable s n a L ω).card ≤ (usable s n a L ξ).card + (spoilt L A).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro M m
  obtain ⟨j,h⟩ := Finset.mem_filter.mp m
  by_cases k : Disjoint (walls M) (core A)
  · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨j,h.copy fun i f t =>
      e i _ (Finset.disjoint_left.mp k t)⟩))
  exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨j,k⟩))

end Shell
end Account
end Room
end Trace
end Toth
