module

public import Toth.MarkInput
public import Toth.VarLimit

/-! Planar adaptive reading with marks and Poisson clocks as a single product experiment. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

open Slots

def select (D : Set Site) (ξ : Mask) : Mask := fun x => if x ∈ D then ξ x else false

theorem select_meas (D : Set Site) : Measurable (select D) :=
  Measurable.of_eval fun x => Measurable.ite (measurable_const.setOf) (measurable_pi_apply x)
    measurable_const

theorem select_univ (ξ : Mask) : select Set.univ ξ = ξ := by ext; simp [select]

def payout (s : ℝ) (D : Set Site) (B : Set ℕ) (X : Pay) (x : Site) (w : World) :=
  reward B X (plane s w.1) (select D w.2) x

theorem payout_meas (s : ℝ) (D : Set Site) (B : Set ℕ) (X : Pay) (x : Site) :
    Measurable (payout s D B X x) :=
  reward_meas (fun y => (measurable_plane s y).comp measurable_fst)
    ((select_meas D).comp measurable_snd) _ _ _

variable {s t C : ℝ} {X : Pay}

theorem reader_box (s : ℝ) (ht : 1 ≤ t) (L N : ℕ) (J A : Finset Site)
    (hc : 0 ≤ C) (hx : ∀ a n b M, |X a n b M| ≤ C) :
    Readers.Bounds (joint s t) (fun (a : ↥A) w =>
      reward (Iio N) X (box s L w.1) (select J w.2) a.val) := by
  let Y := fun (n : ℕ) (a : ↥A) (b : Combo (Switches s L n) J → Bool) =>
    reward (Iio N) X (boxed L (parts s) (keys b)) (lamps b) a.val
  refine Readers.Bounds.limit (μ := joint s t) (Y := fun n i w => Y n i (allBits s L n J w))
    (fun n i => (Measurable.of_discrete (f := Y n i)).comp (allBits_meas s L n J))
    (fun n i w => reward_bound hc hx (Iio N) (boxed L (parts s) (keys (allBits s L n J w)))
      (lamps (allBits s L n J w)) i.val) ?_ ?_
  · filter_upwards [(show MeasurePreserving Prod.fst (joint s t) (law s) from measurePreserving_fst).quasiMeasurePreserving.ae (boxed_match s L)] with w hw
    intro i
    filter_upwards [hw] with n h
    have hξ : lamps (allBits s L n J w) = select J w.2 := by
      ext x
      by_cases e : x ∈ J <;> simp [lamps,allBits,select,e]
    unfold Y
    rw [hξ,show keys (allBits s L n J w) = input s (bonds L) (bin n) w.1 from rfl,h]
  intro n
  obtain ⟨_,_,⟨d⟩⟩ := boxed_routing L (parts s) (parts_nodup s) n
  let _ : DecidableEq (Combo (Switches s L n) J) := @instDecidableEqSum (Switches s L n) ↥J _ _
  exact Readers.Bounds.input (G := Combo (Switches s L n) J) (I := ↥A)
    (priorBits s ht L n J) (allBits s L n J)
    (allBits_integral s ht L n J) (W := Y n)
    (T := fun i : ↥A => queries (J := J) d N i.val)
    (fun i => reward_reads (J := J) d N i.val X) (arcs_two (J := J) d N A)

theorem reader_volume (hs : 0 < s) (ht : 1 ≤ t) (N : ℕ) (D : Set Site) (A : Finset Site)
    (hc : 0 ≤ C) (hx : ∀ a n b M, |X a n b M| ≤ C) :
    Readers.Bounds (joint s t) (fun a : ↥A => payout s D (Iio N) X a.val) := by
  let J := fun L => (square L).filter (· ∈ D)
  refine Readers.Bounds.limit (Y := fun L (a : ↥A) (w : World) =>
    reward (Iio N) X (box s L w.1) (select (J L) w.2) a.val)
    (fun L a => reward_meas (fun y => (measurable_box s L y).comp measurable_fst)
      ((select_meas _).comp measurable_snd) _ _ _) (fun _ _ _ => reward_bound hc hx _ _ _ _) ?_
    (fun L => reader_box s ht L N (J L) A hc hx)
  filter_upwards [(show MeasurePreserving Prod.fst (joint s t) (law s) from measurePreserving_fst).quasiMeasurePreserving.ae (ae_regular s hs)] with w hw
  intro a
  apply reward_stable (stable_plane hw).2
  intro x
  filter_upwards [eventually_ge_atTop (span 0 x)] with L hL
  simp [J,select,within_square hL]

theorem payout_limit (D : Set Site) (X : Pay) (s : ℝ) (x : Site) (w : World) :
    ∀ᶠ N in atTop, payout s D (Iio N) X x w = payout s D Set.univ X x w := by
  by_cases k : ∃ n, Arc (plane s w.1) (select D w.2) x n
  · obtain ⟨n,h⟩ := k
    filter_upwards [eventually_gt_atTop n] with N hn
    exact (h.reward_eq (show n ∈ Iio N from hn) X).trans (h.reward_eq (mem_univ n) X).symm
  exact Eventually.of_forall fun N => (reward_zero (fun ⟨n,_,v⟩ => k ⟨n,v⟩) X).trans
    (reward_zero (fun ⟨n,_,v⟩ => k ⟨n,v⟩) X).symm

theorem reader_plane (hs : 0 < s) (ht : 1 ≤ t) (D : Set Site) (A : Finset Site)
    (hc : 0 ≤ C) (hx : ∀ a n b M, |X a n b M| ≤ C) :
    Readers.Bounds (joint s t) (fun a : ↥A => payout s D Set.univ X a.val) :=
  Readers.Bounds.limit (Y := fun N (a : ↥A) => payout s D (Iio N) X a.val)
    (fun _ a => payout_meas _ _ _ _ a.val) (fun _ _ _ => reward_bound hc hx _ _ _ _)
    (ae_of_all _ fun w i => payout_limit _ _ _ i.val w) (fun N => reader_volume hs ht N D A hc hx)

def trim (N : ℕ) (X : Pay) : Pay := fun a n b M =>
  if |X a n b M| ≤ N then X a n b M else 0

theorem payout_trim (s : ℝ) (D : Set Site) (X : Pay) (x : Site) (w : World) (N : ℕ) :
    payout s D Set.univ (trim N X) x w =
      if |payout s D Set.univ X x w| ≤ N then payout s D Set.univ X x w else 0 := by
  simp only [payout,reward,trim]
  split <;> simp

theorem reader_var (hs : 0 < s) (ht : 1 ≤ t) (D : Set Site) (A : Finset Site)
    (hx : ∀ a ∈ A, MemLp (payout s D Set.univ X a) 2 (joint s t)) :
    Readers.Var (joint s t) (fun w => ∑ a ∈ A, payout s D Set.univ X a w) ≤
      16 * ∑ a ∈ A, ∫ w, payout s D Set.univ X a w ^ 2 ∂joint s t := by
  simp only [← Finset.sum_coe_sort A]
  refine Readers.variance_dominated
    (Y := fun N (a : A) => payout s D Set.univ (trim N X) a.val)
    (Z := fun (a : A) w => |payout s D Set.univ X a.val w|)
    (X := fun a : A => payout s D Set.univ X a.val)
    (fun _ _ => payout_meas ..) (fun a => (hx a.val a.property).abs) ?_ ?_ ?_
  · intro n i
    refine ae_of_all _ fun w => ?_
    rw [payout_trim]
    split <;> simp
  · intro i
    refine ae_of_all _ fun w => ?_
    filter_upwards [eventually_ge_atTop ⌈|payout s D Set.univ X i.val w|⌉₊] with n hn
    rw [payout_trim,ite_eq_left (Nat.ceil_le.mp hn)]
  intro n
  apply reader_plane hs ht D A (Nat.cast_nonneg n)
  intro a m b M
  unfold trim
  split
  · assumption
  simp

end Marks
end Toth
