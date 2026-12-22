module

public import Toth.KeepGaps

/-! Simultaneous truncation for weighted counts of pairs of paths. -/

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

namespace Renewal
namespace KeyEdit

open Toth.Trace.Pace ProbabilityTheory

variable {s : ℝ} {A D : Finset Site} {C : Set Site} {ω ξ : Sample}
  {p v : Score} {x y : Point} {u : Key} {i m n h j : ℕ} {e : Edge}
  {a b : ℝ≥0∞} {t : Pace.Times} {π : Equiv.Perm ℕ}


variable {Z Y : Finset Key} {f : Sample → Point × Point → ℝ≥0∞}


def transform (u : Key) (π : Rename) := Prod.map (move u π) (move u π)

theorem transform_inj (u : Key) (π : Rename) : Injective (transform u π) :=
  (move_inj u π).prodMap (move_inj u π)

def Editable (Z : Finset Key) (h m : ℕ) (f : Sample → Point × Point → ℝ≥0∞) :=
  ∀ u ∈ Z, ∀ ω z, f ω z ≠ 0 → h ≤ sizeAt ω u →
    ∃ π ∈ optionsFor (sizeAt ω u) m, f ω z ≤ f (reduce ω u m π) (transform u π z)

def short (Z : Finset Key) (h : ℕ) (ω : Sample) := ∀ u ∈ Z, sizeAt ω u < h

def total (f : Sample → Point × Point → ℝ≥0∞) (ω : Sample) := ∑' z, f ω z

def clip (Z : Finset Key) (h : ℕ) (p : Score) : Score :=
  fun ω => if short Z h ω then p ω else 0

theorem known_size (u : Key) : Measurable fun ω => sizeAt ω u :=
  ((measurable_pi_apply u.2).comp (measurable_pi_apply u.1)).fst

theorem known_clip (Z : Finset Key) (h : ℕ) (e : Measurable p) :
    Measurable (clip Z h p) := by
  refine Measurable.ite (measurableSet_setOfPred.mpr ?_) e measurable_const
  exact Measurable.forall fun u => Measurable.forall fun _ =>
    measurableSet_setOfPred.mp (measurableSet_lt (known_size _) measurable_const)

theorem shortened (t : u ∉ Z) (r : short Z h ω) (w : m < h) (π : Rename) :
    short (insert u Z) h (reduce ω u m π) := by
  intro v l
  rcases Finset.mem_insert.mp l with rfl|l
  · simp [sizeAt,reduce,w]
  unfold sizeAt reduce
  rw [put_fixed (w := v) (by rintro rfl;contradiction)]
  exact r v l

theorem slice (g : Editable (insert u Z) h m f) (t : u ∉ Z)
    (r : short Z h ω) (b : h ≤ sizeAt ω u) (w : m < h) :
    total f ω ≤ ∑ π ∈ optionsFor (sizeAt ω u) m,
      clip (insert u Z) h (total f) (reduce ω u m π) := by
  simp only [clip,shortened t r w,ite_true]
  refine le_trans (b := ∑' z, ∑ π ∈ optionsFor (sizeAt ω u) m,
    f (reduce ω u m π) (transform u π z)) (tsum_le_tsum fun z => ?_) ?_
  · by_cases e : f ω z = 0
    · rw [e];exact bot_le
    obtain ⟨π,l,v⟩ := g _ (Finset.mem_insert_self ..) ω z e b
    exact v.trans (Finset.single_le_sum (f := fun π => f (reduce ω u m π) (transform u π z)) (fun _ _ => bot_le) l)
  rw [Summable.tsum_finsetSum (f := fun π z => f (reduce ω u m π) (transform u π z))
    (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_le_sum fun π _ => ?_
  exact Summable.tsum_le_tsum_of_inj _ (transform_inj u π) (fun _ _ => bot_le)
    (fun _ => le_rfl) CompleteLattice.summable CompleteLattice.summable

theorem step (hs : 0 < s) (w : m < h) (t : u ∉ Z)
    (a : Measurable (total f)) (g : Editable (insert u Z) h m f) :
    (∫⁻ ω, clip Z h (total f) ω ∂law s) ≤ (1 + price s h m) *
      ∫⁻ ω, clip (insert u Z) h (total f) ω ∂law s := by
  let p : Score := fun ω => if h ≤ sizeAt ω u then clip Z h (total f) ω else 0
  have y : Measurable p :=
    Measurable.ite (measurableSet_le measurable_const (known_size _)) (known_clip Z h a)
      measurable_const
  have b := known_clip (insert u Z) h a
  have d : clip Z h (total f) = fun ω => clip (insert u Z) h (total f) ω + p ω := by
    funext ω
    simp only [clip,p,short,Finset.forall_mem_insert]
    by_cases e : h ≤ sizeAt ω u
    · simp [e,not_lt_of_ge e]
    simp [e,lt_of_not_ge e]
  rw [d,lintegral_add_left b,add_mul,one_mul]
  refine add_le_add_right (shave hs y b u ?_) _
  intro ω hω
  unfold p at hω ⊢
  split
  next l =>
    rw [ite_eq_left l] at hω
    unfold clip at hω
    split at hω
    next e => exact ⟨l,by rw [clip,ite_eq_left e];exact slice g t e l w⟩
    contradiction
  next l => exact (hω (ite_eq_right l)).elim

theorem truncate (hs : 0 < s) (w : m < h) (a : Measurable (total f)) (g : Editable Z h m f) :
    (∫⁻ ω, total f ω ∂law s) ≤ (1 + price s h m)^Z.card *
      ∫⁻ ω, clip Z h (total f) ω ∂law s := by
  induction Z using Finset.induction_on with
  | empty => simp [clip,short]
  | @insert u Z t ih =>
    have j := ih fun i b => g _ (Finset.mem_insert_of_mem b)
    rw [Finset.card_insert_of_notMem t,pow_succ,mul_assoc]
    exact j.trans (mul_le_mul_of_nonneg_left (step hs w t a g) bot_le)
end KeyEdit
end Renewal
end Account
end Room
end Trace
end Toth
