module

public import Toth.Preservation

/-! Disjoint intervals for all displaced names, avoiding arbitrary fixed times and matching the old order. -/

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

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

open Toth.Change
variable {c e : Layer} {F V : Finset Edge} {u t : Tick}
  {T : Finset U} {n N : ℕ} {a r : ℝ}

def mid (a : ℝ) (j : ℕ) := (4*j+2)*a

theorem mid_step (h : 0 < a) {i j : ℕ} (l : i < j) :
    mid a i + 4*a ≤ mid a j := by
  have k : (i:ℝ) + 1 ≤ j := by exact_mod_cast l
  unfold mid
  nlinarith

def clear (T : Finset U) (a : ℝ) (j : ℕ) := ∀ x ∈ T, 2*a ≤ |mid a j - x.val|

theorem enough (T : Finset U) (h : 0 < a) (N : ℕ) :
    N ≤ ((Finset.range N).filter (clear T a)).card + T.card := by
  let O := (Finset.range N).filter fun j => ¬ clear T a j
  have f : ∀ i ∈ O, ∃ x ∈ T, |mid a i - x.val| < 2*a := by
    intro i k
    simpa only [clear,not_forall,not_le,exists_prop] using (Finset.mem_filter.mp k).2
  choose! y g m using f
  have u : InjOn y (↑O : Set ℕ) := by
    intro i hi j hj e
    obtain ⟨k,l⟩ := abs_lt.mp (m i hi)
    obtain ⟨s,t⟩ := abs_lt.mp (m j hj)
    rw [e] at k l
    rcases lt_trichotomy i j with w|w|w
    · linarith [mid_step h w]
    · exact w
    linarith [mid_step h w]
  have b := Finset.card_le_card_of_injOn y (t := T) (fun i k => g i k) u
  have r := Finset.card_filter_add_card_filter_not (s := Finset.range N) (clear T a)
  change _ + O.card = _ at r
  rw [Finset.card_range] at r
  omega

structure Rack (a : ℝ) (T S : Finset U) (J : U → Set U) : Prop where
  measurable : ∀ x, MeasurableSet (J x)
  size : ∀ x ∈ S, volume.real (J x) = a
  ends : ∀ x ∈ S, ∀ u ∈ J x, a ≤ u.val ∧ u.val+a ≤ 1
  gap : ∀ x ∈ S, ∀ u ∈ J x, ∀ y ∈ T, a ≤ |u.val-y.val|
  order : ∀ x ∈ S, ∀ y ∈ S, x < y → ∀ u ∈ J x, ∀ v ∈ J y, u.val+a ≤ v.val

theorem rack (T S : Finset U) (h : 0 < a) (l : T.card + S.card ≤ N)
    (v : 4*N*a ≤ 1) : ∃ J, Rack a T S J := by
  let O := (Finset.range N).filter (clear T a)
  have b : S.card ≤ O.card := by
    have e := enough T h N
    change N ≤ O.card + _ at e
    omega
  let pos (x : S) : ℕ := O.orderEmbOfFin rfl (Fin.castLE b ((S.orderIsoOfFin rfl).symm x))
  have m (x) : pos x < N ∧ clear T a (pos x) := by
    obtain ⟨z,g⟩ := Finset.mem_filter.mp (show pos x ∈ O from O.orderEmbOfFin_mem rfl _)
    exact ⟨Finset.mem_range.mp z,g⟩
  have u : StrictMono pos := by
    intro x y e
    exact (O.orderEmbOfFin rfl).strictMono ((S.orderIsoOfFin rfl).symm.strictMono e)
  have w (x : S) : 0 ≤ mid a (pos x) ∧ mid a (pos x) + 2*a ≤ 1 := by
    have k : (pos x:ℝ)+1 ≤ N := by exact_mod_cast (m x).1
    unfold mid
    exact ⟨by positivity,by nlinarith⟩
  let lo (x : S) : U := ⟨_,(w x).1,by linarith [(w x).2]⟩
  let hi (x : S) : U := ⟨mid a (pos x)+a,add_nonneg (w x).1 h.le,by linarith [(w x).2]⟩
  let J (x : U) := if t : x ∈ S then Icc (lo ⟨x,t⟩) (hi ⟨x,t⟩) else ∅
  have range (x) (i : x ∈ S) (y) (k : y ∈ J x) : mid a (pos ⟨x,i⟩) ≤ y.val ∧
      y.val ≤ mid a (pos ⟨x,i⟩)+a := by
    unfold J at k
    rw [dite_eq_left i] at k;exact k
  refine ⟨J,fun x => ?_,fun x i => ?_,fun x i y k => ?_,fun x i y k z j => ?_,
    fun x i y j l t f r g => ?_⟩
  · unfold J;split <;> measurability
  · unfold J
    rw [dite_eq_left i,measureReal_def,unitInterval.volume_Icc]
    simp [lo,hi,h.le]
  · obtain ⟨p,q⟩ := range x i y k
    have e : a ≤ mid a (pos ⟨x,i⟩) := by
      unfold mid
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (pos ⟨x,i⟩)) h.le]
    exact ⟨e.trans p,by linarith [(w ⟨x,i⟩).2]⟩
  · obtain ⟨p,q⟩ := range x i y k
    rcases le_abs.mp ((m ⟨x,i⟩).2 _ j) with e|e
    · linarith [le_abs_self (y.val-z.val)]
    linarith [neg_le_abs (y.val-z.val)]
  · have e := mid_step h (u (show (⟨x,i⟩ : S) < ⟨y,j⟩ from l))
    linarith [(range x i t f).2,(range y j r g).1]
end Renewal
end Account
end Room
end Trace
end Toth
