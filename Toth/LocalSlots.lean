module

public import Toth.EnergyLaw

/-! Allocate intervals using only the degree at each new tick. The number of changed edges is unrestricted. -/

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


namespace Staging

variable {α : Type*} {I : Finset α} {R : α → Finset α} {F₀ : α → Finset U}

def Assignment (I : Finset α) (R : α → Finset α) (F₀ : α → Finset U)
    (a : ℝ) (N : ℕ) (f : α → ℕ) :=
  ∀ x ∈ I, f x < N ∧ clear (F₀ x) a (f x) ∧
    ∀ y ∈ I, y ∈ R x → x ≠ y → f x ≠ f y

theorem assign (R : α → Finset α) (F₀ : α → Finset U) (ha : 0 < a)
    (d : ∀ x ∈ I, ∀ y ∈ I, y ∈ R x → x ∈ R y)
    (b : ∀ x ∈ I, (F₀ x).card + (R x).card < N) :
    ∃ f, Assignment I R F₀ a N f := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [Assignment]⟩
  | @insert x S t ih =>
    have s : S ⊆ insert x S := Finset.subset_insert ..
    have i := Finset.mem_insert_self x S
    obtain ⟨f,j⟩ := ih (fun _ u _ v => d _ (s u) _ (s v)) (fun _ u => b _ (s u))
    let L := (Finset.range N).filter (clear (F₀ x) a)
    have l : ((R x).image f).card < L.card := by
      have y : N ≤ L.card + (F₀ x).card := enough _ ha _
      exact lt_of_le_of_lt Finset.card_image_le (by have := b x i;omega)
    obtain ⟨k,u,v⟩ := Finset.exists_mem_notMem_of_card_lt_card l
    obtain ⟨w,m⟩ := Finset.mem_filter.mp u
    have p : ∀ y ∈ R x, k ≠ f y := fun y q e => v (Finset.mem_image.mpr ⟨y,q,e.symm⟩)
    refine ⟨update f x k,?_⟩
    intro y h
    by_cases z : y = x
    · subst y
      rw [update_self]
      exact ⟨Finset.mem_range.mp w,m,fun l _ r e => by rw [update_of_ne (Ne.symm e)];exact p _ r⟩
    have yS := (Finset.mem_insert.mp h).resolve_left z
    rw [update_of_ne z]
    refine ⟨(j y yS).1,(j y yS).2.1,?_⟩
    intro l q r e
    by_cases gl : l = x
    · subst l
      rw [update_self]
      exact Ne.symm (p _ (d _ h _ i r))
    rw [update_of_ne gl]
    exact (j _ yS).2.2 l ((Finset.mem_insert.mp q).resolve_left gl) r e

structure Windows (I : Finset α) (R : α → Finset α) (F₀ : α → Finset U)
    (a : ℝ) (J : α → Set U) : Prop where
  measurable : ∀ x ∈ I, MeasurableSet (J x)
  size : ∀ x ∈ I, volume.real (J x) = a
  ends : ∀ x ∈ I, ∀ l ∈ J x, a ≤ l.val ∧ l.val+a ≤ 1
  gap : ∀ x ∈ I, ∀ u ∈ J x, ∀ v ∈ F₀ x, a ≤ |u.val-v.val|
  apart : ∀ x ∈ I, ∀ y ∈ I, y ∈ R x → x ≠ y → ∀ u ∈ J x, ∀ v ∈ J y, a ≤ |u.val-v.val|

theorem windows (R : α → Finset α) (F₀ : α → Finset U) (ha : 0 < a)
    (d : ∀ x ∈ I, ∀ y ∈ I, y ∈ R x → x ∈ R y)
    (b : ∀ x ∈ I, (F₀ x).card + (R x).card < N) (h : 4*N*a ≤ 1) :
    ∃ J, Windows I R F₀ a J := by
  obtain ⟨f,j⟩ := assign R F₀ ha d b
  have w (x : α) (i : x ∈ I) : 0 ≤ mid a (f x) ∧ mid a (f x) + 2*a ≤ 1 := by
    have k : (f x:ℝ)+1 ≤ N := by exact_mod_cast (j x i).1
    unfold mid
    exact ⟨by positivity,by nlinarith⟩
  let lo (x : I) : U := ⟨_,(w x x.property).1,by linarith [(w x x.property).2]⟩
  let hi (x : I) : U := ⟨mid a (f x)+a,add_nonneg (w x x.property).1 ha.le,
    by linarith [(w x x.property).2]⟩
  let J (x : α) := if t : x ∈ I then Icc (lo ⟨x,t⟩) (hi ⟨x,t⟩) else ∅
  have m (x) (i : x ∈ I) (y) (k : y ∈ J x) :
      mid a (f x) ≤ y.val ∧ y.val ≤ mid a (f x)+a := by
    unfold J at k;rw [dite_eq_left i] at k;exact k
  refine ⟨J,fun x i => ?_,fun x i => ?_,fun x i u g => ?_,fun x i u g v l => ?_,
    fun x i y t d e u g v l => ?_⟩
  · unfold J;rw [dite_eq_left i];exact measurableSet_Icc
  · unfold J
    rw [dite_eq_left i,measureReal_def,unitInterval.volume_Icc]
    simp [lo,hi,ha.le]
  · obtain ⟨p,q⟩ := m x i u g
    have t : a ≤ mid a (f x) := by
      unfold mid
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (f x)) ha.le]
    exact ⟨t.trans p,by linarith [(w x i).2]⟩
  · obtain ⟨p,q⟩ := m x i u g
    rcases le_abs.mp ((j x i).2.1 v l) with h|h
    · linarith [le_abs_self (u.val-v.val)]
    linarith [neg_le_abs (u.val-v.val)]
  obtain ⟨p,q⟩ := m x i u g
  obtain ⟨r,s⟩ := m y t v l
  rcases lt_or_gt_of_ne ((j x i).2.2 y t d e) with k|k
  · linarith [mid_step ha k,neg_le_abs (u.val-v.val)]
  linarith [mid_step ha k,le_abs_self (u.val-v.val)]

end Staging

end Renewal
end Account
end Room
end Trace
end Toth
