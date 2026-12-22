module

public import Toth.RefillCost
public import Toth.Shell

/-! Pick a disjoint set of walls without losing more than the local degree in the sum of gap deficits. -/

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


variable {X : Type*} [DecidableEq X] {U : Finset X} {R : X → X → Prop}
  {m : ℕ}

def sparse (U : Finset X) (R : X → X → Prop) (m : ℕ) :=
  ∀ x ∈ U, (U.filter fun y => x = y ∨ R x y).card ≤ m

theorem extract {U : Finset X} (sparseU : sparse U R m) (e : ∀ {x y}, R x y → R y x) (f : X → ℕ) :
    ∃ V ⊆ U, (↑V : Set X).Pairwise (fun x y => ¬R x y) ∧
      ∑ x ∈ U, f x ≤ m * ∑ x ∈ V, f x := by
  by_cases t : U.Nonempty
  · obtain ⟨x,h,k⟩ := Finset.exists_max_image U f t
    let P (y) := x = y ∨ R x y
    let Y := U.filter P
    let L := U.filter fun y => ¬ P y
    have s : L ⊆ U := Finset.filter_subset ..
    have miss : x ∉ L := fun w => (Finset.mem_filter.mp w).2 (.inl rfl)
    have m₀ : L.card < U.card := Finset.card_lt_card ⟨s,fun y => miss (y h)⟩
    have v : sparse L R m := fun i a =>
      (Finset.card_le_card (show L.filter (fun y => i = y ∨ R i y) ⊆ U.filter (fun y => i = y ∨ R i y) from
        fun _ z => Finset.mem_filter.mpr ((Finset.mem_filter.mp z).imp (fun t => s t) id))).trans (sparseU _ (s a))
    obtain ⟨V,c,r,d⟩ := extract v e f
    refine ⟨insert x V,Finset.insert_subset h (c.trans s),?_,?_⟩
    · intro i p j q ne
      rcases Finset.mem_insert.mp p with rfl|l <;> rcases Finset.mem_insert.mp q with rfl|o
      · contradiction
      · exact fun y => (Finset.mem_filter.mp (c o)).2 (.inr y)
      · exact fun y => (Finset.mem_filter.mp (c l)).2 (.inr (e y))
      exact r l o ne
    have b : ∑ i ∈ Y, f i ≤ m * f x := by
      refine (Finset.sum_le_sum fun i a => k i (Finset.mem_filter.mp a).1).trans ?_
      rw [Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (sparseU _ h)
    rw [Finset.sum_insert (fun a => miss (c a)),Nat.mul_add,← Finset.sum_filter_add_sum_filter_not U P f]
    exact Nat.add_le_add b d
  rw [Finset.not_nonempty_iff_eq_empty.mp t]
  exact ⟨∅,by simp⟩
termination_by U.card
decreasing_by exact m₀

def conflicts (A B : Finset Site) := ¬ Disjoint (walls A) (walls B)

theorem sides_eq (u : Separate W) (i : A ∈ W) (j : B ∈ W) (k : D ∈ W) (j₀ : A ≠ B)
    (k₀ : A ≠ D) {e : Edge} (a : e ∈ walls A) (b : e ∈ walls B) (g : e ∈ walls D) :
    B = D := by
  have x (S : Finset Site) (w : e ∈ walls S) : e.1 ∈ S ∨ tip e ∈ S := by
    obtain ⟨z,l,d⟩ := incident_mem.mp (Finset.mem_filter.mp w).1
    rcases d with rfl|rfl <;> simp [l]
  by_contra d
  have c (M N : Finset Site) (r : M ∈ W) (s : N ∈ W) (h : M ≠ N) (t) :
      t ∈ M → t ∈ N → False := fun l v => Finset.disjoint_left.mp (u r s h) l v
  have h₁ := c A B i j j₀
  have h₂ := c A D i k k₀
  have h₃ := c B D j k d
  rcases x A a with m|m <;> rcases x B b with n|n <;> rcases x D g with o|o <;>
    first | exact h₁ _ m n | exact h₂ _ m o | exact h₃ _ n o

theorem overlap (u : Separate W) (w : ∀ A ∈ W, (walls A).card + 1 ≤ m) :
    sparse W conflicts m := by
  intro A a
  let T := W.filter fun B => A = B ∨ conflicts A B
  let S := T.erase A
  have s (B) (h : B ∈ S) : A ≠ B ∧ B ∈ W ∧ ∃ e ∈ walls A, e ∈ walls B := by
    obtain ⟨j,n⟩ := Finset.mem_erase.mp h
    obtain ⟨g,e⟩ := Finset.mem_filter.mp n
    exact ⟨Ne.symm j,g,Finset.not_disjoint_iff.mp (e.resolve_left (Ne.symm j))⟩
  choose! x t r using (fun B h => (s B h).2.2)
  have l := Finset.card_le_card_of_injOn x (s := S) (t := walls A) (fun i k => t _ k)
    (fun B i D j k => sides_eq u a (s B i).2.1 (s D j).2.1 (s B i).1 (s D j).1
      (t _ i) (r _ i) (by rw [k];exact r _ j))
  have b : T.card ≤ S.card + 1 := by
    have h := Finset.pred_card_le_card_erase (s := T) (a := A)
    change _ ≤ S.card at h
    omega
  exact b.trans ((Nat.add_le_add_right l _).trans (w _ a))

theorem thinner (u : Separate W) (w : ∀ A ∈ W, (walls A).card + 1 ≤ m)
    (f : Finset Site → ℕ) :
    ∃ H ⊆ W, (↑H : Set (Finset Site)).PairwiseDisjoint walls ∧
      ∑ A ∈ W, f A ≤ m * ∑ A ∈ H, f A := by
  obtain ⟨H,l,r,t⟩ := extract (overlap u w) (fun h k => h k.symm) f
  exact ⟨_,l,fun _ i _ j d => not_not.mp (r i j d),t⟩

end Renewal
end Account
end Room
end Trace
end Toth
