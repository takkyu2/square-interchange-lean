module

public import Toth.InteriorTail

/-! Pigeonhole estimate across successive length scales of a time interval and disjoint blocks of radii. -/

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

open Toth.Change Shell

variable {i j h N m n b d : ℕ} {I J : Set U} {q a a' : ℝ} {E : Finset Edge}
  {R B₀ U₀ X₀ : ℝ} {G : Group} {c : Layer} {S : Set Sample}


theorem jump_sum {f : ℕ → ℕ} {P : Finset ℕ} (z : Monotone f)
    (e : ∀ r ∈ P, r < N) :
    ∑ r ∈ P, (f (r+1)-f r) ≤ f N := by
  refine (Finset.sum_le_sum_of_subset (show P ⊆ Finset.range N from
    fun r t => Finset.mem_range.mpr (e r t))).trans ?_
  clear e
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have g : f N ≤ f (N+1) := z (Nat.le_succ N)
    change _ ≤ f (N+1)
    omega

structure Blocks (P : ℕ → Finset ℕ) (r : ℕ → ℕ) (N h b : ℕ) : Prop where
  mono : Monotone r
  inside : ∀ j < N, ∀ i ∈ P j, r j ≤ i ∧ i < r (j+1)
  enough : ∀ j < N, h*b ≤ (P j).card

variable {P : ℕ → Finset ℕ} {r : ℕ → ℕ} {f : ℕ → ℕ → ℕ}

theorem Blocks.expand (z : Blocks P r N h b)
    (l : ∀ j, Monotone (f j)) (hb : 0 < b) (j : ℕ) (hj : j < N)
    (e : ∀ i ∈ P j, f j i ≤ b*(f (j+1) (i+1)-f (j+1) i)) :
    h*f j (r j) ≤ f (j+1) (r (j+1)) := by
  have u := jump_sum (l (j+1)) (fun i w => (z.inside _ hj i w).2)
  apply le_of_mul_le_mul_left _ hb
  calc
    b*(h*f j (r j)) = h*b*f j (r j) := by ring
    _ ≤ (P j).card*f j (r j) := Nat.mul_le_mul_right _ (z.enough _ hj)
    _ = ∑ _ ∈ P j, f j (r j) := by simp
    _ ≤ ∑ i ∈ P j, b*(f (j+1) (i+1)-f (j+1) i) :=
      Finset.sum_le_sum fun i w => (l j (z.inside _ hj i w).1).trans (e i w)
    _ ≤ _ := by rw [← Finset.mul_sum];exact Nat.mul_le_mul_left b u

theorem Blocks.select (z : Blocks P r N h b) (o : Monotone f)
    (l : ∀ j, Monotone (f j)) (hb : 0 < b)
    (k : n ≤ f 0 (r 0)) (large : f N (r N) < h^N * n) :
    ∃ j < N, ∃ i ∈ P j, b*(f (j+1) (i+1)-f (j+1) i) < f j i ∧ n ≤ f j i := by
  by_contra! w
  have g : ∀ j ≤ N, h^j * n ≤ f j (r j) ∧ n ≤ f j (r j) := by
    intro j hj
    induction j with
    | zero => simpa
    | succ j ih =>
      obtain ⟨t,v⟩ := ih (by omega)
      have a := z.mono (Nat.le_succ j)
      refine ⟨?_,v.trans ((o (Nat.le_succ j) _).trans (l _ a))⟩
      rw [pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left _ t).trans (z.expand l hb _ hj fun i u =>
        le_of_not_gt fun g => (w _ hj i u g).not_ge (v.trans (l j (z.inside _ hj i u).1)))
  exact large.not_ge (g N le_rfl).1

end Renewal
end Account
end Room
end Trace
end Toth
