module

public import Toth.Breeze

/-! Planar separation for the two alternatives of the first-exit estimate. -/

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

namespace Tube

open Planar Grid

namespace Fan

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {r a b : Point} {U W : Set Site} {V : Point → ℕ → Set Site}
  {i j k l m h : ℕ}

  {y z v t : ℤ} {w N : ℕ} {u : Site}

theorem intercept {a b x y : Site} (f : Walk U a b) (g : Walk W x y)
    (left : ∀ p ∈ W, a.1 ≤ p.1 ∧ p.2 < b.2)
    (base : ∀ p ∈ U, y.1 ≤ p.1 ∧ x.2 < p.2) (e : a.2 ≤ y.2) :
    ∃ z ∈ U, z ∈ W := by
  by_contra! v
  obtain ⟨I,k⟩ := f.ray
  have h := k.const g (Set.disjoint_left.mpr v) (fun p a q b _ => by
    simp [Planar.side,gt,not_lt.mpr (left p a).1,(left p a).2,(left q b).2])
  rw [k.boundary (x := y) (fun p a => (base p a).1) (fun a => v _ a g.right),
    k.level (x := x) (fun p a q b => by simp [gt,(base _ a).2,(base _ b).2])] at h
  simp [gt,(left _ g.right).2,not_lt.mpr e] at h

theorem remove_ends {a b x y : Site} {S T : Set Site}
    (h : ∃ z ∈ insert a (insert b S), z ∈ insert x (insert y T))
    (e : a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y) (i : a ∉ T) (j : b ∉ T)
    (k : x ∉ S) (l : y ∉ S) (u : S ⊆ U) : ∃ z ∈ S, z ∈ T ∧ z ∈ U := by
  obtain ⟨z,h,f⟩ := h
  simp only [Set.mem_insert_iff] at h f
  have y : z ∈ S ∧ z ∈ T := by grind
  exact ⟨z,y.1,y.2,u y.1⟩

theorem angles {R : ℕ} (l : 3*w < R) (m : ℕ) :
    Forces (hall m R 0) (low w) (north m R 0) (south m R 0) (high w) (hall m R 0) := by
  intro a ha b hb x hx y hy da db dx dy S i T j f g
  rw [low_iff] at ha
  rw [high_iff] at hy
  obtain ⟨b₁,b₂,b₃⟩ := hb
  obtain ⟨x₁,x₂,x₃⟩ := hx
  refine remove_ends (intercept f g ?_ ?_ (by omega)) (by simp [Prod.ext_iff];omega)
    (mt (@j _) da) (mt (@j _) db) (mt (@i _) dx) (mt (@i _) dy) i
  · rintro p (rfl|rfl|k)
    · omega
    · omega
    have := hall_iff.mp (j k)
    omega
  rintro p (rfl|rfl|k)
  · omega
  · omega
  have := hall_iff.mp (i k)
  omega

theorem horizontal {R m : ℕ} (l : 3*w < R) (i : B ⊆ front m R 0)
    (j : C ⊆ south m R 0) (k : E ⊆ north m R 0) :
    Forces (hall m R 0) (low w) B C E (hall m R 0) := by
  intro a ha b hb x hx y hy da db dx dy S u T v f g
  rw [low_iff] at ha
  obtain ⟨b₁,b₂,b₃⟩ := i hb
  obtain ⟨x₁,x₂,x₃⟩ := j hx
  obtain ⟨y₁,y₂,y₃⟩ := k hy
  obtain ⟨p,e,d⟩ := cross g f (by
    rintro p (rfl|rfl|h)
    · omega
    · omega
    have := hall_iff.mp (v h)
    omega) (by
    rintro p (rfl|rfl|h)
    · omega
    · omega
    have := hall_iff.mp (u h)
    omega)
  exact remove_ends (a := a) (b := b) (x := x) (y := y) ⟨p,d,e⟩
    (by simp [Prod.ext_iff];omega) (mt (@v _) da) (mt (@v _) db) (mt (@u _) dx) (mt (@u _) dy) u

theorem separate (A : Set Site) (h : ∀ a ∈ A, 0 < a.1) (w : ℕ) :
    Disjoint (low w) A :=
  Set.disjoint_left.mpr fun _ l m => (h _ m).ne' (low_iff.mp l).1

end Fan
end Tube
end Account
end Room
end Trace
end Toth
