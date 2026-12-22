module

public import Toth.Elbow

/-! The short return required to initiate long passages, with only local price bounds and a flux ratio as inputs. -/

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
  {c : Site → I} {x y p q : Point} {R T : Log} {n : ℕ} {P Q : Route}

  {r a b : Point} {U W : Set Site} {V : Point → ℕ → Set Site}
  {i j k l m h : ℕ}

  {y v t : ℤ} {w N : ℕ} {u : Site}

variable {R : ℕ} {K d x z : ℝ}

def gain (K d x : ℝ) := min x (x*x / (128*K*(d+8)))

def Enough (K d x z : ℝ) :=
  0 < K ∧ 0 ≤ d ∧ 0 < x ∧ 1 ≤ z ∧ 512 ≤ x*z ∧ 1024*K*(d+8) ≤ x*x*z

theorem gain_pos (hk : 0 < K) (hd : 0 ≤ d) (hx : 0 < x) : 0 < gain K d x :=
  lt_min hx (by positivity)

theorem Enough.transfer (e : Enough K d x z)
    (l : Disjoint A C) (f : Forces D A B C E D) (t : Expenses s D A B C E D K)
    (a : x*z ≤ mean s D A B) (b : x*z ≤ mean s D C E) (c : mean s D C B ≤ d*z) :
    gain K d x * z ≤ mean s D A E := by
  obtain ⟨u,v,w,o,g,h⟩ := e
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (zero_le_one.trans o)).trans
    (connect l f t u w w v o g g h a b c)

def Hinge (s : ℝ) (n w : ℕ) (K : ℝ) :=
  Expenses s (plaza n) (low w) (rightBand n) (bottomBand n w) (topBand n) (plaza n) K ∧
    ∀ R, 4*n ≤ R → R ≤ 32*n →
      Expenses s (hall (64*n) R 0) (low w) (north (64*n) R 0)
        (south (64*n) R 0) (high w) (hall (64*n) R 0) K

def short (s : ℝ) (n w : ℕ) := mean s (plaza n) (low w) (high w)

theorem Hinge.angled (h : Hinge s n w K) (hn : 0 < n) (hw : w ≤ n)
    (l : 4*n ≤ R) (r : R ≤ 32*n)
    (e : Enough K d x z) (g : Grid.factor 64 * conductance s n ≤ d*z)
    (a : x*z ≤ mean s (hall (64*n) R 0) (low w) (north (64*n) R 0)) :
    gain K d x * z ≤ short s n w := by
  refine le_trans ?_ (extend_left s r w (64*n))
  exact e.transfer (separate (south (64*n) R 0) (fun _ t => t.1) w) (angles (by omega) _) (h.2 R l r)
    a (a.trans (reflected ..)) ((upper s (places r) hn (gap_up hn l _)).trans g)

theorem Hinge.across (h : Hinge s n w K) (hn : 0 < n) (hw : w ≤ n)
    (e : Enough K d x z) (g : Grid.factor 64 * conductance s n ≤ d*z)
    (a : x*z ≤ mean s (plaza n) (low w) (rightBand n)) :
    gain K d x * z ≤ mean s (plaza n) (low w) (north (64*n) (32*n) 0) := by
  have l : bottomBand n w ⊆ south (64*n) (32*n) 0 := inter_subset_left
  have t : topBand n ⊆ north (64*n) (32*n) 0 := inter_subset_left
  refine le_trans ?_ (mono (Subset.refl _) t s (plaza n))
  exact e.transfer (separate _ (fun _ t => (l t).1) _) (horizontal (by omega) (right_sub n) l t)
    h.1 a (a.trans (turn_corner s hw hn))
    ((upper s (places le_rfl) hn (gap_right hn w)).trans g)

theorem Hinge.start (h : Hinge s n w K) (hn : 0 < n) (hw : w ≤ n)
    (t : w*N ≤ n) (j₀ : j < N)
    (e : Enough K d x z) (e' : Enough K d (gain K d x) z)
    (g : Grid.factor 64 * conductance s n ≤ d*z) (a : 2*(x*z) ≤ firstExit s n w j) :
    gain K d (gain K d x) * z ≤ short s n w := by
  obtain ⟨l,r,v⟩ := alternative s hw t j₀
  rcases le_total (x*z) (mean s (plaza n) (low w) (rightBand n)) with b|b
  · exact h.angled hn hw (by omega) le_rfl e' g (h.across hn hw e g b)
  exact h.angled hn hw l (by omega) e' g
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (zero_le_one.trans e.2.2.2.1)).trans
      (by linarith only [a,v,b]))

def seed (N : ℕ) : ℝ := 1/(512*N)

theorem initial (h : Hinge s n w K) (hn : 0 < n) (hw : 0 < w) (hN : 0 < N)
    (t : w*N = n) (a : 2 * Grid.factor 64 * flux s n ≤ N * flux s (64*n))
    (e : Enough K d (seed N) (conductance s (64*n)))
    (e' : Enough K d (gain K d (seed N)) (conductance s (64*n)))
    (g : Grid.factor 64 * conductance s n ≤ d * conductance s (64*n)) :
    gain K d (gain K d (seed N)) * conductance s (64*n) ≤ short s n w := by
  obtain ⟨j,r,l⟩ := exit_exists s t.le hN hn hw a
  have f : w ≤ n := by rw [← t];exact Nat.le_mul_of_pos_right _ hN
  refine h.start hn f t.le r e e' g (le_trans (le_of_eq ?_) l)
  rw [seed,conductance,← t]
  push_cast
  field_simp
  ring

end Fan
end Tube
end Account
end Room
end Trace
end Toth
