module

public import Toth.Bend

/-! Successive overlaps along one wall. Each comparison takes place in the original measure. -/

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

variable {L : ℕ}

def lower (w j : ℕ) : Set Site :=
  {u | u.1 = 0 ∧ (2*w*j:ℕ)-3*(w:ℤ) ≤ u.2 ∧ u.2 < (2*w*j:ℕ)-2*(w:ℤ)}

def upperBand (w j : ℕ) : Set Site :=
  {u | u.1 = 0 ∧ (2*w*j:ℕ)+2*(w:ℤ) < u.2 ∧ u.2 ≤ (2*w*j:ℕ)+3*(w:ℤ)}

def outerBox (n w L : ℕ) := hall (64*n) (32*n+2*w*L) 0

theorem upper_zero (w : ℕ) : upperBand w 0 = high w := by
  ext u
  simp [upperBand,high_iff]

theorem overlap (w j : ℕ) (m R : ℕ) :
    Forces (hall m R 0) (low w) (upperBand w j) (lower w (j+1)) (upperBand w (j+1))
      (hall m R 0) := by
  intro a ha b hb x hx y hy da db dx dy S i T l f g
  rw [low_iff] at ha
  simp only [upperBand,lower,mem_ofPred_eq,Nat.mul_succ] at hx hb hy
  obtain ⟨p,e,d⟩ := alternate f g (by
    rintro p (rfl|rfl|t)
    · omega
    · omega
    have := hall_iff.mp (i t)
    omega) (by
    rintro p (rfl|rfl|t)
    · omega
    · omega
    have := hall_iff.mp (l t)
    omega) (by omega) (by omega) (by omega)
  exact remove_ends (a := a) (b := b) (x := x) (y := y) ⟨p,e,d⟩
    (by simp [Prod.ext_iff];omega) (mt (@l _) da) (mt (@l _) db) (mt (@i _) dx) (mt (@i _) dy) i

theorem fresh (w j : ℕ) : Disjoint (low w) (lower w (j+1)) := by
  refine Set.disjoint_left.mpr fun x e t => ?_
  simp only [low_iff,lower,mem_ofPred_eq,Nat.mul_succ] at e t
  omega

theorem return_gap (w j : ℕ) : Apart w (lower w (j+1)) (upperBand w j) := by
  intro u a b h
  simp only [lower,upperBand,mem_ofPred_eq,Nat.mul_succ] at a h
  exact ⟨(true,true),by change u.2+2*(w:ℤ)+2 ≤ b.2;omega⟩

theorem shift_lower (s : ℝ) (k : j ≤ L) (n w : ℕ) :
    short s n w ≤ mean s (outerBox n w L) (lower w j) (upperBand w j) := by
  have a := Nat.mul_le_mul_left (2*w) k
  apply (slide s (0,((2*w*j:ℕ):ℤ))).mean_le
  · intro u t
    simp only [plaza,hall_iff] at t
    simp only [outerBox,hall_iff,Prod.fst_add,Prod.snd_add];omega
  · intro u t
    rw [low_iff] at t
    simp only [lower,outerBox,hall_iff,Prod.fst_add,Prod.snd_add,mem_ofPred_eq];omega
  intro u t
  rw [high_iff] at t
  simp only [upperBand,outerBox,hall_iff,Prod.fst_add,Prod.snd_add,mem_ofPred_eq];omega

theorem bounds (t : w*N = n) (L : ℕ) :
    outerBox n w L ⊆ square ((64*N+2*L)*w) := by
  intro u m
  rw [outerBox,hall_iff] at m
  rw [square_iff,show (64*N+2*L)*w = 64*n+2*w*L by rw [← t];ring]
  omega

def Chain (s : ℝ) (n w L : ℕ) (K : ℝ) :=
  ∀ j < L, Expenses s (outerBox n w L) (low w) (upperBand w j) (lower w (j+1))
    (upperBand w (j+1)) (outerBox n w L) K

def extent (s : ℝ) (n w L j : ℕ) := mean s (outerBox n w L) (low w) (upperBand w j)

theorem run (h : Chain s n w L K) (hw : 0 < w) (t : w*N = n)
    (e : ∀ j < L, Enough K d ((gain K d)^[j] x) z)
    (g : Grid.factor (64*N+2*L) * conductance s w ≤ d*z)
    (a : x*z ≤ short s n w) (o : 0 ≤ z) (j : ℕ) (f : j ≤ L) :
    (gain K d)^[j] x * z ≤ extent s n w L j ∧ (gain K d)^[j] x ≤ x := by
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply,extent,upper_zero]
    exact ⟨a.trans (extend_left s (Nat.le_add_right _ _) _ _),le_rfl⟩
  | succ j ih =>
    obtain ⟨b,v⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    exact ⟨(e j f).transfer (fresh w j) (overlap w j _ _) (h j f) b
      ((mul_le_mul_of_nonneg_right v o).trans (a.trans (shift_lower s f n w)))
      ((upper s (bounds t L) hw (return_gap w j)).trans g),(min_le_left ..).trans v⟩

end Fan
end Tube
end Account
end Room
end Trace
end Toth
