module

public import Toth.Angles

/-! Translate and rotate the two possible exit collections, keeping both prescribed ends on the boundary. -/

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

variable {R : ℕ}

def plaza (n : ℕ) := hall (64*n) (32*n) 0
def rightBand (n : ℕ) := front (64*n) (16*n) 0

def bottomBand (n w : ℕ) :=
  south (64*n) (32*n) 0 ∩
    {x : Site | 32*(n:ℤ)-3*(w:ℤ) ≤ x.1 ∧ x.1 < 32*(n:ℤ)-2*w}
def topBand (n : ℕ) :=
  north (64*n) (32*n) 0 ∩ {x : Site | 16*(n:ℤ) < x.1 ∧ x.1 < 48*(n:ℤ)}

theorem right_sub (n : ℕ) : rightBand n ⊆ front (64*n) (32*n) 0 := by
  intro t
  simp [rightBand,front];omega

theorem turn_corner (s : ℝ) (hw : w ≤ n) (_hn : 0 < n) :
    mean s (plaza n) (low w) (rightBand n) ≤
      mean s (plaza n) (bottomBand n w) (topBand n) := by
  apply ((slide s (32*(n:ℤ),-(32*(n:ℤ)))).comp (rotate s (true,true) true)).mean_le
  · intro x hx
    simp [plaza,Frame.site,wall] at hx ⊢
    omega
  · intro x hx
    rw [low_iff] at hx
    simp [plaza,bottomBand,south,Frame.site,wall]
    omega
  intro x hx
  simp [plaza,topBand,north,rightBand,front,Frame.site,wall] at hx ⊢
  omega

theorem reflected (s : ℝ) (m R w : ℕ) :
    mean s (hall m R 0) (low w) (north m R 0) ≤
      mean s (hall m R 0) (south m R 0) (high w) := by
  rw [Reverse.mean_eq s _ (south ..)]
  apply (rotate s Frame.east false).mean_le
  · intro x hx
    simp [Frame.site,Frame.east,wall] at hx ⊢
    omega
  · intro x hx
    rw [low_iff] at hx
    simp [high_iff,Frame.site,Frame.east,wall]
    omega
  intro x hx
  simp [Frame.site,Frame.east,wall,north,south] at hx ⊢
  omega

theorem widen (s : ℝ) (k : R ≤ 16*n) (w : ℕ) :
    mean s (hall (64*n) R 0) (low w) (front (64*n) R 0) ≤
      mean s (plaza n) (low w) (rightBand n) := by
  apply (stay s).mean_le
  · intro x hx
    simp [plaza] at hx ⊢
    omega
  · intro x hx
    simp [plaza,low_iff] at hx ⊢
    omega
  intro x hx
  simp [plaza,rightBand,front] at hx ⊢
  omega

theorem extend_left (s : ℝ) (k : R ≤ m) (w a : ℕ) :
    mean s (hall a R 0) (low w) (high w) ≤ mean s (hall a m 0) (low w) (high w) := by
  apply (stay s).mean_le
  · intro x hx
    simp at hx ⊢
    omega
  · intro x hx
    simp [low_iff] at hx ⊢
    omega
  intro x hx
  simp [high_iff] at hx ⊢
  omega

theorem alternative (s : ℝ) (_hw : w ≤ n) (t : w*N ≤ n) (hj : j < N) :
    4*n ≤ screen n w j ∧ screen n w j ≤ 16*n ∧
    firstExit s n w j ≤
      mean s (hall (64*n) (screen n w j) 0) (low w) (north (64*n) (screen n w j) 0) +
      mean s (plaza n) (low w) (rightBand n) := by
  have t₁ := (Nat.mul_le_mul_left w hj).trans t
  rw [Nat.mul_succ] at t₁
  have a : 4*n ≤ screen n w j ∧ screen n w j ≤ 16*n := by
    unfold screen depth
    rw [show 8*w*j = 8*(w*j) by ring]
    omega
  exact ⟨a.1,a.2,(plus ..).trans (add_le_add le_rfl (widen s a.2 w))⟩

theorem places (k : R ≤ 32*n) : hall (64*n) R 0 ⊆ square (64*n) := by
  intro x hx
  rw [hall_iff] at hx
  rw [square_iff]
  omega

theorem gap_up (hn : 0 < n) (k : 4*n ≤ R) (m : ℕ) : Apart n (south m R 0) (north m R 0) := by
  rintro a ⟨_,_,e⟩ b ⟨_,_,d⟩
  exact ⟨(true,true),by change a.2 + 2*(n:ℤ)+2 ≤ b.2;omega⟩

theorem gap_right (_hn : 0 < n) (w : ℕ) : Apart n (bottomBand n w) (rightBand n) := by
  rintro a ⟨⟨_,_,e⟩,_⟩ b ⟨_,h,_⟩
  exact ⟨(true,true),by change a.2+2*(n:ℤ)+2 ≤ b.2;omega⟩

end Fan
end Tube
end Account
end Room
end Trace
end Toth
