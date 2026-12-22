module

public import Toth.BarWalk

/-! For each complete stroke, take the part between the two prescribed levels. No monotonicity inside the stroke is assumed. -/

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

namespace Course

namespace Bars

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}

variable {v w t : List Site} {R : ℕ} {B₀ : Bar} {P₀ Q₀ : List Bar}

variable {m : ℕ} {t₀ : ℤ}

theorem width (l : j ≤ 64) (e : x ∈ lane n j b) :
    (b.place-65)*n < transverse b x ∧ transverse b x < (b.place+65)*n := by
  have h := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ 64 by omega) (Int.natCast_nonneg n)
  obtain ⟨a,d⟩ := e
  rw [sub_mul,add_mul]
  omega

theorem outside_lo (l : j ≤ 64) (e : x ∈ lane n j b) (t : b.place+65 ≤ -(m:ℤ)) :
    transverse b x < -((m*n:ℕ):ℤ) := by
  have w := (width l e).2.trans_le (mul_le_mul_of_nonneg_right t (Int.natCast_nonneg n))
  rwa [Nat.cast_mul,← neg_mul]

theorem outside_hi (l : j ≤ 64) (e : x ∈ lane n j b) (t : (m:ℤ) ≤ b.place-65) :
    ((m*n:ℕ):ℤ) < transverse b x := by
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right t (Int.natCast_nonneg n)).trans_lt (width l e).1

theorem between (l : j ≤ 64) (e : x ∈ lane n j b) (t : -(m:ℤ) ≤ b.place-65)
    (u : b.place+65 ≤ m) :
    -((m*n:ℕ):ℤ) < transverse b x ∧ transverse b x < ((m*n:ℕ):ℤ) := by
  rw [Nat.cast_mul,← neg_mul]
  exact ⟨(mul_le_mul_of_nonneg_right t (Int.natCast_nonneg n)).trans_lt (width l e).1,
    (width l e).2.trans_le (mul_le_mul_of_nonneg_right u (Int.natCast_nonneg n))⟩

theorem stroke (e : Slice n j U (a::b::r::Z)) (l : j ≤ 64)
    (p : a.column ≠ b.column) (q : r.column ≠ b.column)
    (t : a.place+65 ≤ -(m:ℤ) ∧ (m:ℤ) ≤ r.place-65 ∨
      r.place+65 ≤ -(m:ℤ) ∧ (m:ℤ) ≤ a.place-65) :
    ∃ x y, lengthwise b x = -((m*n:ℕ):ℤ) ∧ lengthwise b y = ((m*n:ℕ):ℤ) ∧
      Walk (U ∩ lane n j b ∩ {z | -((m*n:ℕ):ℤ) ≤ lengthwise b z ∧
        lengthwise b z ≤ ((m*n:ℕ):ℤ)}) x y := by
  obtain ⟨x,f,y,g,w⟩ := e.through
  have k : ∀ x y, span x y ≤ 1 → lengthwise b y ≤ lengthwise b x+1 := by
    intro x y h
    unfold span at h
    unfold lengthwise
    split <;> omega
  rcases t with t|t
  · exact clip w k (by rw [off_axis p.symm];exact (outside_lo l f t.1).le)
      (by rw [off_axis q.symm];exact (outside_hi l g t.2).le)
  exact clip w.flip k (by rw [off_axis q.symm];exact (outside_lo l g t.1).le)
    (by rw [off_axis p.symm];exact (outside_hi l f t.2).le)

def chunk (U : Set Site) (n j m : ℕ) (b : Bar) :=
  U ∩ lane n j b ∩ {z | -((m*n:ℕ):ℤ) ≤ lengthwise b z ∧ lengthwise b z ≤ ((m*n:ℕ):ℤ)}

theorem column (e : Slice n j U (a::b::r::Z)) (l : j ≤ 64)
    (p : a.column = false) (q : r.column = false) (z : b.column = true)
    (t : a.place+65 ≤ -(m:ℤ) ∧ (m:ℤ) ≤ r.place-65 ∨
      r.place+65 ≤ -(m:ℤ) ∧ (m:ℤ) ≤ a.place-65)
    (f : -(m:ℤ) ≤ b.place-65) (g : b.place+65 ≤ m) :
    VCross (chunk U n j m b) (m*n) := by
  obtain ⟨x,y,d,v,w⟩ := stroke e l (by simp [p,z]) (by simp [q,z]) t
  refine ⟨x,y,by simpa [lengthwise,z] using d,by simpa [lengthwise,z] using v,w,?_⟩
  intro u h
  simpa [transverse,z] using between l h.1.2 f g

theorem rowStroke (e : Slice n j U (a::b::r::Z)) (l : j ≤ 64)
    (p : a.column = true) (q : r.column = true) (z : b.column = false)
    (t : a.place+65 ≤ -(m:ℤ) ∧ (m:ℤ) ≤ r.place-65 ∨
      r.place+65 ≤ -(m:ℤ) ∧ (m:ℤ) ≤ a.place-65)
    (f : -(m:ℤ) ≤ b.place-65) (g : b.place+65 ≤ m) :
    HCross (chunk U n j m b) (m*n) := by
  obtain ⟨x,y,d,v,w⟩ := stroke e l (by simp [p,z]) (by simp [q,z]) t
  refine ⟨x,y,by simpa [lengthwise,z] using d,by simpa [lengthwise,z] using v,w,?_⟩
  intro u h
  simpa [transverse,z] using between l h.1.2 f g

theorem confined (l : j ≤ 64) (f : -(m:ℤ) ≤ b.place-65) (g : b.place+65 ≤ m)
    (h : x ∈ chunk U n j m b) : x ∈ U ∩ square (m*n) := by
  have w := between l h.1.2 f g
  have a := h.2
  simp only [mem_ofPred_eq,lengthwise,transverse] at a w
  exact ⟨h.1.1,by rw [Finset.mem_coe,square_iff];split_ifs at a w <;> omega⟩

end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
