module

public import Toth.Radial

/-! Rectangle for internal arms. Each horizontal crossing is itself stopped on the shorter pair of sides. -/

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

namespace Post

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}



def arena (n : ℕ) := Finset.Icc (-(4096*(n:ℤ))+1) (4096*n-1) ×ˢ
  Finset.Icc (-(16384*(n:ℤ))+1) (16384*n-1)

def reach (b : Bar) : ℕ := if b.column then 16384 else 4096
def elbow (b : Bar) : ℤ := if b.column then 3500 else 15000
def tight (b : Bar) : ℤ := if b.column then 4000 else 16000

def lip (n : ℕ) (b : Bar) (pos : Bool) : Set Site :=
  {x | lengthwise b x = (if pos then (reach b:ℤ)*n else -((reach b:ℤ)*n)) ∧
    b.place*n < transverse b x ∧ transverse b x < b.place*n+n}
def input (n : ℕ) (b : Bar) := lip n b (!b.pos)
def output (n : ℕ) (b : Bar) := lip n b b.pos
def Small (b : Bar) := -elbow b ≤ b.place ∧ b.place ≤ elbow b

theorem arena_iff (_hn : 0 < n) : x ∈ arena n ↔
    (-(4096*(n:ℤ)) < x.1 ∧ x.1 < 4096*(n:ℤ)) ∧
    (-(16384*(n:ℤ)) < x.2 ∧ x.2 < 16384*(n:ℤ)) := by
  simp [arena]

theorem in_arena (n : ℕ) : arena n ⊆ Bars.arena n := by
  intro x hx
  simp [arena] at hx
  rw [Bars.arena,square_iff]
  unfold extent
  omega

theorem area_bound (n : ℕ) : arena n ⊆ square (16384*n) := (in_arena n).trans (Bars.area_bound _)

theorem small_bound (h : Small b) (n : ℕ) :
    -(elbow b * n) ≤ b.place*n ∧ b.place*n ≤ elbow b*n := by
  simpa only [neg_mul] using And.intro (mul_le_mul_of_nonneg_right h.1 (Int.natCast_nonneg n))
    (mul_le_mul_of_nonneg_right h.2 (Int.natCast_nonneg n))

theorem vertical (s : ℝ) (hn : 0 < n) (hb : Small b) :
    Fan.vertical s n (reach b*n) ≤
      yieldMean s (arena n) (input n b) (output n b) [lane n 0 b] := by
  let v : Site := if b.column then
    (b.place*n,if b.pos then -(16384*(n:ℤ)) else 16384*n) else
    (if b.pos then -(4096*(n:ℤ)) else 4096*n,b.place*n)
  have k := small_bound hb n
  apply shift_in ((slide s v).comp (rotate s (true,!b.column) b.pos))
  · intro x hx
    rw [Fan.hall_iff] at hx
    rw [arena_iff hn]
    rcases b with ⟨_|_,i,_|_⟩ <;> simp [v,Frame.site,wall,reach,elbow] at hx k ⊢ <;> omega
  · intro x hx
    rw [arena_iff hn]
    rcases b with ⟨_|_,i,_|_⟩ <;>
      simp [v,Frame.site,wall,reach,input,lip,lengthwise,transverse,Fan.south] at hx ⊢ <;> omega
  · intro x hx
    rw [arena_iff hn]
    rcases b with ⟨_|_,i,_|_⟩ <;>
      simp [v,Frame.site,wall,reach,output,lip,lengthwise,transverse,Fan.north] at hx ⊢ <;> omega
  intro x hx
  rw [Fan.hall_iff] at hx
  rcases b with ⟨_|_,i,_|_⟩ <;> simp [v,Frame.site,wall,reach,lane,transverse] at hx ⊢ <;> omega

end Post
end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
