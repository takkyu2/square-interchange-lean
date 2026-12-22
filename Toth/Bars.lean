module

public import Toth.Turns

/-! Straight strokes of a prescribed orientation in a common square. All entrance and exit caps lie on its boundary. -/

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
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

theorem shift_in (t : Motion s f)
    (d : ∀ x ∈ D, f x ∈ D') (a : pointsTo f D' A A') (b : pointsTo f D' B B')
    (v : ∀ x ∈ D, f x ∈ U) : mean s D A B ≤ yieldMean s D' A' B' [U] := by
  obtain ⟨g,h,e,r,w⟩ := t
  obtain ⟨l,j⟩ := reparam (focus s D A B) r
  refine j.symm.le.trans (integral_mono_ae l.finite (observed s D' A' B' [U]).focus.finite ?_)
  filter_upwards [w] with ω z
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn g ?_ e.injOn
  intro p m
  have k := member.mp m
  have u := z.channel k d a b
  have y := u.1.end_iff.mpr ⟨z.trip k.1.destination.2 d,fun r => (b _ k.2.2).2 (z.loc _ ▸ r.1)⟩
  obtain ⟨l,q⟩ := journey k.1.destination.2 ⟨k.1.inside,by simp⟩
  apply passage.mpr
  refine ⟨u, l.map g,?_,?_⟩
  · rw [y]
    suffices ∀ {p q l}, Journey s (h ω) D ∅ p q l → Journey s ω D' ∅ (g p) (g q) (l.map g) from
      this q
    intro _ _ _ t
    induction t with
    | nil => exact .nil
    | cons u b _ ih => exact .cons ⟨by rw [z.loc];exact d _ u.1,by simp⟩ (z.step _ _ b) ih
  rw [Fits,List.map_map]
  intro x y
  obtain ⟨x,o,rfl⟩ := List.mem_map.mp y
  exact Set.singleton_subset_iff.mpr (by simp [z.loc,v _ (q.mem o).1])

def extent : ℕ := 16384
def arena (n : ℕ) := square (extent*n-1)

structure Bar where
  column : Bool
  place : ℤ
  pos : Bool
deriving DecidableEq, Repr

def transverse (b : Bar) (x : Site) := if b.column then x.1 else x.2
def lengthwise (b : Bar) (x : Site) := if b.column then x.2 else x.1
def lip (n : ℕ) (b : Bar) (pos : Bool) : Set Site :=
  {x | lengthwise b x = (if pos then 16384*(n:ℤ) else -(16384*(n:ℤ))) ∧
    b.place*n < transverse b x ∧ transverse b x < b.place*n+n}
def input (n : ℕ) (b : Bar) := lip n b (!b.pos)
def output (n : ℕ) (b : Bar) := lip n b b.pos
def lane (n j : ℕ) (b : Bar) : Set Site :=
  {x | b.place*n-j*(n:ℤ) < transverse b x ∧ transverse b x < b.place*n+n+j*(n:ℤ)}
def footprint (n j : ℕ) (l : List Bar) := l.map (lane n j)

def Small (b : Bar) := -15000 ≤ b.place ∧ b.place ≤ 15000

variable {b r : Bar} {x : Site}

theorem arena_iff (hn : 0 < n) : x ∈ arena n ↔
    (-(16384*(n:ℤ)) < x.1 ∧ x.1 < 16384*(n:ℤ)) ∧
    (-(16384*(n:ℤ)) < x.2 ∧ x.2 < 16384*(n:ℤ)) := by
  rw [arena,Planar.square_iff]
  unfold extent
  omega

theorem area_bound (n : ℕ) : arena n ⊆ square (16384*n) :=
  square_mono (Nat.sub_le _ _)

theorem small_bound (h : Small b) (n : ℕ) :
    -(15000*(n:ℤ)) ≤ b.place*n ∧ b.place*n ≤ 15000*n := by
  have w := mul_le_mul_of_nonneg_right h.1 (Int.natCast_nonneg n)
  exact ⟨by linarith only [w],mul_le_mul_of_nonneg_right h.2 (Int.natCast_nonneg n)⟩

theorem vertical (s : ℝ) (hn : 0 < n) (hb : Small b) :
    Fan.vertical s n (extent*n) ≤
      yieldMean s (arena n) (input n b) (output n b) [lane n 0 b] := by
  let v : Site := if b.column then
    (b.place*n,if b.pos then -(16384*(n:ℤ)) else 16384*n) else
    (if b.pos then -(16384*(n:ℤ)) else 16384*n,b.place*n)
  have k := small_bound hb n
  apply shift_in ((slide s v).comp (rotate s (true,!b.column) b.pos))
  · intro x hx
    rw [Fan.hall_iff] at hx
    rw [arena_iff hn]
    rcases b with ⟨_|_,i,_|_⟩ <;> simp [v,Frame.site,wall,extent] at hx k ⊢ <;> omega
  · intro x hx
    rw [arena_iff hn]
    rcases b with ⟨_|_,i,_|_⟩ <;>
      simp [v,Frame.site,wall,extent,input,lip,lengthwise,transverse,Fan.south] at hx ⊢ <;> omega
  · intro x hx
    rw [arena_iff hn]
    rcases b with ⟨_|_,i,_|_⟩ <;>
      simp [v,Frame.site,wall,extent,output,lip,lengthwise,transverse,Fan.north] at hx ⊢ <;> omega
  intro x hx
  rw [Fan.hall_iff] at hx
  rcases b with ⟨_|_,i,_|_⟩ <;> simp [v,Frame.site,wall,extent,lane,transverse] at hx ⊢ <;> omega

end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
