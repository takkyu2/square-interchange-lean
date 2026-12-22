module

public import Toth.TubeBounds
import Mathlib.Tactic.Choose

/-! Disjoint witnesses for repeated traversals on the same input path, with boundaries allowed to depend on its starting gate. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {r a b : Point} {U W : Set Site} {V : Point → ℕ → Set Site}
  {i j k l m h : ℕ}

theorem inside (t : Track s ω U p q m) (e : p.1 ∈ U) (z : Inlet s ω W p)
    (u : Track s ω W r q l) (v : Valid ω r) (f : r.1 ∈ W) : r.1 ∈ U := by
  induction t generalizing l with
  | nil =>
    cases u with
    | nil => exact e
    | snoc u h _ => exact (z.2.2 _ h (u.end_mem f)).elim
  | snoc t a w ih =>
    cases u with
    | nil => exact w
    | snoc u b _ =>
      obtain rfl := a.left_unique b (t.valid z.1) (u.valid v)
      exact ih u

def Episode (s : ℝ) (ω : Sample) (W : Set Site) (V : Point → ℕ → Set Site)
    (h n : ℕ) (p : Point) (i : ℕ) :=
  Inlet s ω W p ∧ p.1 ∈ V p i ∧ V p i ⊆ W ∧ V p i ⊆ (square (h*n) : Set Site) ∧
    ∃ a m, Track s ω (V p i) p a m ∧ (∀ j < i, a.1 ∉ V p j) ∧ Far s ω (V p i) univ n a

def indexed (s : ℝ) (ω : Sample) (W : Set Site) (V : Point → ℕ → Set Site)
    (h n : ℕ) (p : Point) (i : ℕ) (z : Point) :=
  Inlet s ω W p ∧ p.1 ∈ V p i ∧ V p i ⊆ W ∧ V p i ⊆ (square (h*n) : Set Site) ∧
    ∃ a m l, Track s ω (V p i) p a m ∧ (∀ j < i, a.1 ∉ V p j) ∧ Track s ω (V p i) a z l

theorem indexed.track (t : indexed s ω W V h n p i a) :
    ∃ m, Track s ω (V p i) p a m := by
  obtain ⟨_,_,_,_,_,_,_,e,_,k⟩ := t
  exact ⟨_,e.concat k⟩

theorem indexed.le (t : indexed s ω W V h n p i r) (u : indexed s ω W V h n p j r) :
    j ≤ i := by
  obtain ⟨_,a⟩ := t.track
  obtain ⟨_,_,k,_,_,_,_,e,l,v⟩ := u
  exact le_of_not_gt fun o => l _ o (inside a t.2.1 t.1 (v.weaken k) (e.valid t.1.1)
    ((e.weaken k).end_mem t.1.2.1))

theorem indexed.unique (t : indexed s ω W V h n p i r) (u : indexed s ω W V h n q j r) :
    p = q ∧ i = j := by
  obtain ⟨_,a⟩ := t.track
  obtain ⟨_,b⟩ := u.track
  obtain rfl := ((a.weaken t.2.2.1).recover t.1 (b.weaken u.2.2.1) u.1).1
  exact ⟨rfl,le_antisymm (u.le t) (t.le u)⟩

theorem Episode.witness (t : Episode s ω W V h n p i) (g : 0 < n) :
    ∃ r ∈ Grid.rows h, ∃ z ∈ units s ω univ h n r,
      indexed s ω W V h n p i (landing z.1 r.1 z.2) := by
  obtain ⟨b,v,u,w,a,m,e,y,_,_,z,l,d,j⟩ := t
  obtain ⟨r,t,q,hq,_,l'⟩ := get_row w g (fun _ _ _ _ => mem_univ _) (e.end_mem v) z l j
  exact ⟨r,t,q,hq,b,v,u,w,a,m,_,e,y,l'⟩

theorem episode_bound {F : Finset (Point × ℕ)}
    (g : 0 < n) (u : ∀ t ∈ F, Episode s ω W V h n t.1 t.2) :
    (F.card:ℝ) ≤ volume s h n univ ω := by
  have aux (x : F) := (u x.val x.prop).witness g
  choose r hr z hz t using aux
  let J := (Grid.rows h).sigma (units s ω univ h n)
  let f : F → J := fun x => ⟨⟨r x,z x⟩,Finset.mem_sigma.mpr ⟨hr x,hz x⟩⟩
  have inj : Injective f := by
    intro x y e
    let arrive (u : J) := landing u.val.2.1 u.val.1.1 u.val.2.2
    have a : landing (z x).1 (r x).1 (z x).2 = landing (z y).1 (r y).1 (z y).2 :=
      congrArg arrive e
    have w := t x
    rw [a] at w
    exact Subtype.ext (Prod.ext_iff.mpr (w.unique (t y)))
  have v : F.card ≤ J.card := by simpa using Fintype.card_le_of_injective _ inj
  simpa [Grid.volume,tallyRow,J,Finset.card_sigma] using Nat.cast_le (α := ℝ) |>.mpr v

end Tube
end Account
end Room
end Trace
end Toth
