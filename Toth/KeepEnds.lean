module

public import Toth.Relabel

/-! A full path through the rooms needs at most two exterior ticks. -/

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
namespace KeyEdit

open Toth.Trace.Pace ProbabilityTheory

variable {s : ℝ} {A D : Finset Site} {C : Set Site} {ω ξ : Sample}
  {p v : Score} {x y : Point} {u : Key} {i m n h j : ℕ} {e : Edge}
  {a b : ℝ≥0∞} {t : Pace.Times} {π : Equiv.Perm ℕ}


variable {I : Type*} {c : Site → I} {P Q : Route} {l : List Point}

theorem held_of_trip (e : door D u.2) (a : Trip s ω D C x y) (b : x.1 ∈ D)
    (d : y.1 ∈ D) : Held u m π y := by
  induction a with
  | last f => exact stays e f b d
  | head _ f _ ih => exact ih f.1 d

theorem leaves (k : Deletion ω u m π) (g : Distinct ω) (e : door D u.2)
    (l : Leaves s ω D C c x y) (b : x.1 ∈ D) (r : Held u m π y) :
    Leaves s (reduce ω u m π) D C c (move u π x) (move u π y) :=
  ⟨trip k g e l.1 b (zone_subset ..) r,fun t => l.2 ((free_iff ..).mp t)⟩

theorem stitch (k : Deletion ω u m π) (g : Distinct ω) (e : door D u.2)
    (a : Stitch s ω D C c x y l) (b : x.1 ∈ D) (r : Held u m π y) :
    Stitch s (reduce ω u m π) D C c (move u π x) (move u π y) (l.map (move u π)) := by
  induction a with
  | last f q => exact .last (leaves k g e f b r) (fun t => q ((free_iff ..).mp t))
  | head f q _ ih =>
    exact .head
      (leaves k g e f b (held_of_trip e (f.1.change (zone_subset ..)) b q.1))
      ((free_iff ..).mpr q) (ih q.1 r)

def rewire (u : Key) (π : Rename) (P : Route) : Route :=
  ⟨P.letters.map (move u π),move u π P.terminal⟩

theorem starts (k : Deletion ω u m π) (g : Distinct ω) (e : door D u.2)
    (a : Starts s ω D C c x P) (b : Held u m π x) (r : Held u m π P.terminal) :
    Starts s (reduce ω u m π) D C c (move u π x) (rewire u π P) := by
  obtain ⟨l,t,w⟩ := a.shape
  have h := doorway k b a.1
  refine ⟨h,?_,?_⟩
  · unfold Follows rewire
    dsimp
    rw [t]
    exact (stitch k g e w a.1.inside r).links (h.feed_in c)
  unfold inlet rewire
  dsimp
  rw [t]
  rfl

def pick (u : Key) (i : ℕ) (z : Tick) : Finset ℕ :=
  if (i,z.1) = u then {z.2} else ∅

theorem pick_le (u : Key) (i : ℕ) (z : Tick) : (pick u i z).card ≤ 1 := by
  unfold pick;split <;> simp

theorem pick_sub {z : Tick} (a : occurs (ω i) z) (u : Key) :
    pick u i z ⊆ Finset.range (sizeAt ω u) := by
  unfold pick
  split
  next e =>
    subst u
    exact Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr a)
  exact Finset.empty_subset _

theorem kept_pick {z : Tick} (a : ∀ j ∈ pick u i z, π j < m) :
    kept u m π i z := by intro e;exact a _ (by simp [pick,e])

def guardAt (u : Key) (x : Point) : Finset ℕ :=
  x.2.2.elim ∅ (pick u x.2.1)

theorem guard_le (u : Key) (x : Point) : (guardAt u x).card ≤ 1 := by
  rcases x with ⟨x,i,_|z⟩
  · simp [guardAt]
  exact pick_le ..

theorem guard_sub (a : Valid ω x) (u : Key) : guardAt u x ⊆ Finset.range (sizeAt ω u) := by
  rcases x with ⟨x,i,_|z⟩
  · exact Finset.empty_subset _
  exact pick_sub (a z rfl).2 _

theorem held_guard (a : ∀ j ∈ guardAt u x, π j < m) : Held u m π x := by
  intro z l
  apply kept_pick
  rw [guardAt,l] at a
  exact a

theorem valid_start (a : port s ω D C x) : Valid ω x := by
  rcases a with ⟨_,_,_,l⟩|⟨i,z,_,o,d,rfl⟩
  · intro z h
    rw [l] at h;contradiction
  intro t h
  obtain rfl : z = t := Option.some.inj h
  exact ⟨by unfold entry;dsimp;unfold dst;split <;> simp [adjacent],o⟩

def pairEnds (u : Key) (x : Point) (P : Route) := guardAt u x ∪ guardAt u P.terminal

theorem ends_le (u : Key) (x : Point) (P : Route) : (pairEnds u x P).card ≤ 2 :=
  (Finset.card_union_le ..).trans (Nat.add_le_add (guard_le ..) (guard_le ..))

theorem ends_sub (a : Starts s ω D C c x P) (u : Key) :
    pairEnds u x P ⊆ Finset.range (sizeAt ω u) := by
  obtain ⟨_,_,w⟩ := a.shape
  exact Finset.union_subset (guard_sub (valid_start a.1) _)
    (guard_sub (w.trip.valid a.1.inside) _)

theorem starts_of_ends (k : Deletion ω u m π) (g : Distinct ω) (e : door D u.2)
    (a : Starts s ω D C c x P) (b : ∀ j ∈ pairEnds u x P, π j < m) :
    Starts s (reduce ω u m π) D C c (move u π x) (rewire u π P) :=
  starts k g e a (held_guard fun _ h => b _ (Finset.mem_union_left _ h))
    (held_guard fun _ h => b _ (Finset.mem_union_right _ h))

end KeyEdit
end Renewal
end Account
end Room
end Trace
end Toth
