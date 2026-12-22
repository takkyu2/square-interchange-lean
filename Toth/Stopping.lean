module

public import Toth.Detour
public import Toth.Sewn

/-! A detour is recorded in every subdivision. Route segments through a union of cells glue without changing their interior letters. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial


variable {s : ℝ} {ω : Sample} {A D : Finset Site} {C U V : Set Site}
  {p q r : Point} {I : Type*} {c : Site → I} {l : List Point} {x : Site}
  {P : Route}

theorem Trip.compare (a : Trip s ω U C p q) (b : Trip s ω V C p r) :
    r.1 ∈ U ∨ free V C q ∧ Trip s ω V C q r ∨ q = r := by
  induction a with
  | last h =>
    cases b with
    | last k => exact .inr (.inr (h.unique k))
    | head j f t => exact (h.unique j).symm ▸ Or.inr (Or.inl ⟨f,t⟩)
  | head h f _ ih =>
    cases b with
    | last k => exact .inl ((h.unique k) ▸ f.1)
    | head j _ t => exact ih ((h.unique j).symm ▸ t)

theorem Leaves.visit (a : Leaves s ω D C c p q) (b : Visits s ω D C p x) :
    c x = unit c p ∨ free D C q ∧ Visits s ω D C q x := by
  rcases b with rfl|⟨r,b,f,rfl⟩
  · exact .inl rfl
  rcases a.1.compare b with i|⟨i,k⟩|rfl
  · exact .inl (in_zone.mp i).2
  · exact .inr ⟨i,.inr ⟨_,k,f,rfl⟩⟩
  exact .inr ⟨f,.inl rfl⟩

theorem Stitch.visit (a : Stitch s ω D C c p q l) (b : Visits s ω D C p x) :
    c x ∈ (p::l).map (unit c) := by
  induction a with
  | last k h =>
    have e := (k.visit b).resolve_right (fun g => h g.1)
    simp [e]
  | head k _ _ ih =>
    rcases k.visit b with e|⟨_,t⟩
    · simp [e]
    exact .tail _ (ih t)

theorem Starts.visit (a : Starts s ω D C c p P) (b : Visits s ω D C p x) :
    c x ∈ P.letters.map (unit c) := by
  obtain ⟨l,h,k⟩ := a.shape
  rw [h]
  exact k.visit b

def Whole (D A : Finset Site) (c : Site → I) :=
  A ⊆ D ∧ ∀ p : Point, p.1 ∈ A → zone D c p ⊆ A

theorem Whole.same (h : Whole D A c) (m : p.1 ∈ A) :
    zone A c p = zone D c p := by
  ext u
  exact ⟨fun k => in_zone.mpr ⟨h.1 (in_zone.mp k).1,(in_zone.mp k).2⟩,
    fun k => in_zone.mpr ⟨h.2 _ m k,(in_zone.mp k).2⟩⟩

theorem Whole.leaves (h : Whole D A c) (m : p.1 ∈ A) (k : Leaves s ω A C c p q) :
    Leaves s ω D C c p q := by
  unfold Leaves
  rw [← h.same m]
  exact k

open Wiring

theorem Stitch.restrict (a : Stitch s ω A C c p q l) (h : Whole D A c)
    (m : p.1 ∈ A) (e : feed s ω D C c p) :
    Links (routes s ω D C c) (p::l) (toNext D C q) := by
  induction a with
  | last k u => exact ⟨e.next_eq (h.leaves m k),trivial⟩
  | head k t _ ih =>
    have f := h.leaves m k
    have eq : free D C _ := ⟨h.1 t.1,t.2⟩
    exact ⟨(e.next_eq f).trans (ite_eq_left eq),ih t.1 (f.entry (h.1 m) eq)⟩

theorem Starts.passages (a : Starts s ω A C c p P) (h : Whole D A c) :
    Links (routes s ω D C c) P.letters (toNext D C P.terminal) ∧
      ∀ t ∈ P.letters, t.1 ∈ A := by
  obtain ⟨l,i,k⟩ := a.shape
  rw [i]
  have e := a.1.feed_in c
  unfold feed at e
  rw [h.same a.1.inside] at e
  exact ⟨k.restrict h a.1.inside e,fun t m => (a.read t (by rwa [i])).mem⟩

theorem Whole.through (h : Whole D A c)
    (m : port s ω A C p) (t : dest s ω A C p = q) :
    ∃ l, Links (routes s ω D C c) (p::l) (toNext D C q) ∧
      (∀ y ∈ p::l, y.1 ∈ A) ∧ ∀ x, Visits s ω A C p x → c x ∈ (p::l).map (unit c) := by
  obtain ⟨R,a⟩ := m.start c
  obtain ⟨l,r,_⟩ := a.shape
  obtain ⟨e,v⟩ := a.passages h
  rw [a.end_eq,t,r] at e
  rw [r] at v
  exact ⟨l,e,v,fun _ z => by rw [← r];exact a.visit z⟩

theorem Whole.edge (h : Whole D A c)
    (m : feed s ω D C c p) (a : p.1 ∈ A)
    (t : Leaves s ω D C c p q) (e : q.1 ∉ A ∨ ¬free D C q) :
    port s ω A C (mirror q) := by
  have n : ¬free A C q := fun u => e.elim (fun g => g u.1) (fun g => g ⟨h.1 u.1,u.2⟩)
  have i := h.2 p a
  have t' : Trip s ω A C p q := t.1.change i
  have v : port s ω (zone D c p) C (mirror q) := by
    have f := (port.end_iff m).mpr t
    rw [← f]
    exact (port.destination m).1
  rcases v with g|⟨i,b,l,o,d,e⟩
  · exact .inl ⟨i g.1,g.2⟩
  have g := congrArg mirror e
  rw [mirror_mirror,wall_mirror] at g
  have y : q.1 ∉ A := fun j => n ⟨j,fun k => by simp [g,timeZero] at k⟩
  exact port_of_tick (t := b) (by rw [e];exact entry_valid (a := real ω) (g := (i,b)) o _)
    (by rw [e];rfl) (by rw [e];exact l) (t'.mirror_mem a) (by rwa [mirror_mirror])


end Room
end Trace
end Toth
