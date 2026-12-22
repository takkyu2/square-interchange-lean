module

public import Toth.Ports
public import Toth.Thread
public import Toth.Wiring

/-! Factoring a physical trajectory into the visits to a finite partition, and reconstructing it from the local maps. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

variable {I : Type*} {c : Site → I} {D : Finset Site} {C : Set Site} {s : ℝ} {ω : Sample}
    {p q r : Point} {l : List Point}

def unit (c : Site → I) (p : Point) := c p.1

def area (D : Finset Site) (c : Site → I) (u : I) := D.filter fun y => c y = u

def zone (D : Finset Site) (c : Site → I) (p : Point) := area D c (unit c p)

@[simp] theorem in_zone {x : Site} :
    x ∈ zone D c p ↔ x ∈ D ∧ c x = c p.1 := Finset.mem_filter

theorem self_mem (c : Site → I) (h : p.1 ∈ D) : p.1 ∈ zone D c p := in_zone.mpr ⟨h,rfl⟩

theorem zone_subset (D : Finset Site) (c : Site → I) (p : Point) :
    (zone D c p : Set Site) ⊆ (D : Set Site) := fun _ h => (in_zone.mp h).1

theorem zone_eq (h : q.1 ∈ zone D c p) : zone D c q = zone D c p :=
  congrArg (area D c) (in_zone.mp h).2

theorem zone_away (h : q.1 ∈ D) (k : q.1 ∉ zone D c p) {x} (m : x ∈ zone D c p) :
    x ∉ zone D c q :=
  fun d => k (in_zone.mpr ⟨h,(in_zone.mp d).2.symm.trans (in_zone.mp m).2⟩)

def feed (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (c : Site → I) (p : Point) :=
  port s ω (zone D c p) C p

theorem port.feed_in (h : port s ω D C p) (c : Site → I) : feed s ω D C c p :=
  h.smaller (zone_subset D c p) (self_mem c h.inside)

def toNext (D : Finset Site) (C : Set Site) (p : Point) : Point ⊕ Point :=
  if free D C p then .inl p else .inr p

def routes (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (c : Site → I) (p : Point) :=
  toNext D C (dest s ω (zone D c p) C p)

def Leaves (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (c : Site → I) (p q : Point) :=
  Trip s ω (zone D c p) C p q ∧ ¬free (zone D c p) C q

theorem Leaves.entry (k : Leaves s ω D C c p q) (m : p.1 ∈ D) (a : free D C q) :
    feed s ω D C c q := by
  have f := self_mem c m
  have away : q.1 ∉ zone D c p := fun e => k.2 ⟨e,a.2⟩
  exact k.1.arrive f away (self_mem c a.1) (zone_away a.1 away (k.1.mirror_mem f))

theorem feed.next_eq (a : feed s ω D C c p) (k : Leaves s ω D C c p q) :
    routes s ω D C c p = toNext D C q := by
  rw [routes,(port.end_iff a).mpr k]

inductive Stitch (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (c : Site → I)
    : Point → Point → List Point → Prop
  | last {p q : Point} : Leaves s ω D C c p q → ¬free D C q → Stitch s ω D C c p q []
  | head {p q r : Point} {l : List Point} : Leaves s ω D C c p q → free D C q → Stitch s ω D C c q r l →
      Stitch s ω D C c p r (q::l)

theorem Stitch.trip (k : Stitch s ω D C c p q l) : Trip s ω D C p q := by
  induction k with
  | last a _ => exact a.1.change (zone_subset _ _ _)
  | head a b _ ih => exact (a.1.change (zone_subset _ _ _)).append b ih

theorem Stitch.finish (k : Stitch s ω D C c p q l) : ¬free D C q := by
  induction k with
  | last _ a => exact a
  | head _ _ _ ih => exact ih

theorem Stitch.more (k : Stitch s ω D C c q r l) (h : Hop s ω p q)
    (e : free (zone D c p) C q) : Stitch s ω D C c p r l := by
  have a := zone_eq (D := D) (c := c) (p := p) (q := q) e.1
  cases k with
  | last g d =>
    unfold Leaves at g
    rw [a] at g
    exact .last ⟨.head h e g.1,g.2⟩ d
  | head g d b =>
    unfold Leaves at g
    rw [a] at g
    exact .head ⟨.head h e g.1,g.2⟩ d b

theorem Trip.stitch (c : Site → I) (k : Trip s ω D C p q) (h : ¬free D C q) :
    ∃ l, Stitch s ω D C c p q l := by
  induction k with
  | last a => exact ⟨_,.last ⟨.last a,fun e => h ⟨zone_subset _ _ _ e.1,e.2⟩⟩ h⟩
  | @head u v z a b _ ih =>
    obtain ⟨l,g⟩ := ih h
    by_cases f : free (zone D c u) C v
    · exact ⟨_,g.more a f⟩
    exact ⟨_,.head ⟨.last a,f⟩ b g⟩

theorem feed.mem (a : feed s ω D C c p) : p.1 ∈ D :=
  (in_zone.mp (port.inside a)).1

theorem Stitch.links (h : Stitch s ω D C c p q l) (a : feed s ω D C c p) :
    Wiring.Links (routes s ω D C c) (p::l) (.inr q) := by
  induction h with
  | last k d => exact ⟨(a.next_eq k).trans (ite_eq_right d),trivial⟩
  | head k d _ ih => exact ⟨(a.next_eq k).trans (ite_eq_left d),ih (k.entry a.mem d)⟩

theorem from_links (a : feed s ω D C c p)
    (h : Wiring.Links (routes s ω D C c) (p::l) (.inr q)) :
    Stitch s ω D C c p q l := by
  induction l generalizing p with
  | nil =>
    have r := h.1
    simp only [routes,toNext,Wiring.source] at r
    split at r
    · contradiction
    rename_i e
    obtain rfl := Sum.inr.inj r
    exact .last (port.end_iff a |>.mp rfl) e
  | cons z l ih =>
    have r := h.1
    simp only [routes,toNext,Wiring.source] at r
    split at r
    · rename_i e
      have k := (port.end_iff a).mp (Sum.inl.inj r)
      exact .head k (by rwa [← Sum.inl.inj r]) (ih (Leaves.entry k a.mem
        (by rwa [← Sum.inl.inj r])) h.2)
    contradiction


theorem Trip.valid (h : Trip s ω D C p q) (a : p.1 ∈ D) : Valid ω q := by
  obtain ⟨_,_,k⟩ := h.lastHop a
  exact k.valid

theorem mirror_step (h : Valid ω q) : span (mirror q).1 q.1 ≤ 1 := by
  rcases q with ⟨x,i,_|⟨⟨y,b⟩,j⟩⟩
  · simp [mirror,span]
  have a := (h _ rfl).1
  change x = y ∨ x = tip (y,b) at a
  rcases a with rfl|rfl <;> cases b <;> simp [tip,step,span,mirror]

theorem Leaves.jump (k : Leaves s ω D C c p q) (a : p.1 ∈ D) :
    span (mirror q).1 q.1 ≤ 1 :=
  mirror_step (k.1.valid (self_mem c a))

def region (D : Finset Site) (c : Site → I) (u : I) : Set Site := area D c u

theorem Stitch.thread (h : Stitch s ω D C c p q l) (a : p.1 ∈ D)
    {x : Site} (d : span x p.1 ≤ 1) :
    Planar.Thread (unit c) (region D c) ∅ (p::l) x q.1 := by
  induction h generalizing x with
  | last k _ =>
    exact .cons (Planar.adjacent _ d) (self_mem c a) (k.1.mirror_mem (self_mem c a))
      (.done (Planar.adjacent _ (k.jump a)))
  | head k f _ ih =>
    exact .cons (Planar.adjacent _ d) (self_mem c a) (k.1.mirror_mem (self_mem c a))
      (ih f.1 (k.jump a))

theorem Stitch.read (h : Stitch s ω D C c p q l) (a : feed s ω D C c p) :
    ∀ r ∈ p :: l, feed s ω D C c r := by
  induction h with
  | last => simpa
  | head k f _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact a
    exact ih (k.entry a.mem f) z hz

theorem zone_fiber {u : I} {x : Site} (h : x ∈ area D c u) :
    c x = u := (Finset.mem_filter.mp h).2

def ledger (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (c : Site → I) :=
  (D.image c).biUnion (fun u => book s ω (area D c u) C)

theorem ledger_mem : (p,q) ∈ ledger s ω D C c ↔ feed s ω D C c p ∧ Leaves s ω D C c p q := by
  rw [ledger,Finset.mem_biUnion]
  constructor
  · rintro ⟨u,_,k⟩
    have e := book_mem.mp k
    have a : zone D c p = area D c u := congrArg (area D c) (zone_fiber e.1.inside)
    unfold feed Leaves
    rw [a]
    exact e
  intro h
  exact ⟨unit c p,Finset.mem_image.mpr ⟨_,h.1.mem,rfl⟩,book_mem.mpr h⟩

theorem ledger_read :
    routes s ω D C c p =
      if h : ∃ q, (p,q) ∈ ledger s ω D C c then toNext D C h.choose else toNext D C p := by
  split
  · rename_i h
    have e := ledger_mem.mp h.choose_spec
    exact e.1.next_eq e.2
  rename_i h
  have k : ¬ feed s ω D C c p := fun a =>
    h ⟨_,ledger_mem.mpr ⟨a,port.end_iff a |>.mp rfl⟩⟩
  exact congrArg (toNext D C) (dite_eq_right k)

theorem measurable_ledger_eq (s : ℝ) (D : Finset Site) (C : Set Site) (c : Site → I)
    (B : Finset (Point × Point)) : Measurable fun ω => ledger s ω D C c = B := by
  have e (ω) : ledger s ω D C c = B ↔ ∀ p q, (p,q) ∈ ledger s ω D C c ↔ (p,q) ∈ B := by
    simp [Finset.ext_iff]
  simp_rw [e,ledger_mem]
  exact Measurable.forall fun p => Measurable.forall fun q =>
    ((measurable_port _ _ _ _).and ((measurable_trip _ _ _ _ _).and measurable_const)).iff
      measurable_const

end Room
end Trace
end Toth
