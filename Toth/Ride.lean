module

public import Toth.Itinerary

/-! Read a course in the actual clock sample and in its compressed lists of local ports. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

def test (D : Finset Site) (A B : Set Site) (L : List (Set Site)) (e : Edge) (z : Logbook) :=
  src D e ∈ A ∧ ∃ y j w, z = (y,j)::w ∧ y ∉ D ∧ y ∈ B ∧ Fits point L (w.reverse.map Prod.fst)

def census (s : ℝ) (D : Finset Site) (A B : Set Site) (L : List (Set Site)) (ω : Sample) :=
  (accepted s (incident D) D ∅ (test D A B L) ω).image (entry D)

def yieldMean (s : ℝ) (D : Finset Site) (A B : Set Site) (L : List (Set Site)) :=
  Tally.avg (law s) (census s D A B L)

theorem measurable_pin (s : ℝ) (F : Finset Edge) (ω : Sample) (g : Pin) :
    g ∈ pins s F ω ↔ g.1 < pieces s ∧ g.2.1 ∈ F ∧ occurs (ω g.1) g.2 := mem_pins

theorem observed (s : ℝ) (D : Finset Site) (A B : Set Site) (L : List (Set Site)) :
    Tally.Regular (law s) (census s D A B L) := by
  constructor
  · intro x
    simp only [census,Finset.mem_image,accepted,Finset.mem_filter,measurable_pin]
    refine measurableSet_setOfPred.mpr (Measurable.exists fun g =>
      ((measurable_const.and (measurable_const.and ?_)).and (measurable_accepts ..)).and measurable_const)
    exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const
      ((measurable_pi_apply g.2.1).comp (measurable_pi_apply g.1)).fst)
  have t : Tally.size (census s D A B L) = number s (incident D) D ∅ (test D A B L) := by
    funext ω
    rw [Tally.size,census,Finset.card_image_of_injective _ (entry_inj D)]
    rfl
  rw [t]
  exact bounded_sources ..

theorem passage :
    p ∈ census s D A B L ω ↔ Channel s D A B ω p ∧
      ∃ l, Journey s ω D ∅ p (dest s ω D ∅ p) l ∧ Fits point L (l.map Prod.fst) := by
  rw [census,Finset.mem_image]
  constructor
  · rintro ⟨⟨i,t⟩,e,rfl⟩
    obtain ⟨u,hd,hl,z,h,a,y,j,v,w,n,b,l⟩ := Finset.mem_filter.mp e
    obtain ⟨m,g,d⟩ := recorded h
    have q := List.cons.inj (d.symm.trans w)
    obtain rfl : z.1.1 = y := congrArg Prod.fst q.1
    have k : Room.port s ω D ∅ (entry D (i,t)) :=
      .inr ⟨i,t,(mem_pins.mp u).1,hl,hd,rfl⟩
    have n' : ¬free D ∅ z.1 := fun e => n e.1
    have r := k.end_iff.mpr ⟨g.travel ⟨hd.2,by simp⟩ n',n'⟩
    rw [Channel,r,wall_mirror]
    refine ⟨⟨k,a,b⟩,_,g,?_⟩
    have e' : v.reverse.map Prod.fst = m.map Prod.fst := by
      rw [← q.2,List.reverse_reverse,List.map_map];rfl
    rwa [e'] at l
  rintro ⟨⟨h,a,b⟩,l,f,w⟩
  rcases h with h|⟨i,u,m,e,d,rfl⟩
  · exact h.2.1.elim
  have t : u.1 ∈ incident D := incident_mem.mpr ⟨_,d.2,by unfold dst adjacent;split <;> simp⟩
  have k : (i,u) ∈ pins s (incident D) ω := mem_pins.mpr ⟨m,t,e⟩
  let q := dest s ω D ∅ (entry D (i,u))
  have h : Room.port s ω D ∅ (entry D (i,u)) := .inr ⟨i,u,m,e,d,rfl⟩
  rw [wall_mirror] at a
  refine ⟨(i,u),Finset.mem_filter.mpr ⟨k,d,e,⟨q,letter q::(l.map letter).reverse⟩,
    history_iff.mpr ⟨l,f,rfl⟩,a,q.1,_,_,rfl,done h,b,?_⟩,rfl⟩
  rw [List.reverse_reverse,List.map_map]
  exact w

def Respects (D : Finset Site) (c : Site → I) (L M : List (Set Site)) :=
  List.Forall₂ (fun U W => ∀ z ∈ D, z ∈ U → region D c (c z) ⊆ W) L M

def reads (D : Finset Site) (c : Site → I) := region D c ∘ unit c

theorem enter_course (h : p ∈ census s D A B L ω) (e : Respects D c L M) :
    ∃ P, Starts s ω D ∅ c p P ∧ (mirror p).1 ∈ A ∧ P.terminal.1 ∈ B ∧
      Fits (reads D c) M P.letters := by
  obtain ⟨⟨i,a,b⟩,l,w,k⟩ := passage.mp h
  obtain ⟨P,g,y,t⟩ := w.route ⟨i.inside,by simp⟩ i.stop i c
  refine ⟨_,g,a,y.symm ▸ b,?_⟩
  apply fits_map.mp
  apply (fits_runs t).mp
  apply fits_map.mpr
  apply (fits_map.mp k).change
  exact List.Forall₂.imp (fun _ _ r x f m => r _ (w.mem f).1 (m (Set.mem_singleton _))) e

theorem leave_course (h : Starts s ω D ∅ c p P) (a : (mirror p).1 ∈ A) (b : P.terminal.1 ∈ B)
    (t : Fits (reads D c) L P.letters) : p ∈ census s D A B L ω := by
  obtain ⟨l,w⟩ := journey h.1.destination.2 ⟨h.1.inside,by simp⟩
  obtain ⟨R,g,_,k⟩ := w.route ⟨h.1.inside,by simp⟩ h.1.stop h.1 c
  obtain rfl := g.unique h
  refine passage.mpr ⟨arrive h a b,l,w,?_⟩
  have e := fits_map.mp ((fits_runs k).mpr (fits_map.mpr t))
  apply fits_map.mpr
  apply e.change
  clear e t
  induction L with
  | nil => exact .nil
  | cons U L ih =>
    refine .cons (fun x v j => ?_) ih
    · exact Set.singleton_subset_iff.mpr (j (Finset.mem_filter.mpr ⟨(w.mem v).1,rfl⟩))

end Course
end Tube
end Account
end Room
end Trace
end Toth
