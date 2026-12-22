module

public import Toth.Trail

/-! Two internal cuts destroy at most two separators. All other visited units persist. -/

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

namespace Divider

open Course Course.Bars

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {a b x y z : Site} {i j k h : ℕ} {f : ℕ → Site}

theorem outer_input (h : Room.port s ω D ∅ p) (C : Set Site) :
    Room.port s ω D C p ∧ ¬timeZero p := by
  rcases h with f|⟨i,t,a,b,c,rfl⟩
  · exact f.2.1.elim
  exact ⟨.inr ⟨i,t,a,b,c,rfl⟩,by simp [timeZero,entry]⟩

def spare (s : ℝ) (U : Set Site) (D : Finset Site) (x y : Site) (ω : Sample) :=
  (fences s U D x y ω).filter fun p => (dest s ω D {x,y} p).1 ∉ D

theorem pair_stop (e : ¬free D {x,y} p) (k : p.1 ∈ D) : p = base x ∨ p = base y := by
  have q := not_forall.mp (fun a => e ⟨k,a⟩)
  obtain ⟨t,u⟩ := q
  rcases not_not.mp u with rfl|w
  · exact .inl (eq_base t)
  exact .inr ((eq_base t).trans (congrArg base w))

theorem two (s : ℝ) (U : Set Site) (D : Finset Site) (x y : Site) (ω : Sample) :
    (fences s U D x y ω).card ≤ (spare s U D x y ω).card + 2 := by
  let B := fences s U D x y ω
  let A := B.filter fun p => (dest s ω D {x,y} p).1 ∈ D
  have e (p) (t : p ∈ A) := (outer_input (fence.mp (Finset.mem_filter.mp t).1).1 {x,y}).1
  have u : A.card ≤ ({base x,base y} : Finset Point).card := by
    refine Finset.card_le_card_of_injOn (dest s ω D {x,y}) ?_ (fun p h q k =>
      dest_inj _ _ _ _ (e _ h) (e _ k))
    intro p m
    simpa using pair_stop (e _ m).stop (Finset.mem_filter.mp m).2
  have v : ({base x,base y} : Finset Point).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by simp)
  have w : B ⊆ spare s U D x y ω ∪ A := by
    intro p hp
    simp [spare,A,B] at hp ⊢
    tauto
  exact (Finset.card_le_card w).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_left (u.trans v) _))

theorem spare_route (h : p ∈ spare s U D x y ω) (c : Site → I) :
    ¬timeZero p ∧ ∃ Q, Starts s ω D {x,y} c p Q ∧ Q.terminal.1 ∉ D ∧
      ¬Walk (U \ touched (unit c) (region D c) Q.letters) x y := by
  obtain ⟨g,w⟩ := Finset.mem_filter.mp h
  obtain ⟨e,l,k,t⟩ := fence.mp g
  obtain ⟨i,o⟩ := outer_input e {x,y}
  have f : free D {x,y} p := ⟨i.inside,fun a => (o a).elim⟩
  obtain ⟨m,b⟩ := trail i.destination.2 i.inside
  have a := (b.relax (empty_subset _)).journey (show free D ∅ p from ⟨e.inside,by simp⟩)
  obtain ⟨_,rfl⟩ := a.identical (fun j => w j.1) k e.stop
  obtain ⟨Q,u,d,z⟩ := b.route i.stop i c
  refine ⟨o,Q,u,d.symm ▸ w,fun walk => t (walk.mono ?_)⟩
  intro x hx
  refine ⟨hx.1,fun v => hx.2 ?_⟩
  obtain ⟨q,r,rfl⟩ := List.mem_map.mp v
  exact ⟨unit c q,(z.same _).mp (List.mem_map.mpr ⟨_,r,rfl⟩),
    Finset.mem_filter.mpr ⟨b.mem r,rfl⟩⟩


open Ear

theorem head_kept {v : I → Bool} {a : List Point} (t : Thin (unit c) v (p::l) a) :
    p ∈ a := by
  cases t <;> exact .head _

theorem cut_points {v : I → Bool} (a : Starts s ω D C c (base x) P) (b : P.terminal = base y)
    (t : Thin (unit c) v P.letters l) :
    x ∈ touched (unit c) (region D c) l ∧ y ∈ touched (unit c) (region D c) l := by
  obtain ⟨m,k,e⟩ := a.shape
  rw [k] at t
  have h := e.end_cell a.1.inside
  rw [b,mirror_base] at h
  have f := e.trip.mirror_mem a.1.inside
  rw [b,mirror_base] at f
  exact ⟨⟨c x,List.mem_map.mpr ⟨_,head_kept t,rfl⟩,Finset.mem_filter.mpr ⟨a.1.inside,rfl⟩⟩,
    c y,end_cell t h,Finset.mem_filter.mpr ⟨f,rfl⟩⟩

def Covers (D : Finset Site) (c : Site → I) (U W : Set Site) :=
  ∀ x ∈ U, region D c (c x) ⊆ W

theorem confined (a : x ∈ U) (k : U ⊆ D) (e : Covers D c U W)
    (w : ω ∈ linked s U x y) :
    ∃ P, Starts s ω D {x,y} c (base x) P ∧ P.terminal = base y ∧
      touched (unit c) (region D c) P.letters ⊆ W := by
  obtain ⟨l,t⟩ := trail (show Trip s ω U {x,y} (base x) (base y) from w) a
  have p : Room.port s ω D {x,y} (base x) := .inl ⟨k a,by simp [base],rfl,rfl⟩
  obtain ⟨P,h,v,m⟩ := (t.mono k).route (fun u => u.2 ⟨rfl,rfl⟩ (by simp [base])) p c
  refine ⟨_,h,v,?_⟩
  rintro z ⟨i,o,u⟩
  obtain ⟨q,r,rfl⟩ := List.mem_map.mp ((m.same i).mpr o)
  exact e _ (t.mem r) u

theorem must_meet (a : Starts s ω D C c (base x) P) (b : P.terminal = base y)
    (u : touched (unit c) (region D c) P.letters ⊆ W)
    (net : Network (region D c)) {v : I → Bool}
    (t : Thin (unit c) v P.letters l)
    (j : ¬Walk (W \ touched (unit c) (region D c) Q.letters) x y) :
    ∃ i ∈ l.map (unit c), i ∈ Q.letters.map (unit c) ∧ ∃ z ∈ region D c i, z ∈ W := by
  have g : touched (unit c) (region D c) l ⊆ W := (touched_mono t.sub.subset).trans u
  have w := a.thread
  rw [b] at w
  obtain ⟨p,q⟩ := cut_points a b t
  by_contra! h
  have o : touched (unit c) (region D c) l ⊆ W \ touched (unit c) (region D c) Q.letters := by
    rintro z r
    refine ⟨g r,?_⟩
    obtain ⟨i,e,v⟩ := r
    rintro ⟨d,k,m⟩
    obtain rfl := area_partition D c i d z v m
    exact h _ e k z v (g ⟨_,e,v⟩)
  exact j ((t.thread w).walk net (empty_subset _) o (o p) (o q))

end Divider
end Tube
end Account
end Room
end Trace
end Toth
