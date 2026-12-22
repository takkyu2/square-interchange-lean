module

public import Toth.Tally
public import Toth.Collision

/-! Crossing of two complete excursions and the observable used to recover a missed switch. -/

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

  {H : Set Site} {v : I → Bool} {V : Finset Point → I → Bool}
  {J : Finset Edge} {U : Set Sample} {e : List Point}

open Ear Seal

def Forces (D : Finset Site) (A B C E H : Set Site) :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ x ∈ C, ∀ y ∈ E,
    a ∉ D → b ∉ D → x ∉ D → y ∉ D →
    ∀ S ⊆ (D : Set Site), ∀ T ⊆ (D : Set Site),
      Walk (insert a (insert b S)) a b → Walk (insert x (insert y T)) x y →
        ∃ z ∈ S, z ∈ T ∧ z ∈ H

theorem mirror_out (h : Room.port s ω D ∅ p) : (mirror p).1 ∉ D :=
  fun t => h.closed ⟨t,by simp⟩

theorem edge_in (h : Room.port s ω D ∅ p) : span (mirror p).1 p.1 ≤ 1 := by
  rcases h with l|⟨i,t,_,_,_,rfl⟩
  · exact l.2.1.elim
  rw [wall_mirror]
  change span (src _ _) (dst _ _) ≤ 1
  unfold src dst
  split <;> simp [span,tip] <;> cases t.1.2 <;> decide

theorem ground {z : Site} (h : z ∈ touched (unit c) (region D c) e) : z ∈ D := by
  obtain ⟨_,_,a⟩ := h
  exact (Finset.mem_filter.mp a).1

theorem route_walk (net : Network (region D c)) (h : Starts s ω D ∅ c p P)
    (l : p ∈ e) (j : Thread (unit c) (region D c) ∅ e p.1 P.terminal.1) :
    Walk (insert (mirror p).1 (insert P.terminal.1 (touched (unit c) (region D c) e)))
      (mirror p).1 P.terminal.1 := by
  let S := touched (unit c) (region D c) e
  have z : p.1 ∈ S :=
    ⟨unit c p,List.mem_map.mpr ⟨p,l,rfl⟩,Finset.mem_filter.mpr ⟨h.1.inside,rfl⟩⟩
  refine Walk.join (b := p.1) ?_ ?_
  · exact .more (.stay (.inl rfl)) (edge_in h.1) (.inr (.inr z))
  exact j.walk net (empty_subset _) (fun _ t => .inr (.inr t)) (.inr (.inr z)) (.inr (.inl rfl))

def blind (s : ℝ) (D : Finset Site) (A B C E H : Set Site) (c : Site → I)
    (V : Finset Point → I → Bool) (U : Set Sample) (p q : Point) :=
  {ω ∈ U |
    let v := V (keys (data s D ∅ c ω))
    let k := lit (unit c) v
    ∃ (P Q : Route) (e : List Point), Starts s ω D ∅ c p P ∧ Starts s ω D ∅ c q Q ∧
      (mirror p).1 ∈ A ∧ P.terminal.1 ∈ B ∧ (mirror q).1 ∈ C ∧ Q.terminal.1 ∈ E ∧
      Thin (unit c) v P.letters e ∧
      ¬ Contact (unit c) (P.letters.filter k) (Q.letters.filter k) ∧
      ∃ i ∈ e.map (unit c), v i = false ∧ i ∈ Q.letters.map (unit c) ∧
        ∃ z ∈ region D c i, z ∈ H}

theorem uncover (net : Network (region D c)) (f : Forces D A B C E H)
    (i : Starts s ω D ∅ c p P) (j : Starts s ω D ∅ c q Q)
    (a : (mirror p).1 ∈ A) (b : P.terminal.1 ∈ B) (g : (mirror q).1 ∈ C)
    (h : Q.terminal.1 ∈ E) (u : ω ∈ U)
    (m : ¬Contact (unit c) (P.letters.filter (visibility s D ∅ c (maskOf c V) ω))
      (Q.letters.filter (visibility s D ∅ c (maskOf c V) ω))) :
    ω ∈ blind s D A B C E H c V U p q := by
  let v := V (keys (data s D ∅ c ω))
  obtain ⟨w,t⟩ := thin (unit c) v P.letters
  have y : p ∈ w := by
    obtain ⟨l,e,_⟩ := i.shape
    rw [e] at t
    cases t <;> simp
  obtain ⟨l,e,_⟩ := j.shape
  have z : q ∈ Q.letters := by simp [e]
  have l₁ := route_walk net i y (t.thread i.thread)
  have l₂ := route_walk net j z j.thread
  obtain ⟨d,⟨r,x,k⟩,⟨r',x',k'⟩,o⟩ := f _ a _ b _ g _ h (mirror_out i.1)
    (by rw [i.end_eq];exact done i.1) (mirror_out j.1) (by rw [j.end_eq];exact done j.1)
    _ (fun _ j => ground j) _ (fun _ j => ground j) l₁ l₂
  obtain rfl := area_partition D c _ _ _ k k'
  exact ⟨u,_,_,_,i,j,a,b,g,h,t,m,r,x,Bool.eq_false_iff.mpr
    (fun y => m (t.compare.mpr ⟨_,x,y,x'⟩)),x',d,k,o⟩

def tied (D : Finset Site) (A B : Set Site) (p : Point)
    (L : Finset Point) (g : Point → Point ⊕ Point) :=
  p ∈ L ∧ outer D p ∧ (mirror p).1 ∈ A ∧ ∃ t, Returns g (.inl p) t ∧ t.1 ∈ B

def bothTied (D : Finset Site) (A B C E : Set Site) (p q : Point)
    (L : Finset Point) (g : Point → Point ⊕ Point) :=
  tied D A B p L g ∧ tied D C E q L g

theorem tied_iff :
    Meets D ∅ (tied D A B p) (data s D ∅ c ω) ↔ Channel s D A B ω p := by
  rw [Meets,tied,read_map]
  constructor
  · rintro ⟨v,o,a,_,⟨P,f,j,rfl⟩,b⟩
    exact arrive (c := c) (P := P) ⟨outside_port o v,f,j⟩ a b
  intro h
  obtain ⟨P,l,a,b⟩ := through h c
  exact ⟨source_mem.mpr (l.1.feed_in c),external l.1,a,_,⟨P,l.2.1,l.2.2,rfl⟩,b⟩

theorem all_tied :
    outcome s D ∅ c (bothTied D A B C E p q) =
      Tally.pair (stream s D A B) (stream s D C E) (p,q) := by
  ext ω
  exact (and_congr tied_iff tied_iff).trans (and_congr member.symm member.symm)


theorem kept {F : Finset Site} {g : Point → Point ⊕ Point}
    (i : Starts s ω D ∅ c p P) (j : Starts s ω D ∅ c q Q)
    (a : (mirror p).1 ∈ A) (b : P.terminal.1 ∈ B) (h : (mirror q).1 ∈ C)
    (l : Q.terminal.1 ∈ E) (w : F ⊆ D)
    (t : Cue.Silent s F ω ξ) (m : Ends g P Q false) :
    bothTied D A B C E p q (keys (data s D ∅ c ξ)) g := by
  have t' : Cue.Silent s D ω ξ := fun x z => t x (fun v => z (w v))
  have u := (t'.port_eq (.inl rfl) p ∅).mp i.1
  have v := (t'.port_eq (.inl rfl) q ∅).mp j.1
  simp only [Ends,i.2.2,j.2.2,Bool.false_eq_true,ite_false] at m
  exact ⟨⟨source_mem.mpr (u.feed_in c),external u,a,_,m.1,b⟩,
    source_mem.mpr (v.feed_in c),external v,h,_,m.2,l⟩


end Tube
end Account
end Room
end Trace
end Toth
