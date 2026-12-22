module

public import Toth.Outermost

/-! Three nested loops on the actual trajectory give three separated tests on the ordered list of rooms. -/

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

namespace Passage

open Ear Pace Renewal Renewal.Layout Renewal.KeyEdit Real Filter Course.Bars
variable {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {C A W : Set Site}
  {lab : Site → Site} {p q z : Point} {x y w : Site} {l m n j k i r h d a N M : ℕ}
  {P Q F G R : Route} {H U V : Finset Site} {u t b e : List Point}
  {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {z₀ : Point × Point} {R₀ R₁ : Event} {τ : Survey L}
  {E Y S : Set Sample} {ρ : Measure Sample}


variable {I : Type*} {c : Site → I} {v : List Site} {w : List Point} {g : Pin}

def Shield (D : Finset Site) (c : Site → I) (n m : ℕ) (w : List Point) :=
  Rim (touched (unit c) (region D c) w) (64*n) (m*n)

def Front (D : Finset Site) (c : Site → I) (n : ℕ) (w : List Point) :=
  ∃ u v, w = u ++ v ∧ ¬ Near (unit c) (region D c) (2300*n) u ∧ Shield D c n 4096 u

def Back (D : Finset Site) (c : Site → I) (n : ℕ) (w : List Point) :=
  ∃ u v, w = u ++ v ∧ ¬ Near (unit c) (region D c) (630*n) v ∧ Shield D c n 2250 v

def Nest (D : Finset Site) (c : Site → I) (n : ℕ) (w : List Point) :=
  Shield D c n 600 w ∧ Front D c n w ∧ Back D c n w

def Returning (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (c : Site → I)
    (n : ℕ) (p : Point) : Prop :=
  ¬ timeZero p ∧ ∃ G : Route, Starts s ω D C c p G ∧ G.terminal.1 ∉ D ∧ Nest D c n G.letters

theorem nested (h : Circuit.Pattern n v) (k : Narrow D c (2300*n) (2500*n))
    (a : Narrow D c (630*n) (700*n))
    (e : Runs (v.map c) (w.map (unit c))) (t : ∀ z ∈ v, z ∈ D) :
    Nest D c n w := by
  refine ⟨h.1.mono (reached e.same t),?_,?_⟩
  · obtain ⟨u,r,f,z,j⟩ := h.2.1
    subst v
    obtain ⟨a,b,l,g⟩ := e.prefix_eq (u.map c) (r.map c) (by simp)
    obtain ⟨l₁,l₂,f,rfl,rfl⟩ := List.map_eq_append_iff.mp l
    have y (x) (hx : x ∈ u) := t _ (List.mem_append_left r hx)
    exact ⟨l₁,l₂,f,k.away g y z,j.mono (reached g y)⟩
  obtain ⟨u,r,f,z,j⟩ := h.2.2
  subst v
  obtain ⟨a,b,l,g⟩ := e.suffix_eq (u.map c) (r.map c) (by simp)
  obtain ⟨l₁,l₂,f,rfl,rfl⟩ := List.map_eq_append_iff.mp l
  have y (x) (hx : x ∈ r) := t _ (List.mem_append_right u hx)
  exact ⟨l₁,l₂,f,a.away g y z,j.mono (reached g y)⟩

theorem turns (k : Narrow D c (2300*n) (2500*n)) (a₁ : Narrow D c (630*n) (700*n))
    (h : g ∈ accepted s (incident D) D C (Circuit.filterRoute D n) ω) :
    Returning s ω D C c n (entry D g) := by
  obtain ⟨e,j,i,z,ht,y,v,L,he,hy,coil⟩ := Finset.mem_filter.mp h
  obtain ⟨l,w,f⟩ := recorded ht
  have a := List.cons.inj (f.symm.trans he)
  obtain rfl : z.1.1 = y := congrArg Prod.fst a.1
  have m : free D C (entry D g) := ⟨j.2,by simp [timeZero,entry]⟩
  have u : ¬free D C z.1 := fun t => hy t.1
  have p : Room.port s ω D C (entry D g) :=
    .inr ⟨g.1,g.2,(mem_pins.mp e).1,i,j,rfl⟩
  obtain ⟨G,g',o,t⟩ := w.route m u p c
  have f : L.reverse.map Prod.fst = l.map Prod.fst := by
    rw [← a.2,List.reverse_reverse,List.map_map];rfl
  rw [f] at coil
  refine ⟨by simp [timeZero,entry],G,g',by rw [o];exact hy,nested coil k a₁ ?_ ?_⟩
  · rw [List.map_map];exact t
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact (w.mem hx).1


theorem choose (f : Fine n c) (a : p ∈ Circuit.choices s (arena n) C n ω) :
    Returning s ω (arena n) C c n p := by
  obtain ⟨g,q,rfl⟩ := Finset.mem_image.mp a
  exact turns (f.narrow (by omega)) (f.narrow (by omega)) q

theorem Front.whole (b : Front D c n t) : Shield D c n 4096 t := by
  obtain ⟨u,v,rfl,_,z⟩ := b
  exact Rim.mono z (touched_mono (fun i => List.mem_append_left _))

theorem Shield.hits (b : Shield D c n m t) (e : m ≤ 4200) :
    Hits D c (Balance.disc n) t := by
  obtain ⟨a,_,_,_,j,_⟩ := b
  exact ⟨a,j.left.1.1,square_mono (Nat.mul_le_mul_right _ e) j.left.1.2⟩

end Passage
end Tube
end Account
end Room
end Trace
end Toth
