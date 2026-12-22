module

public import Toth.GuardLoops
public import Toth.Waiting

/-! Track the three distinguished ports and their exits across a relay. -/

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


structure Central (D : Finset Site) (n : ℕ) (x y : Site) : Prop where
  left : x ∈ square (64*n)
  right : y ∈ square (64*n)
  inside : square (64*n) ⊆ D
  ne : x ≠ y

theorem Central.sub (c : Central D n x y) : ({x,y} : Set Site) ⊆ square (64*n) := by
  rintro z (rfl|rfl)
  · exact c.left
  exact c.right

theorem Central.distinct (c : Central D n x y) : base x ≠ base y :=
  fun e => c.ne (congrArg Prod.fst e)

def Cross (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (p : Point) :=
  Room.port s ω D C p ∧ (dest s ω D C p).1 ∉ D

theorem Cross.exits (h : Cross s ω D C p) (v : Starts s ω D C lab p P) :
    P.terminal.1 ∉ D := by rw [v.end_eq]; exact h.2

structure ThreeOut (s : ℝ) (ω : Sample) (D : Finset Site) (x y : Site) (p : Point) : Prop where
  nt : ¬timeZero p
  left : Cross s ω D {x,y} (base x)
  right : Cross s ω D {x,y} (base y)
  extra : Cross s ω D {x,y} p

theorem ThreeOut.distinct (t : ThreeOut s ω D x y p) (z : Site) : base z ≠ p :=
  fun e => t.nt (e ▸ (show timeZero (base z) from ⟨rfl,rfl⟩))

theorem Central.begin (c : Central D n x y) (a : Both s ω D x y)
    (b : Returning s ω D {x,y} lab n p) : ThreeOut s ω D x y p := by
  obtain ⟨u,v,t,e,_⟩ := b
  exact ⟨u,⟨.inl ⟨c.inside c.left,by simp [base],rfl,rfl⟩,a.1⟩,
    ⟨.inl ⟨c.inside c.right,by simp [base],rfl,rfl⟩,a.2⟩,t.1,by rw [← t.end_eq];exact e⟩

def Turn (s : ℝ) (D : Finset Site) (C : Set Site) (p q : Point) (ω ξ : Sample) :=
  (∀ z, Room.port s ω D C z ↔ Room.port s ξ D C z) ∧ Changed s D C p q ω ξ

theorem turn_of_join {v : Finset Point → Point → Bool}
    (a : Room.port s ω D C p) (b : Room.port s ω D C q) (e : p ≠ q)
    (u : Joins D C lab v p q (data s D C lab ω) (data s D C lab ξ)) : Turn s D C p q ω ξ := by
  have i (z) : Room.port s ω D C z ↔ Room.port s ξ D C z :=
    ⟨fun t => key_port t u.1,fun t => key_port t u.1.symm⟩
  have j := u.2
  rw [read_map,read_map] at j
  exact ⟨i,single_change i a b e j⟩

theorem swap_closed {r : Point} {f : Point → Prop} (a : f p) (b : f q) (c : f r) :
    f (Equiv.swap p q r) := by
  by_cases e : r = p
  · simpa [e] using b
  by_cases t : r = q
  · simpa [t] using a
  rwa [Equiv.swap_apply_of_ne_of_ne e t]

theorem Turn.cross (u : Turn s D C p q ω ξ) (a : Cross s ω D C p) (b : Cross s ω D C q)
    (c : Cross s ω D C z) : Cross s ξ D C z := by
  refine ⟨(u.1 _).mp c.1,?_⟩
  rw [u.2 _ c.1]
  exact (swap_closed a b c).2

theorem Turn.trio (u : Turn s D {x,y} q z ω ξ) (t : ThreeOut s ω D x y p)
    (a : Cross s ω D {x,y} q) (b : Cross s ω D {x,y} z) : ThreeOut s ξ D x y p :=
  ⟨t.nt,u.cross a b t.left,u.cross a b t.right,u.cross a b t.extra⟩

theorem relay {η : Sample} (h : x ≠ y) (b : ThreeOut s ω D x y p)
    (i : Turn s D {x,y} (base x) p ω ξ)
    (j : Turn s D {x,y} (base y) (base x) ξ ζ)
    (k : Turn s D {x,y} (base y) p ζ η) : Turn s D {x,y} (base x) (base y) ω η := by
  refine ⟨fun z => (i.1 z).trans ((j.1 z).trans (k.1 z)),fun z e => ?_⟩
  have y₁ := swap_closed b.right.1 b.extra.1 e
  have x₁ := swap_closed b.right.1 b.left.1 y₁
  have v : base x ≠ base y := fun w => h (congrArg Prod.fst w)
  rw [k.2 _ ((j.1 _).mp ((i.1 _).mp e)), j.2 _ ((i.1 _).mp y₁),i.2 _ x₁]
  exact congrFun (Wiring.swap_relay (d := dest s ω D {x,y}) v (b.distinct x) (b.distinct y)) z

inductive Phase where
  | inner | middle | outer
  deriving DecidableEq

namespace Phase

def radius : Phase → ℕ
  | inner => 630
  | middle => 2300
  | outer => 4200

def edge : Phase → ℕ
  | inner => 600
  | middle => 2250
  | outer => 4096

def src (x y : Site) : Phase → Point
  | inner => base x
  | _ => base y

def dst (x : Site) (p : Point) : Phase → Point
  | middle => base x
  | _ => p

def spare (y : Site) (p : Point) (x : Site) : Phase → Point
  | inner => base y
  | middle => p
  | outer => base x

variable {i : Phase}

theorem room (i : Phase) : i.edge + 2 ≤ i.radius := by cases i <;> decide

theorem placed (i : Phase) : i.radius ≤ 4200 := by cases i <;> decide

theorem central (i : Phase) (c : Central D n x y) : (i.src x y).1 ∈ square (64*n) := by
  cases i
  · exact c.left
  · exact c.right
  exact c.right

theorem active (i : Phase) (c : Central D n x y) (t : ThreeOut s ω D x y p) :
    Cross s ω D {x,y} (i.src x y) ∧ Cross s ω D {x,y} (i.dst x p) ∧ i.src x y ≠ i.dst x p := by
  cases i
  · exact ⟨t.left,t.extra,t.distinct x⟩
  · exact ⟨t.right,t.left,c.distinct.symm⟩
  exact ⟨t.right,t.extra,t.distinct y⟩

def AtPath (s : ℝ) (D : Finset Site) (C : Set Site) (lab : Site → Site) (p : Point)
    (ω : Sample) (f : List Point → Prop) :=
  ∃ P, Starts s ω D C lab p P ∧ f P.letters

def first (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ)
    (x y : Site) (p : Point) (ω : Sample) :=
  AtPath s D {x,y} lab p ω (Nest D lab n)

def second (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ)
    (x y : Site) (p : Point) (ω : Sample) :=
  AtPath s D {x,y} lab (base x) ω (Shield D lab n 2250) ∧ AtPath s D {x,y} lab p ω (Front D lab n)

def third (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ)
    (x y : Site) (p : Point) (ω : Sample) :=
  AtPath s D {x,y} lab p ω (Shield D lab n 4096)

def notice (s : ℝ) (D : Finset Site) (C : Set Site) (lab : Site → Site)
    (n : ℕ) (p : Point) (ω : Sample) :=
  p ∈ notices D C lab (Balance.disc n) (data s D C lab ω)

def guardIn (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ)
    (x y : Site) (p : Point) (ω : Sample) : Phase → Prop
  | inner => first s D lab n x y p ω
  | middle => second s D lab n x y p ω
  | outer => third s D lab n x y p ω

def guardOut (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ)
    (x y : Site) (p : Point) (ω : Sample) : Phase → Prop
  | inner => second s D lab n x y p ω
  | middle => third s D lab n x y p ω
  | outer => notice s D {x,y} lab n p ω

theorem registered (t : ThreeOut s ω D x y p) (b : i.guardIn s D lab n x y p ω) :
    notice s D {x,y} lab n p ω := by
  apply notices_mem.mpr
  refine ⟨t.nt,?_⟩
  cases i with
  | inner =>
    obtain ⟨Q,q,h⟩ := b
    exact ⟨Q,q,h.1.hits (by decide)⟩
  | middle =>
    obtain ⟨_,Q,q,h⟩ := b
    exact ⟨Q,q,h.whole.hits (by decide)⟩
  | outer =>
    obtain ⟨Q,q,h⟩ := b
    exact ⟨Q,q,h.hits (by decide)⟩

theorem guards (h : i.guardIn s D lab n x y p ω) :
    AtPath s D {x,y} lab (i.dst x p) ω (Shield D lab n i.edge) := by
  cases i with
  | inner =>
    obtain ⟨Q,q,h⟩ := h
    exact ⟨Q,q,h.1⟩
  | middle => exact h.1
  | outer => exact h

end Phase

end Passage
end Tube
end Account
end Room
end Trace
end Toth
