module

public import Toth.Twins

/-! A pair of unbounded trajectories is either already joined or has the two distinct outside terminals needed for the exchange. -/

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

namespace Post

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}



variable {X Y z z' : Site} {u v : Point} {F G R₀ : Route}
  {V V' : Finset Point → I → Bool} {S : Set Sample} {J : Finset Edge} {K : ℝ≥0∞}
  {B M δ Z α ε : ℝ}

open Ear Seal


open Divider Pace
variable {N B₀ : ℝ}

theorem returns_impossible (a : Starts s ω D C c (base X) P)
    (hw : ∀ i, Regular (ω i)) (e : InfiniteAt (plane s ω) X) :
    P.terminal ≠ base X := by
  intro f
  obtain ⟨l,t,_⟩ := a.recorded
  rw [f] at t
  obtain ⟨k,v,h⟩ := t.track a.1.inside
  rw [charge_base, Nat.add_right_cancel_iff] at h
  obtain ⟨_,rfl⟩ := t.start
  rw [laps,List.map_cons,List.sum_cons,charge_base] at h
  apply e _
  rw [← h.trans (add_comm 1 _)]
  exact v.position hw

theorem exit_type (a : Starts s ω D {X,Y} c (base X) P)
    (hw : ∀ i, Regular (ω i)) (e : InfiniteAt (plane s ω) X)
    (r : P.terminal ≠ base Y) : P.terminal.1 ∉ D := by
  intro j
  obtain ⟨_,_,t⟩ := a.shape
  apply t.finish
  refine ⟨j,?_⟩
  intro z
  rintro (u|u)
  · exact returns_impossible a hw e ((eq_base z).trans (congrArg base u))
  exact r ((eq_base z).trans (congrArg base u))

theorem inputs (v : ω ∈ live s X Y) (hw : ∀ i, Regular (ω i)) (g : 0 < n)
    (a : Windows n X Y) (h : 1 ≤ N) (b : N*(B₀+3+n) ≤ j)
    (w : Temperate s N n (arena n) ω)
    (r : loadAt s (arena n) X ω ≤ B₀) (t : loadAt s (arena n) Y ω ≤ B₀) (c : Site → I) :
    ω ∈ reachedAt s n c X Y j ∨ ω ∈ board s n c X Y j := by
  obtain ⟨x,y⟩ := a.inside g
  have p : Room.port s ω (arena n) {X,Y} (base X) := Or.inl ⟨x,Or.inl rfl,rfl,rfl⟩
  have q : Room.port s ω (arena n) {X,Y} (base Y) := Or.inl ⟨y,Or.inr rfl,rfl,rfl⟩
  obtain ⟨P,k⟩ := p.start c
  have u : P.letters.length ≤ j := Nat.cast_le (α := ℝ) |>.mp <|
    (k.short (x := X) (Or.inl rfl) (Or.inl rfl) w h).trans
      ((mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans h)).trans b)
  by_cases i : P.terminal = base Y
  · exact Or.inl ⟨P,k,i,by omega⟩
  obtain ⟨z,m,l⟩ := dest_onto q
  obtain ⟨Q,j'⟩ := m.start c
  have e : Q.terminal = base Y := j'.end_eq.trans l
  have d : Q.letters.length ≤ j := Nat.cast_le (α := ℝ) |>.mp <|
    (j'.short (x := Y) (Or.inr rfl) (Or.inr e) w h).trans
      ((mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans h)).trans b)
  refine Or.inr ⟨P,Q,z,k,exit_type k hw v.1 i,j',?_,e,by omega⟩
  intro f
  have j₀ : z.1 ∈ ({X,Y} : Set Site) := by
    rcases m with m|⟨_,_,_,_,_,rfl⟩
    · exact m.2.1
    simp [timeZero,entry] at f
  rcases j₀ with r₁|r₂
  · obtain rfl : z = base X := (eq_base f).trans (congrArg base r₁)
    exact i ((k.unique j') ▸ e)
  obtain rfl : z = base Y := (eq_base f).trans (congrArg base r₂)
  exact returns_impossible j' hw v.2 e

theorem selected_helpers (a : Windows n X Y) (f : Fine n c) (p : 1 ≤ N)
    (t : 0 < B₀) (l : ((arena n).card:ℝ) ≤ B₀ * h) (b : N*(B₀+3+n) ≤ j)
    (w : Temperate s N n (arena n) ω) (r : 2*h ≤ (runners s n ω).card) :
    ω ∈ helps s n c X Y j h := by
  refine ⟨Room.select s ω (arena n) {X,Y} B₀ (runners s n ω), select_size t l r,?_⟩
  intro u hu
  obtain ⟨z,P,k,d,g⟩ := runner a f (Finset.mem_filter.mp hu).1
  refine ⟨z,P,k,d,g,Nat.cast_le (α := ℝ) |>.mp ?_⟩
  exact (k.selected hu w p).trans
    ((mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans p)).trans b)

def event (s : ℝ) (n : ℕ) (X Y : Site) (N B : ℝ) (h : ℕ) :=
  {ω ∈ live s X Y | Temperate s N n (arena n) ω ∧
    loadAt s (arena n) X ω ≤ B ∧ loadAt s (arena n) Y ω ≤ B ∧ 2*h ≤ (runners s n ω).card}

theorem event_upper (hs : 0 < s) (a : Windows n X Y) (g : 0 < n) (f : Fine n c)
    (p : 1 ≤ N) (t : 0 < B₀) (l : ((arena n).card:ℝ) ≤ B₀ * h)
    (b : N*(B₀+3+n) ≤ j) :
    (law s).real (event s n X Y N B₀ h) ≤ (law s).real (reachedAt s n c X Y j) +
      (law s).real (board s n c X Y j ∩ helps s n c X Y j h) := by
  apply real_split
  filter_upwards [ae_regular s hs] with ω hw
  rintro ⟨v,w,u,z,k⟩
  exact (inputs v hw g a p b w u z c).imp_right fun j' =>
    ⟨j',selected_helpers a f p t l b w k⟩

end Post
end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
