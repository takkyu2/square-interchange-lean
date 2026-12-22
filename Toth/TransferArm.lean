module

public import Toth.Tolls

/-! The first transfer preserves the incoming record at the second point and a loop around that point. -/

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


variable {N : ℕ}

def board (s : ℝ) (n : ℕ) (c : Site → I) (X Y : Site) (j : ℕ) :=
  {ω | ∃ P Q p, Starts s ω (arena n) {X,Y} c (base X) P ∧
    P.terminal.1 ∉ arena n ∧ Starts s ω (arena n) {X,Y} c p Q ∧
    ¬timeZero p ∧ Q.terminal = base Y ∧ P.letters.length + Q.letters.length ≤ 2*j}

def relay (s : ℝ) (n : ℕ) (c : Site → I) (X Y : Site) (j : ℕ) :=
  {ω | ∃ P Q p, Starts s ω (arena n) {X,Y} c (base X) P ∧
    surrounds (ceiling n) (touched (unit c) (region (arena n) c) P.letters) (64*n) (400*n) ∧
    Starts s ω (arena n) {X,Y} c p Q ∧
    ¬timeZero p ∧ Q.terminal = base Y ∧ P.letters.length + Q.letters.length ≤ 3*j}

def reachedAt (s : ℝ) (n : ℕ) (c : Site → I) (X Y : Site) (j : ℕ) :=
  {ω | ∃ P, Starts s ω (arena n) {X,Y} c (base X) P ∧
    P.terminal = base Y ∧ P.letters.length ≤ 3*j}

def scores (s : ℝ) (n : ℕ) (c : Site → I) (X Y : Site) (N : ℕ) :=
  {ω | (notices (arena n) {X,Y} c (nearSet n) (data s (arena n) {X,Y} c ω)).card ≤ N}

def helps (s : ℝ) (n : ℕ) (c : Site → I) (X Y : Site) (j h : ℕ) :=
  {ω | ∃ A : Finset Point, h ≤ A.card ∧ ∀ u ∈ A, ¬timeZero u ∧
    ∃ R, Starts s ω (arena n) {X,Y} c u R ∧ R.terminal.1 ∉ arena n ∧
      Double n c R.letters ∧ R.letters.length ≤ j}

def jam (s : ℝ) (n : ℕ) (c : Site → I) (V : Finset Point → I → Bool)
    (X Y : Site) (S : Set Sample) (u : Point) :=
  Hot s (arena n) {X,Y} c V (base X) u S (ring (floor n) n)
    (fun _ _ => ¬timeZero u)

def halt (s : ℝ) (n : ℕ) (c : Site → I) (V : Finset Point → I → Bool)
    (X Y : Site) (S : Set Sample) (u : Point) :=
  Hot s (arena n) {X,Y} c V u (base X) S (ring (ceiling n) n)
    (fun p _ => ¬timeZero u ∧ p = base Y)

theorem advance (w : OpenPrice s (arena n) {X,Y} c J (maskOf c V) S K)
    (a : Windows n X Y) (g : 0 < n) (r : Network (region (arena n) c))
    (f : Local (arena n) c V (around (floor n) (500*n))) (N j h : ℕ) :
    h * law s (board s n c X Y j ∩ S ∩ scores s n c X Y N ∩ helps s n c X Y j h) ≤
      (∑' u, law s (jam s n c V X Y S u)) + K*((N+1:ℕ)*law s (relay s n c X Y j)) := by
  refine charged (U := nearSet n) w (fun _ => base X) id _ ?_
  rintro ω ⟨⟨⟨⟨P,Q,p,l,o,t,b,y,d⟩,m⟩,k⟩,A,i,e⟩
  refine ⟨A,i,?_⟩
  intro u hu
  obtain ⟨z,R,v,x,j₁,j₂⟩ := e u hu
  have diff : u ≠ p := by
    rintro rfl
    obtain rfl := v.unique t
    rw [y] at x
    exact x (a.inside g).2
  by_cases no : Miss s (arena n) {X,Y} c V ω P R
  · have out : P.terminal.1 ∉ around (floor n) (400*n) := fun e =>
      o (buffered g (Or.inl (radius_le (by omega) e)) (by simp [span]))
    exact Or.inl (collide (spec := fun _ _ => ¬timeZero u) r l v z m j₁.1
      (Or.inl ⟨a.1,out⟩) no)
  obtain ⟨F,G,rw⟩ := exchange_iff.mpr (not_not.mp no :
    Contact (unit c) (P.letters.filter (litAt s (arena n) {X,Y} c V ω))
      (R.letters.filter (litAt s (arena n) {X,Y} c V ω)))
  obtain ⟨j₃,y'⟩ := saved v j₁ f rw
  have ee := rw.perm.length_eq
  rw [List.length_append,List.length_append] at ee
  refine Or.inr ⟨m,deliver l v (different X z) rw ?_⟩
  intro ξ x' z' i'
  have j₄ := i'.rest l.1 v.1 t (different X b) diff
  exact ⟨⟨F,Q,p,x',j₃,j₄,b,y,by omega⟩,notices_mem.mpr ⟨z,G,z',y'⟩,
    (Finset.card_le_card (i'.nearby_limit l.1 v.1 ⟨rfl,rfl⟩ _)).trans
      ((Finset.card_insert_le ..).trans (Nat.succ_le_succ k))⟩

theorem finish (w : OpenPrice s (arena n) {X,Y} c J (maskOf c V) S K)
    (a : Windows n X Y) (g : 0 < n) (r : Network (region (arena n) c))
    (f : Local (arena n) c V (around (ceiling n) (500*n))) (N j : ℕ) :
    law s (relay s n c X Y j ∩ S ∩ scores s n c X Y N) ≤
      (∑' u, law s (halt s n c V X Y S u)) + K*((N+1:ℕ)*law s (reachedAt s n c X Y j)) := by
  rw [← one_mul (law s _),← Nat.cast_one (R := ℝ≥0∞)]
  refine charged (U := nearSet n) w id (fun _ => base X) _ ?_
  rintro ω ⟨⟨⟨P,Q,p,l,o,t,b,y,d⟩,m⟩,k⟩
  refine ⟨{p},by simp,?_⟩
  intro u hu
  obtain rfl := Finset.mem_singleton.mp hu
  by_cases no : Miss s (arena n) {X,Y} c V ω Q P
  · have out : u.1 ∉ around (ceiling n) (400*n) := fun e =>
      off_boundary t.1 b g (Or.inr (radius_le (by omega) e))
    exact Or.inl (collide (spec := fun q _ => ¬timeZero u ∧ q = base Y) r t l ⟨b,y⟩ m o
      (Or.inr ⟨by rw [y];exact a.2,out⟩) no)
  obtain ⟨F,G,rw⟩ := exchange_iff.mpr (not_not.mp no :
    Contact (unit c) (Q.letters.filter (litAt s (arena n) {X,Y} c V ω))
      (P.letters.filter (litAt s (arena n) {X,Y} c V ω)))
  have j' := returns_near t f rw
  have ee := rw.perm.length_eq
  rw [List.length_append,List.length_append] at ee
  refine Or.inr ⟨m,deliver t l (different X b).symm rw ?_⟩
  intro ξ x' z' i'
  exact ⟨⟨G,z',rw.exits.2.trans y,by omega⟩,notices_mem.mpr ⟨b,F,x',j'⟩,
    (Finset.card_le_card (i'.nearby_limit' t.1 l.1 ⟨rfl,rfl⟩ _)).trans
      ((Finset.card_insert_le ..).trans (Nat.succ_le_succ k))⟩

end Post
end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
