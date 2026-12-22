module

public import Toth.Proximity

/-! The interior buffer of each window and the two loops retained by the coarsened records. -/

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

def Windows (n : ℕ) (X Y : Site) :=
  X ∈ around (floor n) (64*n) ∧ Y ∈ around (ceiling n) (64*n)

def Fine (n : ℕ) (c : Site → I) :=
  ∀ x ∈ arena n, ∀ y ∈ arena n, c x = c y → span x y ≤ n

def nearSet (n : ℕ) := around (floor n) (500*n) ∪ around (ceiling n) (500*n)

theorem Windows.ne (a : Windows n X Y) (h : 0 < n) : X ≠ Y := by
  rintro rfl
  simp [Windows,around,square_iff,floor,ceiling,originAt,south,north] at a
  omega

theorem buffered (h : 0 < n) (e : X ∈ nearSet n) (m : span X Y ≤ 5*n) :
    Y ∈ arena n := by
  rw [arena_iff h]
  simp [nearSet,around,square_iff,floor,ceiling,originAt,south,north] at e
  unfold span at m
  omega

theorem radius_le (a : i ≤ j) : around z i ⊆ around z j := by
  intro x e
  simp [around,square_iff] at e ⊢
  omega

theorem Windows.inside (a : Windows n X Y) (h : 0 < n) :
    X ∈ arena n ∧ Y ∈ arena n :=
  ⟨buffered h (Or.inl (radius_le (by omega) a.1)) (by simp [span]),
    buffered h (Or.inr (radius_le (by omega) a.2)) (by simp [span])⟩

theorem Fine.inset (a : Fine n c) (k : 0 < n) :
    Inset (arena n) c (nearSet n) n := by
  intro g e y m z r f t
  have u := a _ m _ r f
  have w : span (src (arena n) g.2.1) (dst (arena n) g.2.1) ≤ 1 := by
    unfold src dst
    split <;> simp [span,tip] <;> cases g.2.1.2 <;> decide
  by_contra! b
  apply e.1
  apply buffered k t
  have b₁ := b (false,false)
  have b₂ := b (false,true)
  have b₃ := b (true,false)
  have b₄ := b (true,true)
  simp [coord,axis,entry] at b₁ b₂ b₃ b₄
  unfold span at w u ⊢
  omega

def Double (n : ℕ) (c : Site → I) (w : List Point) :=
  surrounds (floor n) (touched (unit c) (region (arena n) c) w) (64*n) (400*n) ∧
  ∃ a b, w = a++b ∧ ¬Hits (arena n) c (around (floor n) (500*n)) b ∧
    surrounds (ceiling n) (touched (unit c) (region (arena n) c) b) (64*n) (400*n)

theorem Direct.double {l : List Site} {w : List Point} (a : Direct n l) (k : Fine n c)
    (e : Runs (l.map c) (w.map (unit c))) (t : ∀ z ∈ l, z ∈ arena n) : Double n c w := by
  refine ⟨a.2.1.mono (reached e.same t),?_⟩
  obtain ⟨u,v,rfl,h,j⟩ := a.2.2
  obtain ⟨a,b,l,g⟩ := e.suffix_eq (u.map c) (v.map c) (by simp)
  obtain ⟨l₁,l₂,f,rfl,rfl⟩ := List.map_eq_append_iff.mp l
  have y (x) (hx : x ∈ v) := t _ (List.mem_append_right u hx)
  refine ⟨l₁,l₂,f,?_,j.mono (reached g y)⟩
  rintro ⟨z,⟨w,hw,m⟩,b⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((g w).mpr hw)
  have i := Finset.mem_filter.mp (show z ∈ area (arena n) c (c x) from m)
  have e := k _ (y x hx) _ i.1 i.2.symm
  apply h _ hx
  simp [around,square_iff] at b ⊢
  unfold span at e
  omega

theorem journey_cuts (t : Journey s ω D ∅ p q l)
    (h : ∀ z ∈ l.map Prod.fst, z ∉ C) : Journey s ω D C p q l := by
  induction t with
  | nil => exact .nil
  | cons a b _ ih =>
    exact .cons ⟨a.1,fun _ => h _ (by simp)⟩ b (ih fun z f => h _ (by simp [f]))

theorem runner (a : Windows n X Y) (k : Fine n c) (e : p ∈ runners s n ω) :
    ¬timeZero p ∧ ∃ P, Starts s ω (arena n) {X,Y} c p P ∧ P.terminal.1 ∉ arena n ∧
      Double n c P.letters := by
  obtain ⟨b,l,t,g⟩ := watch e
  have h : Room.port s ω (arena n) {X,Y} p := by
    rcases b with ⟨_,u,_⟩|w
    · exact (Set.notMem_empty _ u).elim
    exact Or.inr w
  have v : ¬timeZero p := by
    rcases b with ⟨_,u,_⟩|⟨_,_,_,_,_,rfl⟩
    · exact (Set.notMem_empty _ u).elim
    simp [entry,timeZero]
  have w : (dest s ω (arena n) ∅ p).1 ∉ arena n := fun z =>
    b.stop ⟨z,fun _ => Set.notMem_empty _⟩
  have t' := journey_cuts (C := {X,Y}) t (by
    intro z i
    have f := g.1 z i
    rintro (rfl|rfl)
    · exact f.1 a.1
    exact f.2 a.2)
  obtain ⟨P,u,o,m⟩ := t'.route ⟨b.inside,fun f => (v f).elim⟩ (fun d => w d.1) h c
  refine ⟨v,P,u,by rw [o];exact w,g.double k ?_ ?_⟩
  · rw [List.map_map];exact m
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact (t.mem hx).1

end Post
end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
