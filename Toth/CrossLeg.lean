module

public import Toth.CourseTurn

/-! Only the last leg must intersect the new one. Earlier self-intersections do not change the order of turns. -/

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

open Ear Seal

variable {v : I → Bool} {V : Finset Point → I → Bool} {F G : Route}
  {a b t : List Point} {u : Point}

def edgeOf (A : Set Site) := {x | ∃ y ∈ A, span y x ≤ 1}

def start (A : Set Site) (L : List (Set Site)) := L.head?.getD (edgeOf A)

def Forced (A B C E U W : Set Site) (L : List (Set Site)) :=
  ∀ a ∈ start A L, ∀ b ∈ B, ∀ x ∈ edgeOf C, ∀ y ∈ E,
    ∀ S ⊆ U, ∀ T ⊆ W,
      Walk (insert b S) a b → Walk (insert y T) x y → ∃ z ∈ S, z ∈ T

theorem covers (t : Sits (reads D c) U l) :
    touched (unit c) (region D c) l ⊆ U := by
  rintro z ⟨_,a,y⟩
  obtain ⟨x,e,rfl⟩ := List.mem_map.mp a
  exact t _ e y

theorem terminal_part (i : Starts s ω D ∅ c p P) (a : (mirror p).1 ∈ A)
    (h : Fits (reads D c) (U::L) P.letters)
    (j : Hidden (reads D c) (lit (unit c) v) L P.letters) :
    ∃ x b t, P.letters = t ++ x::b ∧ x.1 ∈ start A L ∧
      Sits (reads D c) U (x::b) ∧ ∀ y ∈ t, v (unit c y) = false := by
  cases L with
  | nil =>
    obtain ⟨l,e,_⟩ := i.shape
    rw [Fits,e] at h
    exact ⟨p,l,[],e,⟨_,a,edge_in i.1⟩,h,by simp⟩
  | cons W L =>
    obtain ⟨t,x,b,e,y,u,k⟩ := last_slice h j
    have f := i.read x (by simp [e])
    exact ⟨_,_,_,e,y (Finset.mem_filter.mpr ⟨f.mem,rfl⟩),u,k⟩

def jam (s : ℝ) (D : Finset Site) (A B C E U W : Set Site) (L : List (Set Site))
    (c : Site → I) (V : Finset Point → I → Bool) (Y : Set Sample) (p q : Point) :=
  {ω ∈ Y |
    let v := V (keys (data s D ∅ c ω))
    let k := lit (unit c) v
    ∃ (P Q : Route) (e : List Point), Starts s ω D ∅ c p P ∧ Starts s ω D ∅ c q Q ∧
      (mirror p).1 ∈ A ∧ P.terminal.1 ∈ B ∧ (mirror q).1 ∈ C ∧ Q.terminal.1 ∈ E ∧
      Fits (reads D c) (U::L) P.letters ∧ Sits (reads D c) W Q.letters ∧
      Thin (unit c) v P.letters e ∧
      ¬Contact (unit c) (P.letters.filter k) (Q.letters.filter k) ∧
      ∃ i ∈ e.map (unit c), v i = false ∧ i ∈ Q.letters.map (unit c) ∧
        region D c i ⊆ U ∧ region D c i ⊆ W}

theorem common (net : Network (region D c)) (f : Forced A B C E U W L)
    (i : Starts s ω D ∅ c p P) (j : Starts s ω D ∅ c q Q)
    (a : (mirror p).1 ∈ A) (b : P.terminal.1 ∈ B) (g : (mirror q).1 ∈ C)
    (h : Q.terminal.1 ∈ E) (l : Fits (reads D c) (U::L) P.letters)
    (k : Sits (reads D c) W Q.letters)
    (o : Hidden (reads D c) (lit (unit c) v) L P.letters)
    (m : ¬Contact (unit c) (P.letters.filter (lit (unit c) v))
      (Q.letters.filter (lit (unit c) v))) :
    ∃ e, Thin (unit c) v P.letters e ∧
      ∃ u ∈ e.map (unit c), v u = false ∧ u ∈ Q.letters.map (unit c) ∧
        region D c u ⊆ U ∧ region D c u ⊆ W := by
  obtain ⟨x,b',t,d,e,r,w⟩ := terminal_part i a l o
  obtain ⟨u,y⟩ := thin (unit c) v (x::b')
  have α : Thin (unit c) v P.letters (t++u) := by rw [d];exact passes w y
  have β := walk_from net (α.thread i.thread) (i.read x (by simp [d])).mem (survives y)
  have γ := walk_from net (a := []) (b := Q.letters) j.thread j.1.inside
    (by obtain ⟨_,l,_⟩ := j.shape;exact ⟨_,l⟩)
  have k' : Sits (reads D c) U u := fun _ z => r _ (y.sub.subset z)
  obtain ⟨z,⟨u₁,y₁,e₁⟩,⟨u₂,y₂,e₂⟩⟩ := f _ e _ b _ ⟨_,g,edge_in j.1⟩ _ h
    _ (covers k') _ (covers k) β γ
  obtain rfl := area_partition D c _ _ _ e₁ e₂
  have v₁ : u₁ ∈ (t++u).map (unit c) := by simp [y₁]
  refine ⟨_,α,u₁,v₁,Bool.eq_false_iff.mpr (fun z => m (α.compare.mpr ⟨_,v₁,z,y₂⟩)),y₂,?_,?_⟩
  · obtain ⟨_,e,rfl⟩ := List.mem_map.mp y₁;exact k' _ e
  obtain ⟨_,e,rfl⟩ := List.mem_map.mp y₂;exact k _ e

end Course
end Tube
end Account
end Room
end Trace
end Toth
