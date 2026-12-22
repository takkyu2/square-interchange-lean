module

public import Toth.Ride

/-! A visible switch at the last turn retains all previously prescribed parts of a path. -/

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

def Hidden (f : Point → Set Site) (keep : Point → Bool) (L : List (Set Site)) (l : List Point) :=
  ∀ x ∈ l, ∀ S ∈ L, f x ⊆ S → keep x = false

theorem Fits.before {f : Point → Set Site} {k : Point → Bool}
    (h : Fits f (U::L) (a++p::t)) (j : Hidden f k L (a++p::t)) (m : k p = true) :
    Fits f (U::L) (a++[p]) := by
  cases L with
  | nil =>
    rw [Fits] at h ⊢
    exact fun i z => h i (by simp at z ⊢;tauto)
  | cons W L =>
    rw [Fits] at h ⊢
    obtain ⟨d,x,b,e,r,s⟩ := h
    have n : p ∉ d++[x] := by
      intro y
      obtain ⟨V,u,l⟩ := r.has y
      exact Bool.noConfusion (m.symm.trans (j p (by simp) V u l))
    rcases List.append_eq_append_iff.mp e with ⟨w,g,f⟩|⟨w,g,f⟩
    · subst d
      cases w with
      | nil => exact (n (by simp [(List.cons.inj f).1])).elim
      | cons y w => exact (n (by simp [(List.cons.inj f).1])).elim
    subst a
    cases w with
    | nil => exact (n (by simp [(List.cons.inj f).1])).elim
    | cons y w =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj f
      refine ⟨d,_,w++[p],by simp,r,fun i z => s i ?_⟩
      change i ∈ x::(w ++ p::t)
      simp at z ⊢
      tauto

theorem append_turn {k : Point → Bool}
    (h : Fits (reads D c) (U::L) P.letters) (j : Hidden (reads D c) k L P.letters)
    (l : Sits (reads D c) W Q.letters)
    (e : Exchange (unit c) k P Q F G) :
    Fits (reads D c) (W::U::L) F.letters := by
  obtain ⟨r,x,t,b,y,d,hp,hq,a,rfl,rfl⟩ := e
  rw [hp] at h j
  rw [hq] at l
  rw [Fits]
  refine ⟨r,x,d,rfl,h.before j a.1,fun i v => ?_⟩
  rcases List.mem_cons.mp v with rfl|v
  · change region D c (unit c _) ⊆ W
    rw [a.2.2.unit]
    exact l _ (by simp)
  exact l _ (by simp [v])

theorem passes (a : ∀ x ∈ t, v (unit c x) = false)
    (u : Thin (unit c) v l b) : Thin (unit c) v (t++l) (t++b) := by
  induction t with
  | nil => exact u
  | cons x t ih => exact .pass (a _ (by simp)) (ih fun _ m => a _ (by simp [m]))

theorem last_slice (h : Fits (reads D c) (U::W::L) P.letters)
    (j : Hidden (reads D c) (lit (unit c) v) (W::L) P.letters) :
    ∃ a x b, P.letters = a++x::b ∧ reads D c x ⊆ W ∧ Sits (reads D c) U (x::b) ∧
      ∀ y ∈ a, v (unit c y) = false := by
  rw [Fits] at h
  obtain ⟨a,x,b,e,k,u⟩ := h
  refine ⟨_,_,_,e,k.end_subset,u,fun y z => ?_⟩
  obtain ⟨S,r,d⟩ := k.has (List.mem_append_left _ z)
  exact j y (by rw [e];simp [z]) S r d

theorem survives (t : Thin (unit c) v (p::l) b) : ∃ t, b = p::t := by
  cases t <;> simp

theorem walk_from (n : Network (region D c)) (t : Thread (unit c) (region D c) ∅ (a++b) p.1 q.1)
    (e : x.1 ∈ D) (l : ∃ t, b = x::t) :
    Walk (insert q.1 (touched (unit c) (region D c) b)) x.1 q.1 := by
  obtain ⟨d,rfl⟩ := l
  rw [show a++x::d = (a++[x])++d by simp] at t
  obtain ⟨y,k,v⟩ := t.suffix (u := unit c x) ⟨_,a.reverse,by simp,rfl⟩
  have i : x.1 ∈ region D c (unit c x) := Finset.mem_filter.mpr ⟨e,rfl⟩
  have h : region D c (unit c x) ⊆ insert q.1 (touched (unit c) (region D c) (x::d)) :=
    fun _ z => .inr ⟨_,by simp,z⟩
  refine ((n _ _ i _ k).mono h).join (v.walk n (empty_subset _) ?_ (h k) (.inl rfl))
  rintro _ ⟨_,l,g⟩
  exact .inr ⟨_,by simp [l],g⟩

end Course
end Tube
end Account
end Room
end Trace
end Toth
