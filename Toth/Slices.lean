module

public import Toth.BarPrices

/-! Select consecutive pieces of the actual walk, keeping their shared turns when cutting the list. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}

variable {v w t : List Site} {R : ℕ} {B₀ : Bar} {P₀ Q₀ : List Bar}

def Contiguous (v : List Site) := v.IsChain (fun x y => span x y ≤ 1)

theorem traces (e : Journey s ω D C p q l) : Contiguous (l.map Prod.fst) := by
  induction e with
  | nil => simp [Contiguous]
  | @cons p q r l _ h j ih =>
    cases j with
    | nil => simp [Contiguous]
    | cons _ _ _ =>
      rw [Contiguous,List.map_cons,List.map_cons,List.isChain_cons_cons]
      exact ⟨(Reverse.pair h).1 ▸ mirror_step h.valid,ih⟩

theorem Contiguous.part (a : Contiguous (v++x::w)) : Contiguous (v++[x]) :=
  List.IsChain.prefix a ⟨w,by simp⟩

theorem Contiguous.tail (a : Contiguous (v++x::w)) : Contiguous (x::w) :=
  List.IsChain.suffix a ⟨v,rfl⟩

theorem go (a : Contiguous (x::v)) (e : (x::v).getLast? = some y)
    (k : ∀ z ∈ x::v, z ∈ U) : Walk U x y := by
  induction v generalizing x with
  | nil =>
    have : x = y := by simpa using e
    subst y
    exact .stay (k _ (by simp))
  | cons z t ih =>
    obtain ⟨d,h⟩ := List.isChain_cons_cons.mp a
    rw [List.getLast?_cons_cons] at e
    exact (Walk.more (.stay (k x (by simp))) d (k z (by simp))).join
      (ih h e (fun _ m => k _ (List.mem_cons_of_mem _ m)))

theorem split_course (l : L ≠ []) (m : M ≠ []) (h : Fits point (M++L) v) :
    ∃ a x b, v = a++x::b ∧ Fits point L (a++[x]) ∧ Fits point M (x::b) := by
  induction M generalizing v with
  | nil => contradiction
  | cons U M ih =>
    cases M with
    | nil =>
      cases L with
      | nil => contradiction
      | cons W L =>
        rw [List.cons_append,List.nil_append,Fits] at h
        simpa only [Fits] using h
    | cons W M =>
      rw [List.cons_append,List.cons_append,Fits] at h
      obtain ⟨d,y,e,rfl,f,w⟩ := h
      obtain ⟨a,x,b,t,h,j⟩ := ih (by simp) f
      obtain ⟨p,k,r⟩ : ∃ p, x::b = p++[y] ∧ d = a++p := by
        have z := congrArg List.getLast? t
        have h₁ : (x::b).getLast? = some y := by
          simp only [List.getLast?_append,List.getLast?_singleton] at z
          cases b <;> simpa using z.symm
        obtain ⟨p,k⟩ := List.getLast?_eq_some_iff.mp h₁
        rw [k,← List.append_assoc] at t
        exact ⟨p,k,List.append_cancel_right t⟩
      refine ⟨a,x,b++e,?_,h,?_⟩
      · rw [r,List.append_assoc]
        have v := congrArg (fun l => l ++ e) k
        simpa using congrArg (fun l => a ++ l) v.symm
      rw [Fits]
      exact ⟨p,y,e,by simpa using congrArg (fun l => l++e) k,k ▸ j,w⟩

def Slice (n j : ℕ) (U : Set Site) (Z : List Bar) :=
  ∃ v, Contiguous v ∧ Fits point (footprint n j Z) v ∧ ∀ z ∈ v, z ∈ U

theorem Slice.skip (e : Slice n j U (a::b::Z)) : Slice n j U (b::Z) := by
  obtain ⟨v,k,h,m⟩ := e
  rw [footprint,List.map_cons,List.map_cons,Fits] at h
  obtain ⟨p,x,q,rfl,h,_⟩ := h
  exact ⟨_,k.part,h,fun z a => m _ (by simp at a ⊢;tauto)⟩

theorem Slice.restrict (h : Slice n j U (P₀ ++ b::Z)) : Slice n j U (b::Z) := by
  induction P₀ with
  | nil => exact h
  | cons a P ih =>
    apply ih
    rw [List.cons_append] at h
    cases P <;> exact h.skip

theorem Slice.through (e : Slice n j U (a::b::r::Z)) :
    ∃ x ∈ lane n j a, ∃ y ∈ lane n j r, Walk (U ∩ lane n j b) x y := by
  obtain ⟨v,k,h,m⟩ := e
  simp only [footprint,List.map_cons] at h
  rw [Fits] at h
  obtain ⟨p,x,q,rfl,f,g⟩ := h
  rw [Fits] at f
  obtain ⟨d,y,w,i,t,l⟩ := f
  have a : Contiguous (p++[x]) := k.part
  have v : ∀ z ∈ p++[x], z ∈ U := fun z t => m _ (by simp at t ⊢;tauto)
  have z : (p++[x]).getLast? = some x := by simp
  rw [i] at a v z
  have j₀ : (y::w).getLast? = some x := by cases w <;> simpa using z
  exact ⟨x,g _ (by simp) (Set.mem_singleton _),y,t.end_subset (Set.mem_singleton _),
    (go (U := U ∩ lane n j b) a.tail j₀ fun z m => ⟨v _ (by simp [m]),l _ m (Set.mem_singleton _)⟩).flip⟩

end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
