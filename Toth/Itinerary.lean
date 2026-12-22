module

public import Toth.Gains

/-! An ordered list of corridors with one shared letter at each turn, unchanged by compressing consecutive visits. -/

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

variable {I J : Type*} {v w a b p q : List I} {x y : I} {U W : Set Site} {L : List (Set Site)}
  {f : I → Set Site} {g : J → Set Site} {c : I → J}

theorem again (e : Runs (x::v) w) : Runs (x::x::v) w := by
  cases e with
  | cons t => exact .duplicate (.cons t)
  | duplicate t => exact .duplicate (.duplicate t)

theorem compress (t : Runs v w) (e : v = a ++ x::b) :
    ∃ p q, w = p ++ x::q ∧ Runs (a++[x]) (p++[x]) ∧ Runs (x::b) (x::q) := by
  induction t generalizing a with
  | nil => simp at e
  | @cons y v w h ih =>
    cases a with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨[],w,rfl,.cons .nil,.cons h⟩
    | cons z a =>
      obtain ⟨rfl,l⟩ := List.cons.inj e
      obtain ⟨p,q,rfl,u,t⟩ := ih l
      exact ⟨_::p,q,rfl,.cons u,t⟩
  | @duplicate y v w h ih =>
    cases a with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨[],w,rfl,.cons .nil,.duplicate h⟩
    | cons z a =>
      obtain ⟨rfl,l⟩ := List.cons.inj e
      obtain ⟨p,q,d,u,t⟩ := ih l
      refine ⟨p,q,d,?_,t⟩
      cases a with
      | nil =>
        obtain ⟨rfl,_⟩ := List.cons.inj l
        exact again u
      | cons r a =>
        obtain ⟨rfl,_⟩ := List.cons.inj l
        exact again u

theorem expand (t : Runs v w) (e : w = a ++ x::b) :
    ∃ p q, v = p ++ x::q ∧ Runs (p++[x]) (a++[x]) ∧ Runs (x::q) (x::b) := by
  induction t generalizing a with
  | nil => simp at e
  | @cons y v w h ih =>
    cases a with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨[],v,rfl,.cons .nil,.cons h⟩
    | cons z a =>
      obtain ⟨rfl,l⟩ := List.cons.inj e
      obtain ⟨p,q,rfl,u,t⟩ := ih l
      exact ⟨_::p,q,rfl,.cons u,t⟩
  | @duplicate y v w h ih =>
    cases a with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨[],_::v,rfl,.cons .nil,.duplicate h⟩
    | cons z a =>
      obtain ⟨rfl,l⟩ := List.cons.inj e
      obtain ⟨p,q,d,u,t⟩ := ih (a := y::a) e
      cases p with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj d
        exact ⟨[y],_,rfl,.duplicate u,t⟩
      | cons j p =>
        obtain ⟨rfl,l⟩ := List.cons.inj d
        exact ⟨y::y::p,_,by simp [l],.duplicate u,t⟩


def Sits (f : I → Set Site) (U : Set Site) (v : List I) :=
  ∀ i ∈ v, f i ⊆ U

def Fits (f : I → Set Site) : List (Set Site) → List I → Prop
  | [], _ => True
  | [U], v => Sits f U v
  | U :: W :: L, v => ∃ p x q, v = p++x::q ∧ Fits f (W::L) (p++[x]) ∧ Sits f U (x::q)

theorem fits_runs (t : Runs v w) : Fits f L v ↔ Fits f L w := by
  induction L generalizing v w with
  | nil => rw [Fits,Fits]
  | cons U l ih =>
    cases l with
    | nil =>
      simp only [Fits,Sits]
      exact forall_congr' fun x => imp_congr (t.same x) Iff.rfl
    | cons W L =>
      rw [Fits,Fits]
      constructor
      · rintro ⟨a,x,b,e,h,k⟩
        obtain ⟨p,q,y,m,j⟩ := compress t e
        exact ⟨p,x,q,y,(ih m).mp h,fun z l => k z ((j.same z).mpr l)⟩
      rintro ⟨a,x,b,e,h,k⟩
      obtain ⟨p,q,y,m,j⟩ := expand t e
      exact ⟨p,x,q,y,(ih m).mpr h,fun z l => k z ((j.same z).mp l)⟩

theorem cut_map {l r : List J} {y : J} (e : v.map c = l ++ y::r) :
    ∃ a x b, v = a++x::b ∧ a.map c = l ∧ c x = y ∧ b.map c = r := by
  obtain ⟨a,d,k,i,j⟩ := List.map_eq_append_iff.mp e
  cases d with
  | nil => contradiction
  | cons x b =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj j
    exact ⟨_,_,_,k,i,rfl,rfl⟩

theorem fits_map : Fits g L (v.map c) ↔ Fits (g ∘ c) L v := by
  induction L generalizing v with
  | nil => rw [Fits,Fits]
  | cons U l ih =>
    cases l with
    | nil => simp [Fits,Sits]
    | cons W L =>
      rw [Fits,Fits]
      constructor
      · rintro ⟨a,y,b,e,h,k⟩
        obtain ⟨p,x,q,rfl,rfl,rfl,rfl⟩ := cut_map e
        exact ⟨p,x,q,rfl,(ih).mp (by simpa using h),by simpa [Sits] using k⟩
      rintro ⟨a,x,b,rfl,h,k⟩
      exact ⟨a.map c,c x,b.map c,by simp,by simpa using ih.mpr h,by simpa [Sits] using k⟩



def point (x : Site) := ({x} : Set Site)

theorem Fits.has (h : Fits f (U::L) v) (a : x ∈ v) :
    ∃ W ∈ U::L, f x ⊆ W := by
  induction L generalizing U v with
  | nil => rw [Fits] at h; exact ⟨U,by simp,h _ a⟩
  | cons W L ih =>
    rw [Fits] at h
    obtain ⟨p,i,q,rfl,t,m⟩ := h
    rcases List.mem_append.mp a with l|l
    · obtain ⟨V,u,k⟩ := ih t (List.mem_append_left _ l)
      exact ⟨V,List.mem_cons_of_mem _ u,k⟩
    exact ⟨U,by simp,m _ l⟩

theorem Fits.change {g : I → Set Site} {M : List (Set Site)} (h : Fits f L v)
    (e : List.Forall₂ (fun U W => ∀ x ∈ v, f x ⊆ U → g x ⊆ W) L M) :
    Fits g M v := by
  induction L generalizing v M with
  | nil => cases e;rw [Fits];trivial
  | cons U L ih =>
    cases e with
    | cons k e =>
      cases L with
      | nil =>
        cases e
        rw [Fits] at h ⊢
        exact fun i j => k i j (h _ j)
      | cons W L =>
        cases e with
        | cons m j =>
          rw [Fits] at h ⊢
          obtain ⟨p,x,q,rfl,a,t⟩ := h
          have u : ∀ i ∈ p++[x], i ∈ p++x::q := by simp;grind
          refine ⟨_,_,_,rfl,ih a ?_,fun i z => k _ (List.mem_append_right p z) (t i z)⟩
          refine .cons (fun i z => m _ (u i z)) ?_
          exact j.imp fun _ _ y i z => y _ (u i z)

theorem Fits.end_subset (h : Fits f (U::L) (p++[x])) : f x ⊆ U := by
  cases L with
  | nil => rw [Fits] at h;exact h _ (by simp)
  | cons W L =>
    rw [Fits] at h
    obtain ⟨a,y,b,e,_,k⟩ := h
    apply k
    have u : x ∈ (y::b).reverse := by
      have v := congrArg List.reverse e
      simp only [List.reverse_append,List.reverse_singleton] at v
      cases z : (y::b).reverse with
      | nil => simp at z
      | cons c q =>
        rw [z] at v
        simp only [List.cons_append,List.cons.injEq] at v
        simp [v.1]
    exact List.mem_reverse.mp u


end Course
end Tube
end Account
end Room
end Trace
end Toth
