module

public import Toth.Corridor

/-! Track every source of a finite first-return path and the new links after compression. -/

@[expose] public section
noncomputable section
open Classical Function Set
namespace Toth
namespace Corridor

open Wiring.Ear
variable {A : Type*} {B : Type*} {P H W : A → Prop} {x y z q : A}
  {l m u v t w e : List A} {a b c : List (A × A)}
  {i j k n : ℕ} {f g : A → A → Prop}


open Excursion

def start : List A → A → A
  | [], z => z
  | x::_, _ => x

def Steps (f : A → A → Prop) : List A → A → Prop
  | [], _ => True
  | x::l, z => f x (start l z) ∧ Steps f l z

theorem start_append (l m : List A) (z : A) : start (l ++ m) z = start l (start m z) := by
  cases l <;> rfl

theorem steps_append : Steps f (l ++ m) z ↔ Steps f l (start m z) ∧ Steps f m z := by
  induction l with
  | nil => simp [Steps]
  | cons x l ih => simp only [List.cons_append,Steps,start_append,ih,and_assoc]

theorem Steps.change (h : Steps f l z) (eq : ∀ a ∈ l, ∀ b, f a b → g a b) : Steps g l z := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨eq _ List.mem_cons_self _ h.1,ih h.2 (fun a b => eq a (.tail _ b))⟩

theorem Steps.tail (h : Steps f (u ++ x::l) z) : Steps f (x::l) z :=
  (steps_append.mp h).2

theorem start_mem (h : l ≠ []) (z : A) : start l z ∈ l := by
  cases l with
  | nil => contradiction
  | cons x l => exact List.mem_cons_self

theorem Fold.starts (h : Fold H P l m a) (z : A) : start m z = start l z := by
  induction h generalizing z with
  | join _ _ i j => rw [start_append,start_append,i,j]
  | _ => rfl

theorem Fold.apply (h : Fold H P l m a) (t : Steps f l z)
    (same : ∀ x ∈ l, ¬ H x → ∀ y, f x y → g x y)
    (paid : ∀ d ∈ a, ∀ y, f d.2 y → g d.1 y) : Steps g m z := by
  induction h generalizing z with
  | pass h => exact t.change fun _ b => same _ b (h _ b)
  | bypass h j k => exact ⟨paid _ List.mem_cons_self _ (steps_append.mp t).2.1,trivial⟩
  | single h => exact ⟨paid _ List.mem_cons_self _ t.1,trivial⟩
  | join h j e r =>
    rw [steps_append,j.starts]
    exact ⟨e (steps_append.mp t).1 (fun _ b => same _ (List.mem_append_left _ b))
        (fun _ b => paid _ (List.mem_append_left _ b)),
      r (steps_append.mp t).2 (fun _ b => same _ (List.mem_append_right _ b))
        (fun _ b => paid _ (List.mem_append_right _ b))⟩

def Unique (f : A → A → Prop) := ∀ a b c, f a b → f a c → b = c

theorem meet_aux (h : Unique f) (i : Steps f (x::l) y) (j : Steps f (x::m) z) :
    y = z ∨ y ∈ m ∨ z ∈ l := by
  induction l generalizing x m with
  | nil =>
    have t : y = start m z := h _ _ _ i.1 j.1
    by_cases e : m = []
    · subst m; exact .inl t
    exact .inr (.inl (t.symm ▸ start_mem e z))
  | cons q l ih =>
    have t : q = start m z := h _ _ _ i.1 j.1
    cases m with
    | nil => exact .inr (.inr (List.mem_cons.mpr (.inl t.symm)))
    | cons r m =>
      obtain rfl : q = r := t
      exact (ih i.2 j.2).imp_right fun e => e.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem separate (h : Unique f) (i : Steps f l y) (j : Steps f m z)
    (e : y ≠ z) (u : y ∉ m) (v : z ∉ l) : l.Disjoint m := by
  rw [List.disjoint_left]
  intro x a b
  obtain ⟨p,t,rfl⟩ := List.append_of_mem a
  obtain ⟨q,r,rfl⟩ := List.append_of_mem b
  rcases meet_aux h i.tail j.tail with w|w|w
  · exact e w
  · exact u (List.mem_append_right _ (.tail _ w))
  exact v (List.mem_append_right _ (.tail _ w))

variable {U V : Set A}

structure Trip (f : A → A → Prop) (U : Set A) (x y : A) (l : List A) : Prop where
  route : Steps f l y
  first : start l y = x
  pos : l ≠ []
  nodup : l.Nodup
  final : y ∈ U
  stop : ∀ z ∈ l, z ∈ U → z = x

namespace Trip

theorem begin (h : Trip f U x y l) : x ∈ l := h.first ▸ start_mem h.pos y

theorem cut (h : Trip f U x y (u ++ z::v)) : Trip f U z y (z::v) := by
  refine ⟨h.route.tail,rfl,by simp,(List.nodup_append.mp h.nodup).2.1,h.final,?_⟩
  intro a e t
  have j := h.stop a (List.mem_append_right _ e) t
  have k₀ := h.first
  cases u with
  | nil => exact j.trans k₀.symm
  | cons b u =>
    exact ((List.nodup_append.mp h.nodup).2.2 b List.mem_cons_self a e
      ((show b = x from k₀).trans j.symm)).elim

theorem cons (t : f x z) (u : z ∉ U) (h : Trip f U z y l) : ∃ m, Trip f U x y m := by
  by_cases g : x ∈ l
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem g
    exact ⟨_,h.cut⟩
  refine ⟨x::l,⟨by rw [h.first];exact t,h.route⟩,rfl,by simp,List.nodup_cons.mpr
    ⟨g,h.nodup⟩,h.final,?_⟩
  intro a e j
  exact (List.mem_cons.mp e).resolve_right fun m => u (h.stop a m j ▸ j)

theorem lift (h : Arrival f U x y) : ∃ l, Trip f U x y l := by
  induction h with
  | last h b => exact ⟨[_],⟨h,trivial⟩,rfl,by simp,by simp,b,by simp⟩
  | head h a _ ih => obtain ⟨l,v⟩ := ih; exact v.cons h a

theorem follow (h : Trip f U x y l) : Arrival f U x y := by
  have e : ∃ u, l = x::u := by
    cases l with
    | nil => exact (h.pos rfl).elim
    | cons z l => exact ⟨_,congrArg (fun a => a::l) h.first⟩
  obtain ⟨l,rfl⟩ := e
  induction l generalizing x with
  | nil => exact .last h.route.1 h.final
  | cons z l ih =>
    have v : z ∉ U := fun b => (List.nodup_cons.mp h.nodup).1
      (List.mem_cons.mpr (.inl (h.stop z (by simp) b).symm))
    exact .head h.route.1 v (ih (h.cut (u := [x])))

theorem subset (h : Trip f U x y l) (r : U ⊆ V)
    (q : ∀ z ∈ l, z ∈ V → z = x) : Trip f V x y l :=
  ⟨h.route,h.first,h.pos,h.nodup,r h.final,q⟩

theorem locate (h : Trip f U x y l) (e : z ∈ l) (v : z ≠ x) :
    Arrival f (insert z U) x z := by
  cases l with
  | nil => contradiction
  | cons a l =>
    obtain rfl : a = x := h.first
    induction l generalizing a with
    | nil => exact (v (List.mem_singleton.mp e)).elim
    | cons b l ih =>
      have k := (List.mem_cons.mp e).resolve_left v
      by_cases u : z = b
      · subst z; exact .last h.route.1 (Set.mem_insert ..)
      have g : b ∉ insert z U := by
        intro d
        exact (List.nodup_cons.mp h.nodup).1 (List.mem_cons.mpr (.inl
          (h.stop b (by simp) ((Set.mem_insert_iff.mp d).resolve_left (Ne.symm u))).symm))
      exact .head h.route.1 g (ih b k u (h.cut (u := [a])))

theorem mem (h : Trip f U x y l) (r : Unique f) :
    z ∈ l ↔ z = x ∨ z ∉ U ∧ Arrival f (insert z U) x z := by
  constructor
  · intro b
    exact or_iff_not_imp_left.mpr fun v => ⟨mt (h.stop _ b) v,h.locate b v⟩
  rintro (rfl|⟨b,a⟩)
  · exact h.begin
  by_contra t
  have k := h.subset (Set.subset_insert z U) fun w e d =>
    h.stop w e ((Set.mem_insert_iff.mp d).resolve_left fun j => t (j ▸ e))
  exact b (a.unique k.follow r ▸ h.final)

end Trip

theorem Trip.shorten (h : Trip f U x y l) (d : Fold H P l m a)
    (same : ∀ x ∈ l, ¬ H x → ∀ y, f x y → g x y)
    (paid : ∀ d ∈ a, ∀ y, f d.2 y → g d.1 y) : Trip g U x y m := by
  have pos : m ≠ [] := by
    have e : ∀ {l m a}, Fold H P l m a → l ≠ [] → m ≠ ([] : List A) := by
      intro l m a u
      induction u with
      | pass => exact id
      | single | bypass => simp
      | join _ _ u v =>
        simp only [ne_eq,List.append_eq_nil_iff,not_and]
        exact fun h e t => v (h (not_not.mp fun g => u g e)) t
    exact e d h.pos
  exact ⟨d.apply h.route same paid,(d.starts _).trans h.first,pos,h.nodup.sublist d.sub,
    h.final,fun z e => h.stop z (d.sub.subset e)⟩

end Corridor
end Toth
