module

public import Toth.Wiring
public import Toth.OuterMask

/-! Erase loops only at ordinary units. Every surviving visit to an exceptional unit is retained as a separate occurrence. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Wiring

namespace Ear

variable {A U B : Type*} {cell : A → U} {v : U → Bool} {x y z : A}
  {p q r s l m e w u a d : List A} {H : A → Prop} {f g : A → A ⊕ B} {t : A ⊕ B}

def lit (cell : A → U) (v : U → Bool) (x : A) := v (cell x)

inductive Thin (cell : A → U) (v : U → Bool) : List A → List A → Prop
  | nil : Thin cell v [] []
  | pass {x : A} {p e} : v (cell x) = false → Thin cell v p e → Thin cell v (x::p) (x::e)
  | cut {x : A} {w p e} : v (cell x) = true → Block cell (cell x) (x::w) →
      Avoid cell (cell x) p → Thin cell v p e → Thin cell v ((x::w) ++ p) (x::e)

theorem thin (cell : A → U) (v : U → Bool) (p : List A) : ∃ e, Thin cell v p e := by
  cases p with
  | nil => exact ⟨_,.nil⟩
  | cons x l =>
    by_cases h : v (cell x) = false
    · obtain ⟨_,u⟩ := thin cell v l
      exact ⟨_,.pass h u⟩
    obtain ⟨p,t,q,g,w⟩ := last_visit (cell := cell) (u := cell x) (p := x::l) (by simp)
    cases p with
    | nil => simp [Block] at g
    | cons y p =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj q
      obtain ⟨_,u⟩ := thin cell v t
      exact ⟨_,.cut (Bool.eq_true_of_not_eq_false h) g w u⟩
termination_by p.length
decreasing_by all_goals simp_all

theorem Thin.sub (k : Thin cell v p e) : e.Sublist p := by
  induction k with
  | nil => exact .slnil
  | pass _ _ ih => exact .cons_cons _ ih
  | cut _ _ _ _ ih => exact .cons_cons _ (ih.trans (List.sublist_append_right ..))

theorem filtered_block (k : Block cell (cell x) (x::w)) (h : v (cell x) = true) :
    Block cell (cell x) (x::w.filter (lit cell v)) := by
  have e : (x::w).filter (lit cell v) = x::w.filter (lit cell v) := by simp [lit,h]
  obtain ⟨y,t,f,a⟩ := k
  rw [← e,Block,← List.filter_reverse,f,List.filter_cons_of_pos (show lit cell v y = true by
    rw [lit,a,h])]
  exact ⟨_,_,rfl,a⟩

theorem Thin.erasure (k : Thin cell v p e) :
    Erases cell (p.filter (lit cell v)) (e.filter (lit cell v)) := by
  induction k with
  | nil => exact .nil
  | pass h _ ih => simpa [lit,h] using ih
  | @cut x w p e h b a _ ih =>
    rw [List.filter_append,List.filter_cons_of_pos (show lit cell v x = true from h),
      List.filter_cons_of_pos (show lit cell v x = true from h)]
    exact .step (filtered_block b h) (fun z =>
      a (((List.filter_sublist ..).map cell).subset z)) ih

theorem Thin.thread {S : U → Set Site} {J : Set Site} {a b : Site}
    (k : Thin cell v p e) (h : Planar.Thread cell S J p a b) :
    Planar.Thread cell S J e a b := by
  induction k generalizing a with
  | nil => exact h
  | pass _ _ ih =>
    cases h with
    | cons t u f o => exact .cons t u f (ih o)
  | cut _ g _ _ ih =>
    obtain ⟨y,m,u⟩ := h.suffix g
    cases h with
    | cons t f _ _ => exact .cons t f m (ih u)

def Share (cell : A → U) (v : U → Bool) (e q : List A) :=
  ∃ i ∈ e.map cell, v i = true ∧ i ∈ q.map cell

theorem lit_mem {i : U} :
    i ∈ (p.filter (lit cell v)).map cell ↔ i ∈ p.map cell ∧ v i = true := by
  simp only [List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨x,⟨h,t⟩,rfl⟩
    exact ⟨⟨x,h,rfl⟩,t⟩
  rintro ⟨⟨x,h,rfl⟩,a⟩
  exact ⟨x,⟨h,a⟩,rfl⟩

theorem Thin.compare (k : Thin cell v p e) :
    Contact cell (p.filter (lit cell v)) (q.filter (lit cell v)) ↔ Share cell v e q := by
  rw [k.erasure.contact_iff]
  simp only [lit_mem,Share]
  exact exists_congr fun i => by tauto

open Planar

theorem Thin.counted {S : U → Set Site} {a b : Site} {r n : ℕ}
    (k : Thin cell v p e) (h : Thread cell S ∅ p a b)
    (f : Rim (touched cell S q) r n) (net : Network S) (part : Partitioned S)
    (ha : a ∈ square r) (hb : b ∉ square n)
    (miss : ¬ Contact cell (p.filter (lit cell v)) (q.filter (lit cell v))) :
    ∃ i ∈ e.map cell, v i = false ∧ i ∈ q.map cell ∧
      ∃ z ∈ S i, z ∈ square n ∧ z ∉ square r := by
  let V := insert a (insert b (touched cell S e))
  have u := (k.thread h).walk net (V := V) (empty_subset _)
    (fun _ m => .inr (.inr m)) (.inl rfl) (.inr (.inl rfl))
  obtain ⟨z,⟨⟨⟨i,j,g⟩,l⟩,o⟩,w⟩ := f.blocks ha hb u
  rcases w with rfl|rfl|⟨v',m,t⟩
  · contradiction
  · contradiction
  obtain rfl := part i v' z g t
  exact ⟨i,m,Bool.eq_false_iff.mpr fun d => miss (k.compare.mpr ⟨i,m,d,j⟩),j,z,g,l,o⟩

end Ear
end Wiring
end Toth
