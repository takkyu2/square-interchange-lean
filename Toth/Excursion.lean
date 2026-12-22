module

public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate

/-! Changing the stopping set of a deterministic relation, including starts at stopping states. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Excursion

variable {A B : Type*} {p q r : A} {U V : Set A} {H K : A → A → Prop}

inductive Arrival (H : A → A → Prop) (U : Set A) : A → A → Prop
  | last {p q : A} : H p q → q ∈ U → Arrival H U p q
  | head {p q r : A} : H p q → q ∉ U → Arrival H U q r → Arrival H U p r

theorem Arrival.mem (h : Arrival H U p q) : q ∈ U := by
  induction h with
  | last _ a => exact a
  | head _ _ _ ih => exact ih

theorem Arrival.unique (h : Arrival H U p q) (g : Arrival H U p r)
    (d : ∀ a b c, H a b → H a c → b = c) : q = r := by
  induction h with
  | last a b =>
    cases g with
    | last k _ => exact d _ _ _ a k
    | head k l _ => exact (l ((d _ _ _ a k) ▸ b)).elim
  | head a b _ ih =>
    cases g with
    | last k l => exact (b ((d _ _ _ a k).symm ▸ l)).elim
    | head k _ w => exact ih ((d _ _ _ a k).symm ▸ w)

theorem Arrival.chain (h : Arrival H V p q) (a : U ⊆ V) (m : q ∉ U)
    (g : Arrival H U q r) : Arrival H U p r := by
  induction h with
  | last k _ => exact .head k m g
  | head k b _ ih => exact .head k (mt (@a _) b) (ih m g)

theorem Arrival.up (h : Arrival H V p q) (a : U ⊆ V) (m : q ∈ U) :
    Arrival H U p q := by
  induction h with
  | last k _ => exact .last k m
  | head k b _ ih => exact .head k (mt (@a _) b) (ih m)

theorem Arrival.before (h : Arrival (Arrival H V) U q r) (a : H p q) (m : q ∉ V) :
    Arrival (Arrival H V) U p r := by
  cases h with
  | last k b => exact .last (.head a m k) b
  | head k b g => exact .head (.head a m k) b g

theorem refine_iff (a : U ⊆ V) : Arrival H U p q ↔ Arrival (Arrival H V) U p q := by
  constructor
  · intro h
    induction h with
    | last k b => exact .last (.last k (a b)) b
    | @head x y z k b _ ih =>
      by_cases m : y ∈ V
      · exact .head (.last k m) b ih
      exact ih.before k m
  intro h
  induction h with
  | last k b => exact k.up a b
  | head k b _ ih => exact k.chain a b ih

theorem Arrival.map_on {T : Set B} {J : B → B → Prop} (h : Arrival H U p q)
    {f : A → B} (b : ∀ x, x ∈ U ↔ f x ∈ T) (g : ∀ x ∈ V, ∀ y, H x y → J (f x) (f y) ∧ y ∈ V)
    (a : p ∈ V) : Arrival J T (f p) (f q) := by
  induction h with
  | last k e => exact .last (g _ a _ k).1 ((b _).mp e)
  | head k e _ ih =>
    exact .head (g _ a _ k).1 (mt (b _).mpr e) (ih (g _ a _ k).2)

theorem Arrival.transport (h : Arrival H U p q) (g : ∀ x ∈ V, ∀ y, H x y → K x y ∧ y ∈ V)
    (a : p ∈ V) : Arrival K U p q :=
  h.map_on (f := id) (fun _ => Iff.rfl) g a

theorem refine_congr {W : Set A} (a : U ⊆ V) (b : U ⊆ W)
    (g : ∀ x ∈ V, ∀ y, Arrival H V x y → Arrival K W x y)
    (h : Arrival H U p q) (m : p ∈ V) : Arrival K U p q :=
  (refine_iff b).mpr (((refine_iff a).mp h).transport (fun x hx y k => ⟨g x hx y k,k.mem⟩) m)

def graph (f : A → A) (x y : A) := f x = y

theorem iterator {f : A → A} :
    Arrival (graph f) U p q ↔
      ∃ n : ℕ, f^[n+1] p = q ∧ q ∈ U ∧ ∀ j < n, f^[j+1] p ∉ U := by
  constructor
  · intro h
    induction h with
    | last k a => exact ⟨0,k,a,by simp⟩
    | @head x y z k a _ ih =>
      obtain ⟨n,rfl,m,b⟩ := ih
      change f x = y at k
      subst y
      refine ⟨n+1,rfl,m,?_⟩
      rintro (_|j) e
      · exact a
      exact b j (Nat.lt_of_succ_lt_succ e)
  rintro ⟨n,rfl,a,b⟩
  induction n generalizing p with
  | zero => exact .last rfl a
  | succ n ih =>
    exact .head (q := f p) rfl (b 0 (by omega)) (ih a fun j e => b (j+1) (by omega))

end Excursion
end Toth
