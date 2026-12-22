module

public import Toth.Locator

/-! Finite side information for the simultaneous inverse, read against the modified wiring alone. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Wiring

namespace Ear

variable {A U B : Type*} {cell : A → U} {v : U → Bool} {x y z : A}
  {p q r s l m e w u a d : List A} {H : A → Prop} {f g : A → A ⊕ B} {t : A ⊕ B}
variable {J : List (Job A)} {j : Job A}

variable {I : Type*} {V : Finset (A ⊕ B)} {ok : A → Prop} {index : A → I}

def Positions (cell : A → U) (ok : A → Prop) (index : A → I) : Prop :=
  ∀ x y, ok x → ok y → cell x = cell y → index x = index y → x = y

def Decode (cell : A → U) (H : A → Prop) (e : List A) (g : A → A ⊕ B)
    (ok : A → Prop) (index : A → I) {V : Finset (A ⊕ B)}
    (code : V → Option I) (x y : A) :=
  ok y ∧ cell x = cell y ∧ ∃ u : V, code u = some (index y) ∧ Find cell H e g u x

def Docket (cell : A → U) (H : A → Prop) (e : List A) (g : A → A ⊕ B)
    (ok : A → Prop) (index : A → I) {V : Finset (A ⊕ B)} (code : V → Option I)
    (J : List (Job A)) :=
  ∀ x y, (∃ j ∈ J, j.start = x ∧ j.last = y) ↔ Decode cell H e g ok index code x y

theorem Spine.key (k : Spine cell v H p q e J) {i : Job A}
    (a : j ∈ J) (b : i ∈ J) (t : cell j.start = cell i.start) : j = i := by
  induction k with
  | nil => contradiction
  | skip _ _ _ ih => exact ih a b
  | safe _ _ _ _ _ ih => exact ih a b
  | mark _ l h ih =>
    rcases List.mem_cons.mp a with rfl|u <;> rcases List.mem_cons.mp b with rfl|w
    · rfl
    · exact (l (List.mem_map.mpr ⟨_,(h.jobs w).2.2 _ (start_mem _),t.symm⟩)).elim
    · exact (l (List.mem_map.mpr ⟨_,(h.jobs u).2.2 _ (start_mem _),t⟩)).elim
    exact ih u w

theorem Spine.encode (k : Spine cell v H p q e J)
    (a : ∀ j ∈ J, ok j.last) (b : Positions cell ok index)
    (u : ∀ j ∈ J, ∃ t : V, Find cell H e g t j.start) :
    ∃ code : V → Option I, Docket cell H e g ok index code J := by
  let L (t : V) (j : Job A) := j ∈ J ∧ Find cell H e g t j.start
  let code (t : V) := if h : ∃ j, L t j then some (index h.choose.last) else none
  refine ⟨code,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨j,w,rfl,rfl⟩
    obtain ⟨t,h⟩ := u j w
    refine ⟨a j w,(k.jobs w).1.2.1,t,?_,h⟩
    have z : ∃ j, L t j := ⟨j,w,h⟩
    have d := z.choose_spec
    have r := k.key d.1 w (congrArg cell (d.2.unique h))
    simp [code,z,r]
  rintro ⟨a',eq,t,c,f⟩
  unfold code at c
  split at c
  · rename_i z
    obtain ⟨m,r⟩ := z.choose_spec
    have d := r.unique f
    exact ⟨_,m,d,b _ _ (a _ m) a' ((k.jobs m).1.2.1.symm.trans
      ((congrArg cell d).trans eq)) (Option.some.inj c)⟩
  contradiction

theorem Spine.touch (k : Spine cell v H p q e J) (h : Invisible cell v H)
    (m : SiteOf J x) : ¬ H x := by
  obtain ⟨j,b,i⟩ := m
  obtain ⟨l,r,_⟩ := (k.jobs b).1
  rcases i with rfl|rfl
  · exact fun t => Bool.false_ne_true ((h _ t).symm.trans l)
  exact fun t => Bool.false_ne_true ((h _ t).symm.trans (r ▸ l))

def Out (H : A → Prop) (u : A ⊕ B) := ∃ y, u = .inl y ∧ ¬ H y

theorem Earliest.ne (k : Earliest cell w e x) : w ≠ [] := by
  induction k with
  | head t => rintro rfl; simp at t
  | tail _ _ ih => exact ih

theorem Find.out (k : Find cell H e g t x) : Out H t := by
  obtain ⟨w,⟨a,y,_,rfl,_⟩,u⟩ := k
  cases w with
  | nil => exact (u.ne rfl).elim
  | cons z w => exact ⟨_,rfl,a _ (.head _)⟩

theorem Spine.record (k : Spine cell v H p q e J) (h : Invisible cell v H)
    (a : ∀ x ∈ p, v (cell x) = true → ok x) (b : Positions cell ok index)
    (c : ∀ x ∈ p, H x → Out H (f x) → f x ∈ V)
    (r : Roll J f g) (l : ∀ j ∈ J, Loop j g)
    {g' : A → A ⊕ B} (o : ∀ x, ¬H x → g' x = g x) :
    ∃ code : V → Option I, Docket cell H e g' ok index code J := by
  refine k.encode (fun _ w => a _ ((k.jobs w).2.2 _ (last_mem _))
    ((k.jobs w).1.2.1 ▸ (k.jobs w).1.1)) b ?_
  intro j w
  obtain ⟨x,d,t,z⟩ := k.found w h (l _ w) o
  have off := r.2 x (fun y => k.touch h y t)
  have u := c x ((k.jobs w).2.2 _ (.tail _ (List.mem_append_left _ d))) t
  rw [← off] at u
  exact ⟨⟨_,u z.out⟩,z⟩

def Undo (cell : A → U) (H : A → Prop) (e : List A) (g : A → A ⊕ B)
    (ok : A → Prop) (index : A → I) {V : Finset (A ⊕ B)} (code : V → Option I)
    (f : A → A ⊕ B) :=
  let R := Decode cell H e g ok index code
  (∀ x y, R x y → f x = g y ∧ f y = g x) ∧
    ∀ x, ¬H x → (∀ y, ¬R x y ∧ ¬R y x) → f x = g x

theorem Undo.unique {code : V → Option I} {f' : A → A ⊕ B}
    (l : Undo cell H e g ok index code f) (r : Undo cell H e g ok index code f')
    (x : A) (h : ¬H x) : f x = f' x := by
  by_cases t : ∀ y, ¬Decode cell H e g ok index code x y ∧ ¬Decode cell H e g ok index code y x
  · exact (l.2 x h t).trans (r.2 x h t).symm
  obtain ⟨y,n⟩ := not_forall.mp t
  by_cases q : Decode cell H e g ok index code x y
  · exact (l.1 _ _ q).1.trans (r.1 _ _ q).1.symm
  have d := not_not.mp (fun w => n ⟨q,w⟩)
  exact (l.1 _ _ d).2.trans (r.1 _ _ d).2.symm

theorem Spine.undo (k : Spine cell v H p q e J) (h : Invisible cell v H)
    (r : Roll J f g) {g' : A → A ⊕ B} (o : ∀ x, ¬H x → g' x = g x)
    {code : V → Option I} (d : Docket cell H e g' ok index code J) :
    Undo cell H e g' ok index code f := by
  constructor
  · intro x y m
    obtain ⟨j,w,rfl,rfl⟩ := (d _ _).mpr m
    rw [o _ (k.touch h ⟨_,w,.inl rfl⟩),o _ (k.touch h ⟨_,w,.inr rfl⟩)]
    exact ⟨(r.1 _ w).2.symm,(r.1 _ w).1.symm⟩
  intro x a u
  rw [o x a,r.2]
  rintro ⟨j,w,rfl|rfl⟩
  · exact (u _).1 ((d _ _).mp ⟨_,w,rfl,rfl⟩)
  exact (u _).2 ((d _ _).mp ⟨_,w,rfl,rfl⟩)

theorem codes [Fintype I] (V : Finset (A ⊕ B)) :
    Fintype.card (V → Option I) = (Fintype.card I + 1)^V.card := by
  simp


theorem Spine.once (k : Spine cell v H p q e J) : J.Nodup := by
  induction k with
  | nil => exact .nil
  | skip _ _ _ ih => exact ih
  | safe _ _ _ _ _ ih => exact ih
  | mark _ a k ih =>
    exact List.nodup_cons.mpr ⟨fun m =>
      a (List.mem_map.mpr ⟨_,(k.jobs m).2.2 _ (start_mem _),rfl⟩),ih⟩

theorem Spine.count (k : Spine cell v H p q e J)
    {code : V → Option I} (d : Docket cell H e g ok index code J) :
    J.length ≤ V.card := by
  have t (j : ↥J.toFinset) : ∃ u : V, Find cell H e g u j.val.start := by
    obtain ⟨u,_,r⟩ := ((d _ _).mp ⟨j.val,List.mem_toFinset.mp j.property,rfl,rfl⟩).2.2
    exact ⟨_,r⟩
  let F (j : ↥J.toFinset) := (t j).choose
  have u : Injective F := by
    intro x y eq
    have a : Find cell H e g (F x) x.val.start := (t x).choose_spec
    rw [eq] at a
    exact Subtype.ext (k.key (List.mem_toFinset.mp x.property) (List.mem_toFinset.mp y.property)
      (congrArg cell (a.unique (t y).choose_spec)))
  simpa only [Fintype.card_coe,List.toFinset_card_of_nodup k.once] using Fintype.card_le_of_injective F u


end Ear
end Wiring
end Toth
