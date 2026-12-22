module

public import Toth.Thin

/-! Identify a target in the surviving exceptional visits. Excise exactly the earlier loops that would touch its interior. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Wiring

namespace Ear

variable {A U B : Type*} {cell : A → U} {v : U → Bool} {x y z : A}
  {p q r s l m e w u a d : List A} {H : A → Prop} {f g : A → A ⊕ B} {t : A ⊕ B}

structure Job (A : Type*) where
  start : A
  mid : List A
  last : A

def Job.loop (j : Job A) := j.mid ++ [j.last]
def Job.block (j : Job A) := j.start :: j.loop

def Free (H : A → Prop) (l : List A) := ∀ x ∈ l, ¬ H x

def Invisible (cell : A → U) (v : U → Bool) (H : A → Prop) :=
  ∀ x, H x → v (cell x) = false

def Used (cell : A → U) (v : U → Bool) (H : A → Prop) (j : Job A) :=
  v (cell j.start) = true ∧ cell j.start = cell j.last ∧ ∃ z ∈ j.mid, H z

/-- The columns are the raw prefix, the output prefix, the list of surviving
visible arrivals and the excised loops in that order. -/
inductive Spine (cell : A → U) (v : U → Bool) (H : A → Prop) :
    List A → List A → List A → List (Job A) → Prop
  | nil : Spine cell v H [] [] [] []
  | skip {x p q e J} : v (cell x) = false → ¬H x → Spine cell v H p q e J →
      Spine cell v H (x::p) (x::q) e J
  | safe {x w p q e J} : v (cell x) = true → Block cell (cell x) (x::w) →
      Free H (x::w) → Avoid cell (cell x) p → Spine cell v H p q e J →
      Spine cell v H ((x::w)++p) ((x::w)++q) (x::e) J
  | mark {j p q e J} : Used cell v H j → Avoid cell (cell j.start) p →
      Spine cell v H p q e J →
      Spine cell v H (j.block++p) (j.start::q) (j.start::e) (j::J)

variable {J : List (Job A)} {j : Job A}

theorem categorize (h : Invisible cell v H) (k : v (cell x) = true)
    (b : Block cell (cell x) (x::w)) :
    Free H (x::w) ∨ ∃ j, j.start = x ∧ j.block = x::w ∧ Used cell v H j := by
  have u : ¬ H x := fun t => Bool.false_ne_true ((h _ t).symm.trans k)
  by_cases g : Free H (x::w)
  · exact .inl g
  right
  obtain ⟨y,t,m,yx⟩ := b
  have l := List.reverse_eq_iff.mp m
  rw [List.reverse_cons] at l
  cases a : t.reverse with
  | nil =>
    rw [a,List.nil_append] at l
    exact (g (by rw [l];simp [Free,← (List.cons.inj l).1,u])).elim
  | cons z r =>
    rw [a,List.cons_append] at l
    obtain ⟨rfl,rfl⟩ := List.cons.inj l
    refine ⟨⟨x,r,y⟩,rfl,rfl,k,yx.symm,?_⟩
    have w : ¬ H y := fun t => Bool.false_ne_true ((h _ t).symm.trans (yx ▸ k))
    by_contra z
    exact g fun i e t => by
      rcases List.mem_cons.mp e with rfl|e
      · exact u t
      rcases List.mem_append.mp e with e|e
      · exact z ⟨_,e,t⟩
      exact w ((List.mem_singleton.mp e) ▸ t)

theorem Thin.first (k : Thin cell v p e) (h : Invisible cell v H)
    (t : ¬Free H e) :
    ∃ l x r q m J, p = l ++ x::r ∧ H x ∧ Spine cell v H l q m J ∧
      Planar.Clear cell m (x::r) ∧ m.Sublist e := by
  induction k with
  | nil => exact (t (by simp [Free])).elim
  | @pass x p e o _ ih =>
    by_cases b : H x
    · exact ⟨[],x,p,[],[],[],rfl,b,.nil,by simp [Planar.Clear],List.nil_sublist _⟩
    obtain ⟨l,y,r,q,m,J,rfl,g,a,c,s⟩ := ih fun z =>
      t (by simp [Free,b];exact z)
    exact ⟨_,y,_,_,_,_,rfl,g,.skip o b a,c,.cons _ s⟩
  | @cut x w p e b k z _ ih =>
    have u : ¬H x := fun l => Bool.false_ne_true ((h _ l).symm.trans b)
    obtain ⟨l,y,r,q,m,J,rfl,g,a,c,s⟩ := ih fun t' =>
      t (by simp [Free,u];exact t')
    have f : Planar.Clear cell (x::m) (y::r) := by
      intro t h
      rcases List.mem_cons.mp h with rfl|e
      · exact (avoid_append.mp z).2
      exact c _ e
    rcases categorize h b k with j|⟨j,e,u,g'⟩
    · exact ⟨(x::w)++l,y,r,_,x::m,_,(List.append_assoc ..).symm,g,
        .safe b k j (avoid_append.mp z).1 a,f,.cons_cons _ s⟩
    have g₁ := Spine.mark g' (show Avoid cell (cell j.start) l by rw [e];exact (avoid_append.mp z).1) a
    rw [u,e] at g₁
    exact ⟨(x::w)++l,y,r,_,x::m,_,(List.append_assoc ..).symm,g,g₁,f,.cons_cons _ s⟩

theorem Spine.sub (k : Spine cell v H p q e J) : q.Sublist p := by
  induction k with
  | nil => exact .slnil
  | skip _ _ _ ih => exact .cons_cons _ ih
  | safe _ _ _ _ _ ih => exact ih.append_left _
  | mark _ _ _ ih => exact .cons_cons _ (ih.trans (List.sublist_append_right ..))

theorem Spine.free (k : Spine cell v H p q e J) (h : Invisible cell v H) : Free H q := by
  induction k with
  | nil => simp [Free]
  | skip _ a _ ih => simp [Free] at *;exact ⟨a,ih⟩
  | safe _ _ a _ _ ih =>
    intro x m
    exact (List.mem_append.mp m).elim (a x) (ih x)
  | mark j _ _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact fun l => Bool.false_ne_true ((h _ l).symm.trans j.1)
    exact ih _ m

theorem Spine.light (k : Spine cell v H p q e J) : ∀ z ∈ e, v (cell z) = true := by
  induction k with
  | nil => simp
  | skip _ _ _ ih => exact ih
  | safe a _ _ _ _ ih => simpa [a] using ih
  | mark j _ _ ih => simpa [j.1] using ih

theorem Spine.jobs (k : Spine cell v H p q e J) (a : j ∈ J) :
    Used cell v H j ∧ j.start ∈ e ∧ ∀ x ∈ j.block, x ∈ p := by
  induction k with
  | nil => simp at a
  | skip _ _ _ ih =>
    have u := ih a
    exact ⟨u.1,u.2.1,fun x m => .tail _ (u.2.2 x m)⟩
  | safe _ _ _ _ _ ih =>
    have u := ih a
    exact ⟨u.1,.tail _ u.2.1,fun x m => List.mem_append_right _ (u.2.2 x m)⟩
  | mark b _ _ ih =>
    rcases List.mem_cons.mp a with rfl|h
    · exact ⟨b,.head _,fun x m => List.mem_append_left _ m⟩
    have u := ih h
    exact ⟨u.1,.tail _ u.2.1,fun x m => List.mem_append_right _ (u.2.2 x m)⟩

theorem Spine.cost (k : Spine cell v H p q e J) :
    J.length ≤ (p.filter (fun x => decide (H x))).length := by
  induction k with
  | nil => simp
  | skip _ a _ ih => simpa [a] using ih
  | safe _ _ _ _ _ ih =>
    rw [List.filter_append,List.length_append]
    exact ih.trans (Nat.le_add_left ..)
  | @mark j p q e J u _ _ ih =>
    obtain ⟨z,h,l⟩ := u.2.2
    have g : z ∈ j.block := .tail _ (List.mem_append_left _ h)
    have o := List.length_pos_of_mem (l := j.block.filter fun x => decide (H x)) (List.mem_filter.mpr (And.intro g
      (show decide (H z) = true from decide_eq_true l)))
    rw [List.filter_append,List.length_append,List.length_cons]
    omega

end Ear
end Wiring
end Toth
