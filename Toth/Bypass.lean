module

public import Toth.Replay

/-! Each removed loop closes through one transposition. Its surviving arrival is the earliest surviving unit met on the loop. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Wiring

namespace Ear

variable {A U B : Type*} {cell : A → U} {v : U → Bool} {x y z : A}
  {p q r s l m e w u a d : List A} {H : A → Prop} {f g : A → A ⊕ B} {t : A ⊕ B}
variable {J : List (Job A)} {j : Job A}

inductive SeriesOf (cell : A → U) :
    List (Job A) → (A → A ⊕ B) → (A → A ⊕ B) → Prop
  | nil {f : A → A ⊕ B} : SeriesOf cell [] f f
  | next {j : Job A} {J : List (Job A)} {f g h : A → A ⊕ B} : Switch cell j.start j.last f h → SeriesOf cell J h g →
      SeriesOf cell (j::J) f g

def SiteOf (J : List (Job A)) (x : A) :=
  ∃ j ∈ J, x = j.start ∨ x = j.last

def Roll (J : List (Job A)) (f g : A → A ⊕ B) :=
  (∀ j ∈ J, g j.start = f j.last ∧ g j.last = f j.start) ∧
  ∀ x, ¬SiteOf J x → g x = f x

def Loop (j : Job A) (g : A → A ⊕ B) :=
  Links g j.mid (.inl j.last) ∧ g j.last = source j.loop (.inl j.last)

theorem start_mem (j : Job A) : j.start ∈ j.block := List.mem_cons_self

theorem last_mem (j : Job A) : j.last ∈ j.block := by simp [Job.block,Job.loop]

theorem Spine.loc (k : Spine cell v H p q e J) (t : SiteOf J x) : x ∈ p := by
  obtain ⟨j,m,rfl|rfl⟩ := t
  · exact (k.jobs m).2.2 _ (start_mem _)
  exact (k.jobs m).2.2 _ (last_mem _)

theorem Spine.build (k : Spine cell v H p q e J) (n : p.Nodup) :
    ∃ g, SeriesOf cell J f g ∧ Roll J f g := by
  induction k generalizing f with
  | nil => exact ⟨f,.nil,by simp [Roll]⟩
  | skip _ _ _ ih => exact ih (List.nodup_cons.mp n).2
  | safe _ _ _ _ _ ih => exact ih (List.nodup_append.mp n).2.1
  | @mark j p q e J y _ a ih =>
    obtain ⟨b,h,t⟩ := List.nodup_append'.mp n
    have d : j.start ≠ j.last := by
      intro eq
      exact (List.nodup_cons.mp b).1 (by simp [eq,Job.loop])
    obtain ⟨m,u⟩ := Switch.exists_of f d y.2.1
    obtain ⟨g,r,w⟩ := ih (f := m) h
    have stay (x) (l : x ∈ j.block) : g x = m x :=
      w.2 x (fun z => List.disjoint_left.mp t l (a.loc z))
    have back (x) (l : x ∈ p) : m x = f x :=
      u.other x (by rintro rfl;exact List.disjoint_right.mp t l (start_mem _))
        (by rintro rfl;exact List.disjoint_right.mp t l (last_mem _))
    refine ⟨g,.next u r,?_,?_⟩
    · intro i k
      rcases List.mem_cons.mp k with rfl|l
      · rw [stay _ (start_mem _),stay _ (last_mem _)]
        exact ⟨u.left,u.right⟩
      have e := (a.jobs l).2.2
      rw [← back _ (e _ (last_mem _)),← back _ (e _ (start_mem _))]
      exact w.1 _ l
    intro x k
    rw [w.2 _ (by rintro ⟨i,l,a⟩;exact k ⟨_,.tail _ l,a⟩)]
    exact u.other x (fun z => k ⟨j,.head _,.inl z⟩) (fun z => k ⟨j,.head _,.inr z⟩)

theorem Spine.start (k : Spine cell v H p q e J) (t : A ⊕ B) : source q t = source p t := by
  cases k <;> rfl

theorem Spine.result (k : Spine cell v H p q e J) (n : p.Nodup) (a : Links f p t)
    (b : ∀ j ∈ J, g j.start = f j.last ∧ g j.last = f j.start)
    (c : ∀ x ∈ p, ¬SiteOf J x → g x = f x) :
    Links g q t ∧ ∀ j ∈ J, Loop j g := by
  induction k with
  | nil => exact ⟨a,by simp⟩
  | @skip x p q e J _ _ k ih =>
    obtain ⟨u,f⟩ := List.nodup_cons.mp n
    obtain ⟨d,h⟩ := ih f a.2 b (fun x l => c x (.tail _ l))
    exact ⟨⟨(c x (.head _) (fun m => u (k.loc m))).trans (a.1.trans (k.start _).symm),d⟩,h⟩
  | @safe x w p q e J _ _ _ _ k ih =>
    obtain ⟨_,d,l⟩ := List.nodup_append'.mp n
    obtain ⟨t₁,t₂⟩ := links_append.mp a
    obtain ⟨i,h⟩ := ih d t₂ b (fun j m => c j (List.mem_append_right _ m))
    refine ⟨links_append.mpr ⟨?_,i⟩,h⟩
    rw [k.start]
    exact t₁.change fun z m => c z (List.mem_append_left _ m)
      (fun y => List.disjoint_left.mp l m (k.loc y))
  | @mark j p q e J _ _ k ih =>
    obtain ⟨mj,d,l⟩ := List.nodup_append'.mp n
    obtain ⟨t₁,t₂⟩ := links_append.mp a
    have u := b j (.head _)
    have tail (x) (m : x ∈ p) : ¬SiteOf J x → g x = f x := by
      intro y
      refine c x (List.mem_append_right _ m) ?_
      rintro ⟨i,k',e⟩
      rcases List.mem_cons.mp k' with rfl|t
      · rcases e with rfl|rfl
        · exact List.disjoint_right.mp l m (start_mem _)
        exact List.disjoint_right.mp l m (last_mem _)
      exact y ⟨_,t,e⟩
    obtain ⟨i,h⟩ := ih d t₂ (fun _ m => b _ (.tail _ m)) tail
    obtain ⟨v,a⟩ := (show f j.start = source j.loop (source p t) ∧
      Links f (j.mid ++ [j.last]) (source p t) from t₁)
    obtain ⟨r,y⟩ := links_append.mp a
    refine ⟨⟨u.1.trans (y.1.trans (k.start t).symm),i⟩,?_⟩
    intro j' hj
    rcases List.mem_cons.mp hj with rfl|z
    · refine ⟨r.change ?_,u.2.trans (v.trans ?_)⟩
      · intro x m
        have p' : x ∈ j'.block := .tail _ (List.mem_append_left _ m)
        apply c _ (List.mem_append_left _ p')
        rintro ⟨i,b,t⟩
        rcases List.mem_cons.mp b with rfl|b
        · rcases t with rfl|rfl
          · exact (List.nodup_cons.mp mj).1 (List.mem_append_left _ m)
          exact (List.nodup_append.mp (List.nodup_cons.mp mj).2).2.2 _ m _ (List.mem_cons_self ..) rfl
        exact List.disjoint_left.mp l p' (k.loc ⟨_,b,t⟩)
      rw [Job.loop,source_append,source_append]; rfl
    exact h _ z


theorem Spine.run (k : Spine cell v H p q e J) (n : p.Nodup) (a : Links f p t) :
    ∃ g, SeriesOf cell J f g ∧ Roll J f g ∧ Links g q t ∧ ∀ j ∈ J, Loop j g := by
  obtain ⟨g,u,r⟩ := k.build (f := f) n
  exact ⟨g,u,r,k.result n a r.1 (fun x _ => r.2 x)⟩

end Ear
end Wiring
end Toth
