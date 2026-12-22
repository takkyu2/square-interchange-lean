module

public import Toth.Bypass

/-! Read back an ordinary switch from a single marked departure of the changed component, without decoding its interior. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Wiring

namespace Ear

variable {A U B : Type*} {cell : A → U} {v : U → Bool} {x y z : A}
  {p q r s l m e w u a d : List A} {H : A → Prop} {f g : A → A ⊕ B} {t : A ⊕ B}
variable {J : List (Job A)} {j : Job A}

theorem front (h : ∃ y ∈ p, H y) : ∃ q x r, p = q ++ x::r ∧ Free H q ∧ H x := by
  induction p with
  | nil => simp at h
  | cons x p ih =>
    by_cases t : H x
    · exact ⟨[],x,p,rfl,by simp [Free],t⟩
    obtain ⟨y,m,k⟩ := h
    obtain ⟨q,z,r,rfl,u,l⟩ := ih ⟨y,(List.mem_cons.mp m).resolve_left
      (by rintro rfl;exact t k),k⟩
    exact ⟨x::q,z,r,rfl,by simp [Free,t];exact u,l⟩

theorem back (h : ∃ y ∈ p, H y) :
    ∃ q x r, p = q ++ x::r ∧ H x ∧ Free H r := by
  have k : ∃ y ∈ p.reverse, H y := by simpa
  obtain ⟨q,x,r,i,f,a⟩ := front k
  exact ⟨r.reverse,x,q.reverse,by simpa using congrArg List.reverse i,a,
    fun _ t => f _ (List.mem_reverse.mp t)⟩

def Read (H : A → Prop) (g : A → A ⊕ B) (u : A ⊕ B) (p : List A) :=
  Free H p ∧ ∃ x, H x ∧ u = source p (.inl x) ∧ Links g p (.inl x)

theorem Read.unique (h : Read H g t p) (k : Read H g t q) : p = q := by
  induction p generalizing q t with
  | nil =>
    obtain ⟨_,x,v,rfl,_⟩ := h
    cases q with
    | nil => rfl
    | cons y q =>
      obtain ⟨f,_,_,a,_⟩ := k
      obtain rfl := Sum.inl.inj a
      exact (f _ (.head _) v).elim
  | cons x p ih =>
    obtain ⟨f,z,u,rfl,a⟩ := h
    obtain ⟨d,y,b,t,h⟩ := k
    cases q with
    | nil =>
      obtain rfl := Sum.inl.inj t
      exact (f _ (.head _) b).elim
    | cons w q =>
      obtain rfl := Sum.inl.inj t
      exact congrArg (x :: ·) (ih (t := g x)
        ⟨fun _ i => f _ (.tail _ i),z,u,a.1,a.2⟩ ⟨fun _ i => d _ (.tail _ i),y,b,h.1,h.2⟩)

theorem Read.outside (h : Read H f t p) (u : ∀ x, ¬H x → g x = f x) : Read H g t p := by
  obtain ⟨c,x,a,rfl,l⟩ := h
  exact ⟨c,x,a,rfl,l.change fun _ m => u _ (c _ m)⟩

theorem Loop.excursion (k : Loop j g) (t : Used cell v H j) (h : Invisible cell v H) :
    ∃ x ∈ j.mid, H x ∧ ∃ p, Read H g (g x) p ∧ j.last ∈ p ∧ ∀ z ∈ p, z ∈ j.loop := by
  obtain ⟨l,x,r,i,m,d⟩ := back t.2.2
  obtain ⟨u,y,w,z,b,a⟩ := front t.2.2
  have h₁ := k.1
  have h₂ := k.1
  rw [i,links_split] at h₁
  rw [z,links_split] at h₂
  have v : ¬H j.last := fun e =>
    Bool.false_ne_true ((h _ e).symm.trans (t.2.1 ▸ t.1))
  refine ⟨x,by simp [i],m,r ++ j.last :: u,⟨?_,y,a,?_,?_⟩,by simp,?_⟩
  · intro j' m
    rcases List.mem_append.mp m with k|k
    · exact d _ k
    rcases List.mem_cons.mp k with rfl|k
    · exact v
    exact b _ k
  · rw [source_append];exact h₁.2.1
  · rw [links_split]
    refine ⟨h₁.2.2,k.2.trans ?_,h₂.1⟩
    rw [Job.loop,z,List.append_assoc,source_append];rfl
  intro x m
  rcases List.mem_append.mp m with e|e
  · simp [Job.loop,i,e]
  rcases List.mem_cons.mp e with rfl|e
  · simp [Job.loop]
  simp [Job.loop,z,e]

inductive Earliest (cell : A → U) (w : List A) : List A → A → Prop
  | head {x : A} {e : List A} : cell x ∈ w.map cell → Earliest cell w (x::e) x
  | tail {x y : A} {e : List A} : Avoid cell (cell y) w → Earliest cell w e x → Earliest cell w (y::e) x

theorem Earliest.unique (a : Earliest cell w e x) (b : Earliest cell w e y) : x = y := by
  induction a with
  | head m =>
    cases b with
    | head => rfl
    | tail g _ => exact (g m).elim
  | tail g _ ih =>
    cases b with
    | head m => exact (g m).elim
    | tail _ h => exact ih h

theorem Spine.earliest (k : Spine cell v H p q e J)
    (u : j ∈ J) (h : j.last ∈ w) (t : ∀ x ∈ w, x ∈ j.loop) : Earliest cell w e j.start := by
  have a (i : U) (l : List A) (b : ∀ x ∈ j.block, x ∈ l) (m : Avoid cell i l) :
      Avoid cell i w := by
    intro y
    obtain ⟨x,g,rfl⟩ := List.mem_map.mp y
    exact m (List.mem_map.mpr ⟨x,b _ (.tail _ (t _ g)),rfl⟩)
  induction k with
  | nil => contradiction
  | skip _ _ _ ih => exact ih u
  | safe _ _ _ z k ih => exact .tail (a _ _ (k.jobs u).2.2 z) (ih u)
  | mark g z k ih =>
    rcases List.mem_cons.mp u with rfl|r
    · exact .head (List.mem_map.mpr ⟨_,h,g.2.1.symm⟩)
    exact .tail (a _ _ (k.jobs r).2.2 z) (ih r)

def Find (cell : A → U) (H : A → Prop) (e : List A) (g : A → A ⊕ B)
    (u : A ⊕ B) (x : A) := ∃ w, Read H g u w ∧ Earliest cell w e x

theorem Find.unique (h : Find cell H e g t x) (k : Find cell H e g t y) : x = y := by
  obtain ⟨w,m,r⟩ := h
  obtain ⟨l,d,t⟩ := k
  obtain rfl := m.unique d
  exact r.unique t

theorem Spine.found (k : Spine cell v H p q e J) (u : j ∈ J) (h : Invisible cell v H)
    (l : Loop j g) (a : ∀ x, ¬H x → f x = g x) :
    ∃ x ∈ j.mid, H x ∧ Find cell H e f (g x) j.start := by
  obtain ⟨x,i,o,w,t,z,r⟩ := l.excursion (k.jobs u).1 h
  exact ⟨x,i,o,w,t.outside a,k.earliest u z r⟩

end Ear
end Wiring
end Toth
