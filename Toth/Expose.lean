module

public import Toth.Docket

/-! Read the selected entrance and the visible prefix directly on the two output routes. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Wiring

namespace Ear

variable {A U B : Type*} {cell : A → U} {v : U → Bool} {x y z : A}
  {p q r s l m e w u a d : List A} {H : A → Prop} {f g : A → A ⊕ B} {t : A ⊕ B}
variable {J : List (Job A)} {j : Job A}

open Planar

variable {i i' : A ⊕ B} {keep : A → Bool}

def Expose (cell : A → U) (keep : A → Bool) (i i' : A ⊕ B) (g : A → A ⊕ B)
    (x : A) (e : List A) :=
  ∃ a b : Path A B, Follows g a ∧ Follows g b ∧ inlet a = i ∧ inlet b = i' ∧
  ∃ q r l y s, a.letters = q ++ x::r ∧ b.letters = l ++ y::s ∧
    MaskPivot cell keep q x r l y s ∧ Erases cell (q.filter keep) e

theorem Expose.unique (a : Expose cell keep i i' g x e) (b : Expose cell keep i i' g y m) :
    x = y ∧ e = m := by
  obtain ⟨a,b,c,d,rfl,rfl,q,r,l,u,s,h,k,p,z⟩ := a
  obtain ⟨j,t,f,w,o,v,q',r',l',u',s',h',k',p',z'⟩ := b
  obtain rfl := f.unique c o
  obtain rfl := w.unique d v
  obtain ⟨rfl,hx,_⟩ := p.unique p' (h.symm.trans h') (k.symm.trans k')
  exact ⟨hx,erased_unique z z'⟩

theorem Spine.expose (k : Spine cell v H p q e J)
    (f : ∀ z ∈ q, keep z = lit cell v z)
    (c : Clear cell e (x::r)) (d : Clear cell e l)
    (hx : keep x = true) (touch : cell x ∈ (l.filter keep).map cell)
    {a b : Path A B} (fa : Follows g a) (fb : Follows g b)
    (ia : inlet a = i) (ib : inlet b = i') (la : a.letters = q ++ x::r) (lb : b.letters = l) :
    Expose cell keep i i' g x e := by
  obtain ⟨q',y,s,h,t,w⟩ := first_visit (cell := cell) (u := cell x)
    (p := l.filter keep) (not_not.mpr touch)
  obtain ⟨l',s',rfl,hy,rfl,rfl⟩ := lift_split h
  refine ⟨a,b,fa,fb,ia,ib,q,r,l',y,s',la,lb,⟨hx,hy,?_⟩,?_⟩
  · rw [List.filter_congr f]
    exact extend k.heads (Clear.sub c (.cons_cons _ (List.filter_sublist ..)))
      (Clear.sub d ((List.filter_sublist ..).append (.cons_cons _ (List.filter_sublist ..))))
      t.symm w
  rw [List.filter_congr f]
  exact k.heads

variable {I : Type*} {V : Finset (A ⊕ B)} {ok : A → Prop} {index : A → I}

/-- An exterior record can be recovered even when the entire interior of H changes. -/
def Coded (cell : A → U) (keep : A → Bool) (H : A → Prop)
    (i i' : A ⊕ B) (ok : A → Prop) (index : A → I) {V : Finset (A ⊕ B)}
    (code : V → Option I) (f g : A → A ⊕ B) :=
  ∃ x e, Expose cell keep i i' g x e ∧ H x ∧ Undo cell H e g ok index code f

theorem Coded.recovers {code : V → Option I} {f' : A → A ⊕ B}
    (a : Coded cell keep H i i' ok index code f g)
    (b : Coded cell keep H i i' ok index code f' g) :
    ∀ x, ¬H x → f x = f' x := by
  obtain ⟨x,e,u,_,d⟩ := a
  obtain ⟨y,m,w,_,l⟩ := b
  obtain ⟨rfl,rfl⟩ := u.unique w
  exact d.unique l

def Closed (cell : A → U) (H : A → Prop) :=
  ∀ x y, cell x = cell y → H x → H y

def Stays (H : A → Prop) (r l w : List A) :=
  ∀ a ∈ w, H a ∨ a ∈ r ∨ a ∈ l

theorem Spine.clear (k : Spine cell v H p q e J) (c : Closed cell H)
    (h : Invisible cell v H) (u : Clear cell e r) (t : Clear cell e l) (g : Stays H r l w) :
    Clear cell e w := by
  intro a i m
  obtain ⟨x,b,rfl⟩ := List.mem_map.mp m
  rcases g _ b with n|n|n
  · obtain ⟨y,j,d⟩ := List.mem_map.mp i
    exact Bool.false_ne_true ((h _ (c x y d.symm n)).symm.trans (k.light _ j))
  · exact u _ i (List.mem_map.mpr ⟨_,n,rfl⟩)
  exact t _ i (List.mem_map.mpr ⟨_,n,rfl⟩)

def Rerouted (cell : A → U) (keep : A → Bool) (H : A → Prop)
    (i i' : A ⊕ B) (q : List A) (x : A) (r l : List A) (g : A → A ⊕ B) :=
  ∃ a b : Path A B, Follows g a ∧ Follows g b ∧ inlet a = i ∧ inlet b = i' ∧
    ∃ w, a.letters = q ++ x::w ∧ Stays H r l w ∧ Stays H r l b.letters ∧
      cell x ∈ (b.letters.filter keep).map cell


def Preliminary (cell : A → U) (b : U → Bool) (H : A → Prop) (p l : List A) :=
  ∃ j x r q m J, p = j ++ x::r ∧ H x ∧ Spine cell b H j q m J ∧
    Clear cell m (x::r) ∧ Clear cell m l

theorem Thin.select (k : Thin cell v p e) {b : U → Bool} (h : Invisible cell b H)
    (out : ∀ x, ¬H x → b (cell x) = v (cell x))
    (t : ¬Free H e) (away : ¬Share cell v e l) :
    Preliminary cell b H p l := by
  induction k with
  | nil => exact (t (by simp [Free])).elim
  | @pass x p e o _ ih =>
    by_cases z : H x
    · exact ⟨[],x,p,[],[],[],rfl,z,.nil,by simp [Clear],by simp [Clear]⟩
    obtain ⟨j,y,r,q,m,J,rfl,g,a,c,s⟩ := ih
      (fun w => t (by simp [Free,z];exact w))
      (by rintro ⟨i,x,b,d⟩;exact away ⟨i,.tail _ x,b,d⟩)
    exact ⟨_,y,_,_,_,_,rfl,g,.skip ((out _ z).trans o) z a,c,s⟩
  | @cut x w p e a k z _ ih =>
    by_cases u : H x
    · exact ⟨[],x,w++p,[],[],[],rfl,u,.nil,by simp [Clear],by simp [Clear]⟩
    have i := (out _ u).trans a
    obtain ⟨j,y,r,q,m,J,rfl,g,d,c,s⟩ := ih
      (fun z => t (by simp [Free,u];exact z))
      (by rintro ⟨i,x,b,d⟩;exact away ⟨i,.tail _ x,b,d⟩)
    have f : Clear cell (x::m) (y::r) := by
      intro t h
      rcases List.mem_cons.mp h with rfl|e
      · exact (avoid_append.mp z).2
      exact c _ e
    have o : Clear cell (x::m) l := by
      intro t h
      rcases List.mem_cons.mp h with rfl|e
      · exact fun b => away ⟨_,.head _,a,b⟩
      exact s _ e
    rcases categorize h i k with l|⟨l,e,u,g'⟩
    · exact ⟨(x::w)++j,y,r,_,x::m,_,(List.append_assoc ..).symm,g,
        .safe i k l (avoid_append.mp z).1 d,f,o⟩
    have g₁ := Spine.mark g' (show Avoid cell (cell l.start) j by rw [e];exact (avoid_append.mp z).1) d
    rw [u,e] at g₁
    exact ⟨(x::w)++j,y,r,_,x::m,_,(List.append_assoc ..).symm,g,g₁,f,o⟩

theorem Preliminary.rescue (z : Preliminary cell v H p l)
    (h : Invisible cell v H) (d : Closed cell H)
    (n : p.Nodup) (a : Links f p t) (b : Positions cell ok index)
    (c : ∀ x ∈ p, v (cell x) = true → ok x) (u : ∀ x ∈ p, H x → Out H (f x) → f x ∈ V) :
    ∃ j x r q m J g, p = j ++ x::r ∧ H x ∧ Spine cell v H j q m J ∧
      J.length ≤ V.card ∧ SeriesOf cell J f g ∧ Roll J f g ∧ Links g q (.inl x) ∧
      (∀ j ∈ J, Loop j g) ∧ Free H q ∧
      ∀ (keep : A → Bool) (g' : A → A ⊕ B), keep x = true →
        (∀ z ∈ q, keep z = lit cell v z) → (∀ z, ¬H z → g' z = g z) →
        Rerouted cell keep H i i' q x r l g' →
        ∃ code : V → Option I, Coded cell keep H i i' ok index code f g' := by
  obtain ⟨j,x,r,q,m,J,rfl,k,sp,g,clear⟩ := z
  obtain ⟨g',seq,s,follow,y⟩ := sp.run (List.nodup_append.mp n).1 (links_split.mp a).1
  obtain ⟨code₀,tag⟩ := sp.record h (fun _ v => c _ (List.mem_append_left _ v)) b
    (fun _ v => u _ (List.mem_append_left _ v)) s y (g' := g') (fun _ _ => rfl)
  refine ⟨_,_,_,_,_,_,_,rfl,k,sp,sp.count tag,seq,s,follow,y,sp.free h,?_⟩
  intro keep out kx prev change routed
  obtain ⟨code,key⟩ := sp.record h (fun _ v => c _ (List.mem_append_left _ v)) b
    (fun _ v => u _ (List.mem_append_left _ v)) s y change
  have tail := Clear.sub g (show r.Sublist (x::r) from .cons _ (.refl _))
  obtain ⟨P,Q,l₁,l₂,q₁,q₂,v,new,st,stay,meet⟩ := routed
  have e₁ : Stays H r l (x::v) := by
    intro z a
    rcases List.mem_cons.mp a with rfl|m
    · exact .inl k
    exact st _ m
  have ex := sp.expose prev (sp.clear d h tail clear e₁) (sp.clear d h tail clear stay)
    kx meet l₁ l₂ q₁ q₂ new rfl
  exact ⟨_,_,_,ex,k,sp.undo h s change key⟩


end Ear
end Wiring
end Toth
