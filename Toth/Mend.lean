module

public import Toth.Trim

/-! Assemble the retained exterior pieces, with or without exchanging the ends. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Wiring

namespace Ear

variable {A U B : Type*} {cell : A → U} {v : U → Bool} {x y z : A}
  {p q r s l m e w u a d : List A} {H : A → Prop} {f g : A → A ⊕ B} {t : A ⊕ B}
variable {J : List (Job A)} {j : Job A}

variable {P Q R S : Path A B} {t₁ t₂ : B} {h : A → A ⊕ B}
  {keep : A → Bool} {i i' : A ⊕ B}

def Passage (H : A → Prop) (f : A → A ⊕ B) (x : A) (t : A ⊕ B)
    (l : List A) : Prop :=
  Links f (x::l) t ∧ ∀ z ∈ x::l, H z

def Detour (cell : A → U) (H : A → Prop) (f : A → A ⊕ B) (x : A) (t : A ⊕ B)
    (i : U) :=
  ∃ l, Passage H f x t l ∧ i ∈ (x::l).map cell

def Permit (H : A → Prop) (f : A → A ⊕ B) (x : A) (t : A ⊕ B) :=
  ∃ l, Passage H f x t l

def Returns (f : A → A ⊕ B) (i : A ⊕ B) (t : B) :=
  ∃ P : Path A B, Follows f P ∧ inlet P = i ∧ P.terminal = t

def Ends (f : A → A ⊕ B) (P Q : Path A B) (swap : Bool) :=
  Returns f (inlet P) (if swap then Q.terminal else P.terminal) ∧
    Returns f (inlet Q) (if swap then P.terminal else Q.terminal)

def pair (cell : A → U) (H : A → Prop) (g : A → A ⊕ B)
    (x y : A) (a b : A ⊕ B) (swap : Bool) :=
  Permit H g x (if swap then b else a) ∧
    Detour cell H g y (if swap then a else b) (cell x)

theorem Passage.glue (a : Passage H h x (tip P r) l)
    (b : Links h r (.inr P.terminal)) (c : Links h p (.inl x)) :
    Follows h ⟨p ++ ((x::l) ++ r),P.terminal⟩ := by
  exact links_append.mpr ⟨c,links_append.mpr ⟨a.1,b⟩⟩

theorem Passage.touch (_a : Passage H h y t l)
    (m : cell x ∈ (y::l).map cell) (k : ∀ z, cell z = cell x → keep z = true) :
    cell x ∈ ((p ++ ((y::l) ++ r)).filter keep).map cell := by
  obtain ⟨z,e,g⟩ := List.mem_map.mp m
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨List.mem_append_right _ (List.mem_append_left _ e),k _ g⟩,g⟩

theorem Spine.untouched (m : Spine cell v H p u e J)
    (a : Roll J f g) (z : ∀ x, ¬ H x → h x = g x) (b : p.Disjoint w)
    (c : Free H w) : ∀ x ∈ w, h x = f x := by
  intro x l
  exact (z x (c _ l)).trans (a.2 x (fun t => List.disjoint_right.mp b l (m.loc t)))

theorem Spine.prepare (m : Spine cell v H p u e J)
    (k : Trim H P p x r) (l : Trim H Q q y s)
    (a : Roll J f g) (z : ∀ x, ¬ H x → h x = g x) (b : Free H q)
    (c : Follows f P) (d : Follows f Q) (n : P.terminal ≠ Q.terminal)
    (r₀ : Links g u (.inl x)) (t : Free H u) :
    Links h u (.inl x) ∧ Links h q (.inl y) ∧
    Links h r (.inr P.terminal) ∧ Links h s (.inr Q.terminal) := by
  have dj (w : List A) (a : w.Sublist Q.letters) : p.Disjoint w :=
    List.disjoint_left.mpr fun _ m j =>
      List.disjoint_left.mp (c.disjoint d n) (k.sub.1.subset m) (a.subset j)
  exact ⟨r₀.change (fun _ y => z _ (t _ y)),
    (l.left d).change (m.untouched a z (dj _ l.sub.1) b),
    (k.foot c).change (m.untouched a z (k.disjoint (Links.nodup c)) k.clear),
    (l.foot d).change (m.untouched a z (dj _ l.sub.2) l.clear)⟩

theorem splice (m : Spine cell v H p u e J) (k : Trim H P p x r) (l : Trim H Q q y s)
    (qr : r.Sublist w)
    (a : Links h u (.inl x)) (b : Links h q (.inl y))
    (d : Links h r (.inr P.terminal)) (f : Links h s (.inr Q.terminal))
    (vis : ∀ z, cell z = cell x → keep z = true) (swap : Bool)
    (c : pair cell H h x y (tip P r) (tip Q s) swap) :
    Ends h P Q swap ∧ Rerouted cell keep H (inlet P) (inlet Q) u x w Q.letters h := by
  have ip (t) (l r : List A) : inlet (⟨u ++ ((x::l) ++ r),t⟩ : Path A B) = inlet P := by
    rw [k.inlet,inlet,source_append,m.start]
    rfl
  have iq (t) (l' r : List A) : inlet (⟨q ++ ((y::l') ++ r),t⟩ : Path A B) = inlet Q := by
    rw [l.inlet,inlet,source_append]
    rfl
  have st (v s : List A) (t : B) (y : A) (i : Passage H h y (tip ⟨[],t⟩ s) v)
      (j : s.Sublist w ∨ s.Sublist Q.letters) :
      Stays H w Q.letters ((y::v) ++ s) := by
    intro z m
    exact (List.mem_append.mp m).imp (i.2 z) (fun a => j.imp (fun u => u.subset a) (fun u => u.subset a))
  have left (v r : List A) (t : B) (i : Passage H h x (tip ⟨[],t⟩ r) v)
      (j : r.Sublist w ∨ r.Sublist Q.letters) :
      Stays H w Q.letters (v ++ r) :=
    fun _ t' => st _ _ _ _ i j _ (.tail _ t')
  have right (v r : List A) (t : B) (i : Passage H h y (tip ⟨[],t⟩ r) v)
      (j : r.Sublist w ∨ r.Sublist Q.letters) :
      Stays H w Q.letters (q ++ ((y::v) ++ r)) := by
    intro z m
    exact (List.mem_append.mp m).elim (fun m => .inr (.inr (l.sub.1.subset m))) (st _ _ _ _ i j _)
  cases swap with
  | false =>
    obtain ⟨⟨v,g⟩,r',p,o⟩ := (show Permit H h x (tip P r) ∧
      Detour cell H h y (tip Q s) (cell x) from c)
    have t := g.glue d a
    have e := p.glue f b
    exact ⟨⟨⟨_,t,ip ..,rfl⟩,_,e,iq ..,rfl⟩,_,_,t,e,ip ..,iq ..,v++r,rfl,
      left _ r _ g (.inl qr),right _ s _ p (.inr l.sub.2),p.touch o vis⟩
  | true =>
    obtain ⟨⟨v,g⟩,r',p,o⟩ := (show Permit H h x (tip Q s) ∧
      Detour cell H h y (tip P r) (cell x) from c)
    have t := g.glue f a
    have e := p.glue d b
    exact ⟨⟨⟨_,t,ip ..,rfl⟩,_,e,iq ..,rfl⟩,_,_,t,e,ip ..,iq ..,v++s,rfl,
      left _ s _ g (.inr l.sub.2),right _ r _ p (.inl qr),p.touch o vis⟩


variable {I : Type*} {V : Finset (A ⊕ B)} {ok : A → Prop} {index : A → I}

def Replaceable (cell : A → U) (v : U → Bool) (H : A → Prop)
    (P Q : Path A B) (f : A → A ⊕ B) (ok : A → Prop) (index : A → I)
    (V : Finset (A ⊕ B)) :=
  ∃ p q x y r s u m J g, Trim H P p x r ∧ Trim H Q q y s ∧
    Spine cell v H p u m J ∧ J.length ≤ V.card ∧ SeriesOf cell J f g ∧ Roll J f g ∧
    ∀ keep h swap, (∀ z, cell z = cell x → keep z = true) → (∀ x, ¬H x → keep x = lit cell v x) →
      (∀ x, ¬H x → h x = g x) → pair cell H h x y (tip P r) (tip Q s) swap →
      Ends h P Q swap ∧ ∃ code : V → Option I, Coded cell keep H (inlet P) (inlet Q) ok index code f h

theorem replaceable (a : Follows f P) (b : Follows f Q) (n : P.terminal ≠ Q.terminal)
    (z : Preliminary cell v H P.letters Q.letters)
    (h : Invisible cell v H) (d : Closed cell H) (meet : ¬Free H Q.letters)
    (k : Positions cell ok index) (f' : ∀ x ∈ P.letters, v (cell x) = true → ok x)
    (u : ∀ x ∈ P.letters, H x → Out H (f x) → f x ∈ V) :
    Replaceable cell v H P Q f ok index V := by
  obtain ⟨p,x,w,t,m,J,g,t₁,c,sp,fee,seq,roll,go,_,quiet,recover⟩ :=
    z.rescue (i := inlet P) (i' := inlet Q) h d (Links.nodup a) a k f' u
  obtain ⟨r,gp,sub⟩ := trim t₁ c (sp.away h)
  obtain ⟨q,y,s,gq,clean⟩ := trim_first meet
  refine ⟨_,_,_,_,_,_,_,_,_,_,gp,gq,sp,fee,seq,roll,?_⟩
  intro keep h' swap see dim fixed ec
  obtain ⟨a₁,a₂,b₁,b₂⟩ := sp.prepare gp gq roll fixed clean a b n go quiet
  obtain ⟨ret,t'⟩ := splice sp gp gq sub a₁ a₂ b₁ b₂ see swap ec
  exact ⟨ret,recover _ _ (see x rfl) (fun _ m => dim _ (quiet _ m)) fixed t'⟩


end Ear
end Wiring
end Toth
