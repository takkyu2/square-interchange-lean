module

public import Toth.Exchange
public import Mathlib.Data.List.Nodup
public import Mathlib.Logic.Equiv.Basic

/-! Realization by switching the two chosen successors. Unused wires stay fixed. -/

@[expose] public section

namespace Toth

namespace Wiring

variable {A U B : Type*} {cell : A → U} {keep : A → Bool}
  {p q r s : List A} {x y : A} {t : A ⊕ B} {f g : A → A ⊕ B}
  {a b c d : Path A B}

def source : List A → A ⊕ B → A ⊕ B
  | [], z => z
  | x :: _, _ => Sum.inl x

def Links (f : A → A ⊕ B) : List A → A ⊕ B → Prop
  | [], _ => True
  | x :: w, z => f x = source w z ∧ Links f w z

def Follows (f : A → A ⊕ B) (a : Path A B) : Prop :=
  Links f a.letters (.inr a.terminal)

theorem source_append (p q : List A) (t : A ⊕ B) :
    source (p ++ q) t = source p (source q t) := by cases p <;> rfl

theorem links_append :
    Links f (p ++ q) t ↔ Links f p (source q t) ∧ Links f q t := by
  induction p with
  | nil => simp [Links]
  | cons x p ih => simp only [List.cons_append, Links, source_append, ih, and_assoc]

theorem links_split :
    Links f (p ++ x :: r) t ↔ Links f p (.inl x) ∧ f x = source r t ∧ Links f r t := by
  rw [links_append]
  rfl

theorem Links.change (h : Links f p t) (e : ∀ z ∈ p, g z = f z) : Links g p t := by
  induction p with
  | nil => trivial
  | cons z p ih =>
    rw [Links] at h ⊢
    exact ⟨(e _ (by simp)).trans h.1,ih h.2 (fun v hv => e v (by simp [hv]))⟩

/-- The two changed sites belong to a single unit. -/
structure Switch (cell : A → U) (x y : A) (f g : A → A ⊕ B) : Prop where
  distinct : x ≠ y
  same : cell x = cell y
  left : g x = f y
  right : g y = f x
  other : ∀ z, z ≠ x → z ≠ y → g z = f z

theorem Switch.symm (h : Switch cell x y f g) : Switch cell y x f g :=
  ⟨h.distinct.symm,h.same.symm,h.right,h.left,fun z hy hx => h.other z hx hy⟩

theorem Switch.undo (h : Switch cell x y f g) : Switch cell x y g f :=
  ⟨h.distinct,h.same,h.right.symm,h.left.symm,fun z hx hy => (h.other z hx hy).symm⟩

theorem Switch.exists_of (f : A → A ⊕ B) (h : x ≠ y) (e : cell x = cell y) :
    ∃ g, Switch cell x y f g := by
  classical
  exact ⟨fun z => f (Equiv.swap x y z), h,e,by simp,by simp,fun z hx hy =>
    congrArg f (Equiv.swap_apply_of_ne_of_ne hx hy)⟩

theorem Switch.preserve (h : Switch cell x y f g) (hf : Links f p t)
    (hx : x ∉ p) (hy : y ∉ p) : Links g p t :=
  hf.change fun z hz => h.other z (by rintro rfl; contradiction) (by rintro rfl; contradiction)

theorem Switch.injective_iff (h : Switch cell x y f g) :
    Function.Injective f ↔ Function.Injective g := by
  classical
  have eq : g = f ∘ (Equiv.swap x y) := by
    funext z
    by_cases hx : z = x
    · simp [hx,h.left]
    by_cases hy : z = y
    · simp [hy,h.right]
    simp [Equiv.swap_apply_of_ne_of_ne hx hy,h.other z hx hy]
  rw [eq]
  exact ⟨fun hf => hf.comp (Equiv.swap x y).injective,fun hg u v huv =>
    (Equiv.swap x y).injective (hg (by simpa using huv))⟩

theorem Switch.route {t' : A ⊕ B} (h : Switch cell x y f g)
    (hl : Links f (p ++ x :: r) t) (hr : Links f (q ++ y :: s) t')
    (hn : ((p ++ x :: r) ++ (q ++ y :: s)).Nodup) :
    Links g (p ++ x :: s) t' := by
  obtain ⟨nl,nr,hd⟩ := List.nodup_append'.mp hn
  have xl := List.disjoint_right.mp (List.nodup_append'.mp nl).2.2 (List.mem_cons_self ..)
  have yr := (List.nodup_cons.mp (List.nodup_append'.mp nr).2.1).1
  have yl := List.disjoint_right.mp hd (List.mem_append_right q (List.mem_cons_self ..))
  have xr := List.disjoint_left.mp hd (List.mem_append_right p (List.mem_cons_self ..))
  simp only [List.mem_append,List.mem_cons,not_or] at yl xr
  obtain ⟨hp,_,_⟩ := links_split.mp hl
  obtain ⟨_,hy,hs⟩ := links_split.mp hr
  exact links_split.mpr ⟨h.preserve hp xl yl.1,h.left.trans hy,h.preserve hs xr.2.2 yr⟩

def inlet (a : Path A B) := source a.letters (.inr a.terminal)

theorem Exchange.inlets (h : Exchange cell keep a b c d) :
    inlet c = inlet a ∧ inlet d = inlet b := by
  obtain ⟨p,x,r,q,y,s,ha,hb,_,rfl,rfl⟩ := h
  simp only [inlet,ha,hb,source_append]
  exact ⟨rfl,rfl⟩

/-- The two sites can be identified without knowledge of the rest of the switch. -/
def Picked (cell : A → U) (keep : A → Bool) (i j : A ⊕ B) (f : A → A ⊕ B) (x y : A) : Prop :=
  ∃ a b : Path A B, Follows f a ∧ Follows f b ∧ inlet a = i ∧ inlet b = j ∧
    ∃ p r q s, a.letters = p ++ x :: r ∧ b.letters = q ++ y :: s ∧ MaskPivot cell keep p x r q y s

def Step (cell : A → U) (keep : A → Bool) (i j : A ⊕ B) (f g : A → A ⊕ B) : Prop :=
  ∃ x y, Picked cell keep i j f x y ∧ Picked cell keep i j g x y ∧ Switch cell x y f g

theorem Exchange.realize (h : Exchange cell keep a b c d)
    (ha : Follows f a) (hb : Follows f b) (hn : (a.letters ++ b.letters).Nodup) :
    ∃ g, Step cell keep (inlet a) (inlet b) f g ∧ Follows g c ∧ Follows g d ∧
      ∀ z : Path A B, (a.letters ++ b.letters).Disjoint z.letters → Follows f z → Follows g z := by
  have hi := h.inlets
  obtain ⟨p,x,r,q,y,s,he,hk,hm,rfl,rfl⟩ := h
  have hx : x ∈ a.letters := by simp [he]
  have hy : y ∈ b.letters := by simp [hk]
  obtain ⟨g,hg⟩ := Switch.exists_of f ((List.nodup_append.mp hn).2.2 x hx y hy) hm.2.2.unit
  have ha' := ha
  have hb' := hb
  unfold Follows at ha' hb'
  rw [he] at ha'
  rw [hk] at hb'
  rw [he,hk] at hn
  have hl := hg.route ha' hb' hn
  have hr := hg.symm.route hb' ha' (List.nodup_append_comm.mp hn)
  exact ⟨g,⟨x,y,⟨a,b,ha,hb,rfl,rfl,p,r,q,s,he,hk,hm⟩,
    ⟨⟨p ++ x :: s,b.terminal⟩,⟨q ++ y :: r,a.terminal⟩,hl,hr,hi.1,hi.2,p,s,q,r,rfl,rfl,hm.swap⟩,hg⟩,hl,hr,fun z hd hz => hg.preserve hz
    (List.disjoint_left.mp hd (List.mem_append_left _ hx))
    (List.disjoint_left.mp hd (List.mem_append_right _ hy))⟩

theorem Follows.unique {a b : Path A B} (ha : Follows f a) (hb : Follows f b)
    (hi : inlet a = inlet b) : a = b := by
  rcases a with ⟨l,v⟩
  rcases b with ⟨r,w⟩
  change Links _ l _ at ha
  change Links _ r _ at hb
  change source l _ = source r _ at hi
  induction l generalizing r with
  | nil => cases r <;> simp_all [source]
  | cons x l ih =>
    cases r with
    | nil => simp [source] at hi
    | cons y r =>
      have xy := Sum.inl.inj hi
      subst y
      rw [Links] at ha hb
      obtain ⟨rfl,rfl⟩ := Path.mk.inj (ih r ha.2 hb.2 (ha.1.symm.trans hb.1))
      rfl

variable {p₀ q₀ ρ₀ p₂ q₂ ρ₂ : Path A B}

variable {i j k : A ⊕ B} {f' g' : A → A ⊕ B}

theorem Picked.unique {x' y' : A} (h : Picked cell keep i j f x y)
    (h' : Picked cell keep i j f x' y') : x = x' ∧ y = y' := by
  obtain ⟨a,b,ha,hb,rfl,rfl,p,r,q,s,hp,hq,hm⟩ := h
  obtain ⟨a',b',ha',hb',ia,ib,p',r',q',s',hp',hq',hm'⟩ := h'
  obtain rfl := ha'.unique ha ia
  obtain rfl := hb'.unique hb ib
  have hr := hm.unique hm' (hp.symm.trans hp') (hq.symm.trans hq')
  exact ⟨hr.2.1,hr.2.2.2.2.1⟩

theorem Step.symm (h : Step cell keep i j f g) : Step cell keep i j g f := by
  obtain ⟨x,y,hx,hy,hs⟩ := h
  exact ⟨x,y,hy,hx,hs.undo⟩

theorem Step.unique (h : Step cell keep i j f g) (h' : Step cell keep i j f g') : g = g' := by
  obtain ⟨x,y,hx,_,hs⟩ := h
  obtain ⟨u,v,hu,_,ht⟩ := h'
  obtain ⟨rfl,rfl⟩ := hx.unique hu
  funext z
  by_cases hz : z = x
  · exact hz.symm ▸ hs.left.trans ht.left.symm
  by_cases he : z = y
  · exact he.symm ▸ hs.right.trans ht.right.symm
  exact (hs.other z hz he).trans (ht.other z hz he).symm

def Three (cell : A → U) (keep : A → Bool) (i j k : A ⊕ B) (f g : A → A ⊕ B) : Prop :=
  ∃ u v, Step cell keep i k f u ∧ Step cell keep j i u v ∧ Step cell keep j k v g

theorem Three.recover (h : Three cell keep i j k f g)
    (h' : Three cell keep i j k f' g) : f = f' := by
  obtain ⟨_,_,h₁,h₂,h₃⟩ := h
  obtain ⟨_,_,k₁,k₂,k₃⟩ := h'
  obtain rfl := h₃.symm.unique k₃.symm
  obtain rfl := h₂.symm.unique k₂.symm
  exact h₁.symm.unique k₁.symm

theorem Relay.inlets (h : Relay cell keep p₀ q₀ ρ₀ p₂ q₂ ρ₂) :
    inlet p₂ = inlet p₀ ∧ inlet q₂ = inlet q₀ ∧ inlet ρ₂ = inlet ρ₀ := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := h
  exact ⟨h₂.inlets.2.trans h₁.inlets.1,h₃.inlets.1.trans h₂.inlets.1,
    h₃.inlets.2.trans h₁.inlets.2⟩

theorem Relay.realize (h : Relay cell keep p₀ q₀ ρ₀ p₂ q₂ ρ₂)
    (hp : Follows f p₀) (hq : Follows f q₀) (hr : Follows f ρ₀)
    (hn : ((p₀.letters ++ ρ₀.letters) ++ q₀.letters).Nodup) :
    ∃ f₃, Three cell keep (inlet p₀) (inlet q₀) (inlet ρ₀) f f₃ ∧
      Follows f₃ p₂ ∧ Follows f₃ q₂ ∧ Follows f₃ ρ₂ ∧
      ((p₂.letters ++ ρ₂.letters) ++ q₂.letters).Nodup := by
  obtain ⟨p₁,ρ₁,q₁,h₁,h₂,h₃⟩ := h
  have s₁ := List.nodup_append'.mp hn
  obtain ⟨f₁,k₁,hp₁,hr₁,o₁⟩ := h₁.realize hp hr s₁.1
  have n₂ := List.nodup_append_comm.mp ((h₁.perm.append_right q₀.letters).nodup hn)
  rw [← List.append_assoc] at n₂
  have s₂ := List.nodup_append'.mp n₂
  obtain ⟨f₂,k₂,hq₁,hp₂,o₂⟩ := h₂.realize (o₁ q₀ s₁.2.2 hq) hp₁ s₂.1
  have n₃ := (h₂.perm.append_right ρ₁.letters).nodup n₂
  rw [List.append_assoc] at n₃
  have n₃' := (List.perm_append_comm.append_left q₁.letters).nodup n₃
  rw [← List.append_assoc] at n₃'
  have s₃ := List.nodup_append'.mp n₃'
  obtain ⟨f₃,k₃,hq₂,hr₂,o₃⟩ := h₃.realize hq₁ (o₂ ρ₁ s₂.2.2 hr₁) s₃.1
  rw [h₁.inlets.1] at k₂
  rw [h₂.inlets.1,h₁.inlets.2] at k₃
  refine ⟨f₃,⟨f₁,f₂,k₁,k₂,k₃⟩,
    o₃ p₂ s₃.2.2 hp₂,hq₂,hr₂,?_⟩
  have n₄ := List.nodup_append_comm.mp ((h₃.perm.append_right p₂.letters).nodup n₃')
  rw [List.append_assoc]
  exact (List.perm_append_comm.append_left p₂.letters).nodup n₄


end Wiring
end Toth
