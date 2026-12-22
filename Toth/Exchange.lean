module

public import Toth.Erasure

/-! Reversible exchange after deleting a fixed set of letters (ordinary C2 and masked AW1). -/

@[expose] public section

namespace Toth

namespace Wiring

variable {A U B : Type*} {cell : A → U} {keep : A → Bool}
  {p q r s p' q' r' s' : List A} {x y x' y' : A}

theorem lift_split (eq : p.filter keep = q ++ x :: r) :
    ∃ a b, p = a ++ x :: b ∧ keep x = true ∧ a.filter keep = q ∧ b.filter keep = r := by
  obtain ⟨l,t,rfl,hl,ht⟩ := List.filter_eq_append_iff.mp eq
  obtain ⟨v,b,rfl,hv,hx,hb⟩ := List.filter_eq_cons_iff.mp ht
  exact ⟨l ++ v,b,(List.append_assoc _ _ _).symm,hx,
    by simp [hl, List.filter_eq_nil_iff.mpr hv],hb⟩

private theorem filter_length (h : x :: r = s ++ y :: r') (hx : keep x = true)
    (hs : s.filter keep = []) : s = [] := by
  cases s with
  | nil => rfl
  | cons z s =>
    obtain ⟨rfl,_⟩ := List.cons.inj h
    simp [hx] at hs

theorem lift_unique (eq : p ++ x :: r = p' ++ x' :: r')
    (hx : keep x = true) (hx' : keep x' = true) (he : p.filter keep = p'.filter keep) :
    p = p' ∧ x = x' ∧ r = r' := by
  rcases List.append_eq_append_iff.mp eq with ⟨w,rfl,hw⟩|⟨w,rfl,hw⟩
  · have := filter_length hw hx (by simpa using he.symm)
    subst w
    exact ⟨by simp,List.cons.inj hw⟩
  · have := filter_length hw hx' (by simpa using he)
    subst w
    exact ⟨by simp,List.cons.inj hw.symm⟩

def MaskPivot (cell : A → U) (keep : A → Bool) (p : List A) (x : A) (r q : List A)
    (y : A) (s : List A) : Prop :=
  keep x = true ∧ keep y = true ∧
    Pivot cell (p.filter keep) x (r.filter keep) (q.filter keep) y (s.filter keep)

theorem MaskPivot.swap (h : MaskPivot cell keep p x r q y s) :
    MaskPivot cell keep p x s q y r := ⟨h.1,h.2.1,h.2.2.swap⟩

theorem MaskPivot.unique (h : MaskPivot cell keep p x r q y s)
    (h' : MaskPivot cell keep p' x' r' q' y' s')
    (left : p ++ x :: r = p' ++ x' :: r') (right : q ++ y :: s = q' ++ y' :: s') :
    p = p' ∧ x = x' ∧ r = r' ∧ q = q' ∧ y = y' ∧ s = s' := by
  have hr := h.2.2.unique h'.2.2
    (by simpa [h.1,h'.1] using congrArg (List.filter keep) left)
    (by simpa [h.2.1,h'.2.1] using congrArg (List.filter keep) right)
  obtain ⟨rfl,rfl,rfl⟩ := lift_unique left h.1 h'.1 hr.1
  exact ⟨rfl,rfl,rfl,lift_unique right h.2.1 h'.2.1 hr.2.2.2.1⟩

structure Path (A B : Type*) where
  letters : List A
  terminal : B

variable {a b c d g k : Path A B}

/-- Both new words still carry all arrivals, including deleted ones.
Only the choice of the two arrivals uses the filtered words. -/
def Exchange (cell : A → U) (keep : A → Bool) (a b c d : Path A B) : Prop :=
  ∃ p x r q y s, a.letters = p ++ x :: r ∧ b.letters = q ++ y :: s ∧
    MaskPivot cell keep p x r q y s ∧
    c = ⟨p ++ x :: s, b.terminal⟩ ∧ d = ⟨q ++ y :: r, a.terminal⟩

theorem exchange_iff :
    (∃ c d, Exchange cell keep a b c d) ↔
    Contact cell (a.letters.filter keep) (b.letters.filter keep) := by
  constructor
  · rintro ⟨c,d,p,x,r,q,y,s,ha,hb,hm,-⟩
    exact ⟨_,x,_,_,y,_,by simp [ha,hm.1],by simp [hb,hm.2.1],hm.2.2⟩
  rintro ⟨p,x,r,q,y,s,ha,hb,hm⟩
  obtain ⟨l,t,hl,hx,rfl,rfl⟩ := lift_split ha
  obtain ⟨v,w,hv,hy,rfl,rfl⟩ := lift_split hb
  exact ⟨_,_,l,x,t,v,y,w,hl,hv,⟨hx,hy,hm⟩,rfl,rfl⟩

theorem Exchange.symm (h : Exchange cell keep a b c d) : Exchange cell keep c d a b := by
  obtain ⟨p,x,r,q,y,s,ha,hb,hm,rfl,rfl⟩ := h
  exact ⟨p,x,s,q,y,r,rfl,rfl,hm.swap,by simp [← ha],by simp [← hb]⟩

theorem Exchange.unique (h : Exchange cell keep a b c d) (h' : Exchange cell keep a b g k) :
    c = g ∧ d = k := by
  obtain ⟨p,x,r,q,y,s,ha,hb,hm,rfl,rfl⟩ := h
  obtain ⟨p',x',r',q',y',s',ha',hb',hm',rfl,rfl⟩ := h'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := hm.unique hm' (ha.symm.trans ha') (hb.symm.trans hb')
  exact ⟨rfl,rfl⟩

theorem Exchange.recover (h : Exchange cell keep a b c d) (h' : Exchange cell keep g k c d) :
    a = g ∧ b = k := h.symm.unique h'.symm

theorem Exchange.exits (h : Exchange cell keep a b c d) :
    c.terminal = b.terminal ∧ d.terminal = a.terminal := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := h
  exact ⟨rfl,rfl⟩

private theorem trade (l r t s : List A) :
    ((l ++ r) ++ (t ++ s)).Perm ((l ++ s) ++ (t ++ r)) := by
  rw [List.append_assoc, List.append_assoc l s]
  apply List.Perm.append_left
  exact List.perm_append_comm.trans (((List.perm_append_comm (l₁ := t) (l₂ := s)).append_right r).trans (by rw [List.append_assoc]))

theorem Exchange.perm (h : Exchange cell keep a b c d) :
    (a.letters ++ b.letters).Perm (c.letters ++ d.letters) := by
  obtain ⟨p,x,r,q,y,s,ha,hb,_,rfl,rfl⟩ := h
  rw [ha,hb]
  simpa only [List.append_assoc,List.singleton_append] using trade (p ++ [x]) r (q ++ [y]) s

/-- The E2 order is on inlet names. The middle operation has the updated
first path as its second argument. The third has the updated second path. -/
def Relay (cell : A → U) (keep : A → Bool) (p q ρ p₂ q₂ ρ₂ : Path A B) : Prop :=
  ∃ p₁ ρ₁ q₁, Exchange cell keep p ρ p₁ ρ₁ ∧ Exchange cell keep q p₁ q₁ p₂ ∧
    Exchange cell keep q₁ ρ₁ q₂ ρ₂

variable {p₀ q₀ ρ₀ p₂ q₂ ρ₂ p₃ q₃ ρ₃ : Path A B}

theorem Relay.exits (h : Relay cell keep p₀ q₀ ρ₀ p₂ q₂ ρ₂) :
    p₂.terminal = q₀.terminal ∧ q₂.terminal = p₀.terminal ∧ ρ₂.terminal = ρ₀.terminal := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := h
  exact ⟨h₂.exits.2,h₃.exits.1.trans h₁.exits.2,
    h₃.exits.2.trans (h₂.exits.1.trans h₁.exits.1)⟩

theorem Relay.unique (h : Relay cell keep p₀ q₀ ρ₀ p₂ q₂ ρ₂)
    (h' : Relay cell keep p₀ q₀ ρ₀ p₃ q₃ ρ₃) : p₂ = p₃ ∧ q₂ = q₃ ∧ ρ₂ = ρ₃ := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := h
  obtain ⟨_,_,_,k₁,k₂,k₃⟩ := h'
  obtain ⟨rfl,rfl⟩ := h₁.unique k₁
  obtain ⟨rfl,rfl⟩ := h₂.unique k₂
  exact ⟨rfl,h₃.unique k₃⟩

theorem Relay.recover (h : Relay cell keep p₀ q₀ ρ₀ p₂ q₂ ρ₂)
    (h' : Relay cell keep p₃ q₃ ρ₃ p₂ q₂ ρ₂) : p₀ = p₃ ∧ q₀ = q₃ ∧ ρ₀ = ρ₃ := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := h
  obtain ⟨_,_,_,k₁,k₂,k₃⟩ := h'
  obtain ⟨rfl,rfl⟩ := h₃.recover k₃
  obtain ⟨rfl,rfl⟩ := h₂.recover k₂
  exact ⟨(h₁.recover k₁).1,rfl,(h₁.recover k₁).2⟩

end Wiring
end Toth
