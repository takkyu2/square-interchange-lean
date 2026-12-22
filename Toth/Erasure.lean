module

public import Mathlib.Data.List.Basic

/-! Ordered contact of two words. Letters name arrivals, and cell assigns their units. -/

@[expose] public section

namespace Toth

namespace Wiring

variable {A U : Type*} {cell : A → U} {u : U}
  {p q r s p' q' r' s' : List A} {x y x' y' : A}

def Avoid (cell : A → U) (u : U) (w : List A) : Prop := u ∉ w.map cell

@[simp] theorem avoid_nil : Avoid cell u [] := by simp [Avoid]

@[simp] theorem avoid_cons : Avoid cell u (x :: p) ↔ u ≠ cell x ∧ Avoid cell u p := by
  simp [Avoid]

@[simp] theorem avoid_append : Avoid cell u (p ++ q) ↔ Avoid cell u p ∧ Avoid cell u q := by
  simp [Avoid]

@[simp] theorem avoid_reverse : Avoid cell u p.reverse ↔ Avoid cell u p := by
  simp [Avoid]

theorem first_visit (h : ¬ Avoid cell u p) :
    ∃ l a t, p = l ++ a :: t ∧ cell a = u ∧ Avoid cell u l := by
  induction p with
  | nil => simp at h
  | cons x p ih =>
    by_cases hx : u = cell x
    · exact ⟨[], x, p, rfl, hx.symm, avoid_nil⟩
    obtain ⟨l, a, t, rfl, e, hv⟩ := ih (by simpa [hx] using h)
    exact ⟨x :: l, a, t, rfl, e, avoid_cons.mpr ⟨hx,hv⟩⟩

private theorem first_left (h : x :: r = q ++ y :: s) (eq : cell x = u) (hq : Avoid cell u q) :
    q = [] := by
  cases q with
  | nil => rfl
  | cons z q =>
    have : x = z := (List.cons.inj h).1
    exact False.elim ((avoid_cons.mp hq).1 (eq.symm.trans (congrArg cell this)))

theorem first_unique (h : p ++ x :: r = q ++ y :: s)
    (hx : cell x = u) (hy : cell y = u) (hp : Avoid cell u p) (hq : Avoid cell u q) :
    p = q ∧ x = y ∧ r = s := by
  rcases List.append_eq_append_iff.mp h with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
  · have := first_left hw hx (avoid_append.mp hq).2
    subst w
    exact ⟨by simp, List.cons.inj hw⟩
  · have := first_left hw hy (avoid_append.mp hp).2
    subst w
    exact ⟨by simp, List.cons.inj hw.symm⟩

/-- A block starts and ends at the same unit. It may consist of one letter. -/
def Block (cell : A → U) (u : U) (w : List A) : Prop :=
  ∃ a t, w.reverse = a :: t ∧ cell a = u

theorem last_visit (h : ¬ Avoid cell u p) :
    ∃ b t, p = b ++ t ∧ Block cell u b ∧ Avoid cell u t := by
  obtain ⟨l,a,t,e,ha,hl⟩ := first_visit (cell := cell) (u := u)
    (p := p.reverse) (by simpa using h)
  refine ⟨(a :: t).reverse, l.reverse, List.reverse_eq_iff.mp e |>.trans ?_,
    ⟨a,t,by simp,ha⟩, by simpa⟩
  rw [List.reverse_append]

theorem last_unique (h : p ++ r = q ++ s)
    (hp : Block cell u p) (hq : Block cell u q) (hr : Avoid cell u r) (hs : Avoid cell u s) :
    p = q ∧ r = s := by
  obtain ⟨x,l,he,hx⟩ := hp
  obtain ⟨y,t,hf,hy⟩ := hq
  have heq := congrArg List.reverse h
  rw [List.reverse_append, List.reverse_append, he, hf] at heq
  obtain ⟨hr',rfl,rfl⟩ := first_unique heq hx hy (by simpa) (by simpa)
  exact ⟨List.reverse_injective (he.trans hf.symm), List.reverse_injective hr'⟩

/-- A certificate of chronological loop erasure, retaining arrival names. -/
inductive Erases (cell : A → U) : List A → List A → Prop
  | nil : Erases cell [] []
  | step {z : A} {w tail e : List A} :
      Block cell (cell z) (z :: w) → Avoid cell (cell z) tail → Erases cell tail e →
      Erases cell ((z :: w) ++ tail) (z :: e)

theorem erases_exists (cell : A → U) (p : List A) : ∃ e, Erases cell p e := by
  cases p with
  | nil => exact ⟨[], .nil⟩
  | cons z w =>
    obtain ⟨b,t,eq,hb,ht⟩ := last_visit (cell := cell) (u := cell z)
      (p := z :: w) (by simp)
    cases b with
    | nil => simp [Block] at hb
    | cons a b =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨e,he⟩ := erases_exists cell t
      exact ⟨_, .step hb ht he⟩
termination_by p.length
decreasing_by simp_all; omega

/-- A pivot is the first common surviving unit of the first word. The
second word is used in full and its arrival is the first one in that unit. -/
inductive Pivot (cell : A → U) :
    List A → A → List A → List A → A → List A → Prop
  | hit {a b : A} {r q s : List A} :
      cell a = cell b → Avoid cell (cell a) q → Pivot cell [] a r q b s
  | skip {z a b : A} {w p r q s : List A} :
      Block cell (cell z) (z :: w) →
      Avoid cell (cell z) (p ++ a :: r) → Avoid cell (cell z) (q ++ b :: s) →
      Pivot cell p a r q b s → Pivot cell ((z :: w) ++ p) a r q b s

theorem Pivot.swap (h : Pivot cell p x r q y s) : Pivot cell p x s q y r := by
  induction h with
  | hit h hq => exact .hit h hq
  | skip hb hl hr _ ih =>
    simp only [avoid_append, avoid_cons] at hl hr ⊢
    exact .skip hb (by simp [hl,hr]) (by simp [hl,hr]) ih

theorem Pivot.unit (h : Pivot cell p x r q y s) : cell x = cell y := by
  induction h with
  | hit h _ => exact h
  | skip _ _ _ _ ih => exact ih

theorem Pivot.first (h : Pivot cell p x r q y s) : Avoid cell (cell x) q := by
  induction h with
  | hit _ h => exact h
  | skip _ _ _ _ ih => exact ih

theorem Pivot.unique (h : Pivot cell p x r q y s) (h' : Pivot cell p' x' r' q' y' s')
    (left : p ++ x :: r = p' ++ x' :: r') (right : q ++ y :: s = q' ++ y' :: s') :
    p = p' ∧ x = x' ∧ r = r' ∧ q = q' ∧ y = y' ∧ s = s' := by
  induction h generalizing p' x' r' q' y' s' with
  | @hit a b r q s ha hq =>
    cases h' with
    | hit ha' hq' =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj left
      exact ⟨rfl,rfl,rfl,first_unique right ha.symm ha'.symm hq hq'⟩
    | skip _ _ hR _ =>
      have hl := (List.cons.inj left).1
      rw [← right, ← hl] at hR
      simp [ha] at hR
  | @skip z a b w p r q s hb hl hr _ ih =>
    cases h' with
    | hit ha' _ =>
      have he := (List.cons.inj left).1
      rw [right, he] at hr
      simp [ha'] at hr
    | @skip z' a' b' w' p' r' q' s' hb' hl' hr' hp' =>
      have he := (List.cons.inj left).1
      subst z'
      rw [List.append_assoc, List.append_assoc] at left
      obtain ⟨hc,ht⟩ := last_unique left hb hb' hl hl'
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ih hp' ht right
      exact ⟨congrArg (· ++ p) hc,rfl,rfl,rfl,rfl,rfl⟩

def Contact (cell : A → U) (l m : List A) : Prop :=
  ∃ p x r q y s, l = p ++ x :: r ∧ m = q ++ y :: s ∧ Pivot cell p x r q y s

theorem Erases.contact {l e m : List A} (he : Erases cell l e) (u : U)
    (hu : u ∈ e.map cell) (hv : u ∈ m.map cell) : Contact cell l m := by
  induction he with
  | nil => simp at hu
  | @step z w t e hb ht _ ih =>
    by_cases h : Avoid cell (cell z) m
    · rcases List.mem_cons.mp hu with hz|he
      · exact (h (hz ▸ hv)).elim
      obtain ⟨p,x,r,q,y,s,rfl,rfl,hp⟩ := ih he
      exact ⟨_,x,r,q,y,s,(List.append_assoc _ _ _).symm,rfl,.skip hb ht h hp⟩
    obtain ⟨q,y,s,hm,hy,hq⟩ := first_visit h
    exact ⟨[],z,_,q,y,s,rfl,hm,.hit hy.symm hq⟩

theorem Pivot.erased {e : List A} (h : Pivot cell p x r q y s)
    (he : Erases cell (p ++ x :: r) e) : x ∈ e := by
  generalize h₀ : p ++ x :: r = w at he
  induction he generalizing p x r with
  | nil => simp at h₀
  | @step z t v e hb ht _ ih =>
    cases h with
    | hit _ _ => exact List.mem_cons.mpr (.inl (List.cons.inj h₀).1)
    | @skip z' a b w' p' r' q' s' hb' hl hr hp =>
      have heq := (List.cons.inj h₀).1
      subst z'
      rw [List.append_assoc] at h₀
      exact List.mem_cons.mpr (.inr (ih hp (last_unique h₀ hb' hb hl ht).2))

theorem Erases.contact_iff {l e m : List A} (he : Erases cell l e) :
    Contact cell l m ↔ ∃ u, u ∈ e.map cell ∧ u ∈ m.map cell := by
  refine ⟨?_, fun ⟨u,h,k⟩ => he.contact u h k⟩
  rintro ⟨p,x,r,q,y,s,rfl,rfl,h⟩
  exact ⟨cell x,List.mem_map.mpr ⟨x,h.erased he,rfl⟩,by simp [h.unit]⟩

end Wiring
end Toth
