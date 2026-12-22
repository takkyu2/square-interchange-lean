module

public import Toth.Locality

/-! Intersection of arbitrary square lattice walks, with repetitions, by a discrete line integral. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Planar

variable {U V : Set Site} {a b c x y : Site}

inductive Walk (U : Set Site) (a : Site) : Site → Prop
  | stay : a ∈ U → Walk U a a
  | more {b c : Site} : Walk U a b → span b c ≤ 1 → c ∈ U → Walk U a c

theorem Walk.left (h : Walk U a b) : a ∈ U := by
  induction h with
  | stay h => exact h
  | more _ _ _ ih => exact ih

theorem Walk.right (h : Walk U a b) : b ∈ U := by
  cases h with
  | stay h => exact h
  | more _ _ h => exact h

theorem Walk.mono (h : Walk U a b) (e : U ⊆ V) : Walk V a b := by
  induction h with
  | stay h => exact .stay (e h)
  | more _ s h ih => exact .more ih s (e h)

theorem Walk.join (h : Walk U a b) (k : Walk U b c) : Walk U a c := by
  induction k with
  | stay => exact h
  | more _ s t ih => exact .more ih s t

theorem Walk.flip (h : Walk U a b) : Walk U b a := by
  induction h with
  | stay h => exact .stay h
  | more h s t ih => exact (Walk.more (.stay t) (by unfold span at *; omega) h.right).join ih

theorem Walk.map (h : Walk U a b) (f : Site → Site)
    (hf : ∀ x y, span x y ≤ 1 → span (f x) (f y) ≤ 1) (e : ∀ x ∈ U, f x ∈ V) :
    Walk V (f a) (f b) := by
  induction h with
  | stay h => exact .stay (e _ h)
  | more _ s h ih => exact .more ih (hf _ _ s) (e _ h)

def gt (x y : ℤ) : ℤ := if x < y then 1 else 0

def up (a b q : Site) : ℤ :=
  gt q.1 a.1 * (gt q.2 b.2 - gt q.2 a.2)

def side (x y p : Site) : ℤ :=
  gt x.1 p.1 * (gt y.2 p.2 - gt x.2 p.2)

private theorem cut_eq {u v s : ℤ} (h : (u-v).natAbs ≤ 1) (e : gt s u ≠ gt s v) :
    s = u ∨ s = v := by
  unfold gt at e
  split_ifs at e <;> omega

private theorem cut_eq' {u v s : ℤ} (h : (u-v).natAbs ≤ 1) (e : gt u s ≠ gt v s) :
    s = u ∨ s = v := by
  unfold gt at e
  split_ifs at e <;> omega

private theorem fst_eq (h : span a b ≤ 1) (e : a.2 ≠ b.2) : a.1 = b.1 := by
  unfold span at h
  omega

private theorem apart (p : a ≠ x) (q : a ≠ y) (r : b ≠ x) (t : b ≠ y)
    (e : a.2 = b.2) (f : x.1 = y.1) (w : x.1 = b.1 ∨ x.1 = a.1)
    (z : b.2 = y.2 ∨ b.2 = x.2) : False := by
  rcases w with w | w <;> rcases z with z | z
  · exact t (Prod.ext (w.symm.trans f) z)
  · exact r (Prod.ext w.symm z)
  · exact q (Prod.ext (w.symm.trans f) (e.trans z))
  · exact p (Prod.ext w.symm (e.trans z))

theorem reciprocity (h : span a b ≤ 1) (k : span x y ≤ 1)
    (p : a ≠ x) (q : a ≠ y) (r : b ≠ x) (t : b ≠ y) :
    up a b y - up a b x = side x y b - side x y a := by
  have rev {a b : Site} (h : span a b ≤ 1) :
      (b.1-a.1).natAbs ≤ 1 ∧ (b.2-a.2).natAbs ≤ 1 := by
    unfold span at h
    omega
  by_cases e : a.2 = b.2
  · simp only [up,side,e,sub_self,mul_zero]
    by_cases g : x.2 = y.2
    · simp [g]
    by_cases w : gt x.1 b.1 = gt x.1 a.1
    · simp [w]
    by_cases z : gt y.2 b.2 = gt x.2 b.2
    · simp [z]
    exact (apart p q r t e (fst_eq k g) (cut_eq (rev h).1 w) (cut_eq' (rev k).2 z)).elim
  have e₁ := fst_eq h e
  by_cases g : x.2 = y.2
  · simp only [up,side,g,e₁,sub_self,mul_zero]
    by_cases w : gt y.1 b.1 = gt x.1 b.1
    · simp [w]
    by_cases z : gt y.2 b.2 = gt y.2 a.2
    · simp [z]
    have w' := cut_eq' (rev k).1 w
    have z' := cut_eq (rev h).2 z
    rw [← e₁] at w'
    exact (apart p.symm r.symm q.symm t.symm g e₁ w' z').elim
  have e₂ := fst_eq k g
  simp only [up,side,e₁,e₂]
  ring


/-- An integral of signed upcrossings of a half-line. The first field computes
it whenever the integrand has a known primitive on the permitted region.
The second moves the origin of the half-line along one disjoint lattice edge. -/
structure Ray (U : Set Site) (a b : Site) (I : Site → ℤ) : Prop where
  compute (x : Site) (f : Site → ℤ)
    (hf : ∀ v ∈ U, ∀ w ∈ U, span v w ≤ 1 → up v w x = f w - f v) : I x = f b - f a
  shift (x y : Site) (h : span x y ≤ 1) (hx : x ∉ U) (hy : y ∉ U) :
    I y - I x = side x y b - side x y a

theorem Walk.ray (h : Walk U a b) : ∃ I, Ray U a b I := by
  induction h with
  | stay => exact ⟨fun _ => 0,⟨fun _ _ _ => by simp,fun _ _ _ _ _ => by simp⟩⟩
  | @more b c h s t ih =>
    obtain ⟨I,i⟩ := ih
    refine ⟨fun x => I x + up b c x,⟨?_,?_⟩⟩
    · intro x f hf
      rw [i.compute x f hf,hf b h.right c t s]
      omega
    intro x y k hx hy
    have w := reciprocity s k (ne_of_mem_of_not_mem h.right hx)
      (ne_of_mem_of_not_mem h.right hy) (ne_of_mem_of_not_mem t hx) (ne_of_mem_of_not_mem t hy)
    have := i.shift x y k hx hy
    omega

variable {I : Site → ℤ}

theorem Ray.left (h : Ray U a b I) (e : ∀ p ∈ U, x.1 < p.1) :
    I x = gt x.2 b.2 - gt x.2 a.2 := by
  apply h.compute x (fun p => gt x.2 p.2)
  intro v hv w hw _
  unfold up
  rw [show gt x.1 v.1 = 1 from ite_eq_left (e v hv),one_mul]

theorem Ray.right (h : Ray U a b I) (e : ∀ p ∈ U, p.1 ≤ x.1) : I x = 0 := by
  have he := h.compute x (fun _ => 0) (fun v hv w _ _ => by
    simp [up,gt,not_lt.mpr (e v hv)])
  simpa using he

theorem Ray.level (h : Ray U a b I) (e : ∀ p ∈ U, ∀ q ∈ U, gt x.2 p.2 = gt x.2 q.2) :
    I x = 0 := by
  have he := h.compute x (fun _ => 0) (fun v hv w hw _ => by simp [up,e v hv w hw])
  simpa using he

theorem Ray.const (h : Ray U a b I) (m : Walk V x y) (d : Disjoint U V)
    (e : ∀ p ∈ V, ∀ q ∈ V, span p q ≤ 1 → side p q a = side p q b) : I y = I x := by
  induction m with
  | stay => rfl
  | more hp s t ih =>
    have k := h.shift _ _ s (Set.disjoint_left.mp d.symm hp.right) (Set.disjoint_left.mp d.symm t)
    rw [e _ hp.right _ t s,sub_self] at k
    exact (sub_eq_zero.mp k).trans ih

/-- No simplicity or terminal-order assumption inside the rectangle. -/
theorem cross (h : Walk U a b) (m : Walk V x y)
    (lr : ∀ p ∈ U, x.1 < p.1 ∧ p.1 ≤ y.1)
    (du : ∀ p ∈ V, a.2 ≤ p.2 ∧ p.2 < b.2) : ∃ z ∈ U, z ∈ V := by
  by_contra! d
  obtain ⟨I,i⟩ := h.ray
  have t := i.const m (Set.disjoint_left.mpr d) (fun p hp q hq _ => by
    simp [side,gt,(du p hp).2,(du q hq).2,not_lt.mpr (du p hp).1,not_lt.mpr (du q hq).1])
  rw [i.left (x := x) (fun p hp => (lr p hp).1),
    i.right (x := y) (fun p hp => (lr p hp).2)] at t
  simp [gt,(du x m.left).2,not_lt.mpr (du x m.left).1] at t



theorem Ray.boundary (h : Ray U a b I) (e : ∀ p ∈ U, x.1 ≤ p.1) (hx : x ∉ U) :
    I x = gt x.2 b.2 - gt x.2 a.2 := by
  let y : Site := (x.1 - 1,x.2)
  have l (p : Site) (hp : p ∈ U) : y.1 < p.1 :=
    lt_of_lt_of_le (sub_lt_self _ (by decide)) (e p hp)
  have u := h.shift y x (by simp [span,y]) (fun t => (l _ t).false) hx
  simp only [side,show y.2 = x.2 from rfl,sub_self,mul_zero] at u
  exact (sub_eq_zero.mp u).trans (h.left l)

theorem alternate (h : Walk U a b) (m : Walk V x y)
    (h₁ : ∀ p ∈ U, x.1 ≤ p.1 ∧ y.1 ≤ p.1)
    (h₂ : ∀ p ∈ V, a.1 ≤ p.1 ∧ b.1 ≤ p.1)
    (e : a.2 ≤ x.2) (f : x.2 < b.2) (g : b.2 ≤ y.2) : ∃ z ∈ U, z ∈ V := by
  by_contra! d
  obtain ⟨I,i⟩ := h.ray
  have t := i.const m (Set.disjoint_left.mpr d) (fun p hp q _ _ => by
    simp [side,gt,not_lt.mpr (h₂ p hp).1,not_lt.mpr (h₂ p hp).2])
  rw [i.boundary (x := x) (fun p hp => (h₁ p hp).1) (fun hx => d _ hx m.left),
    i.boundary (x := y) (fun p hp => (h₁ p hp).2) (fun hy => d _ hy m.right)] at t
  simp [gt,f,not_lt.mpr e,not_lt.mpr g,not_lt.mpr (e.trans (f.le.trans g))] at t

theorem Ray.mono (h : Ray U a b I) (e : U ⊆ V) : Ray V a b I := by
  refine ⟨fun x f hf => h.compute x f (fun v hv w hw => hf v (e hv) w (e hw)),?_⟩
  exact fun x y k hx hy => h.shift x y k (fun hx' => hx (e hx')) (fun hy' => hy (e hy'))

theorem Ray.add {J : Site → ℤ} (h : Ray U a b I) (k : Ray U b c J) :
    Ray U a c (fun x => I x + J x) := by
  constructor
  · intro x f hf
    rw [h.compute x f hf,k.compute x f hf]
    omega
  intro x y m hx hy
  have t := h.shift x y m hx hy
  have z := k.shift x y m hx hy
  omega

theorem Ray.encircles (h : Ray U a a I) (m : Walk V x y) (e : I x ≠ I y) :
    ∃ z ∈ U, z ∈ V := by
  by_contra! d
  exact e (h.const m (Set.disjoint_left.mpr d) (fun _ _ _ _ _ => rfl)).symm


end Planar
end Toth
