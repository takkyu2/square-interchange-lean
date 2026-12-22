module

public import Toth.Quick
public import Toth.ReaderLimit

/-! The clock interval inspected on leaving a point, including every empty slot. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter

namespace Toth
namespace Trace

namespace Dial


structure Calendar where
  order : ℕ → LinearOrder Tick
  lit : ℕ → Tick → Prop

def real (ω : Sample) : Calendar := ⟨fun i => tickOrder (ω i),fun i => occurs (ω i)⟩

variable (a : Calendar)

def valid (p : Point) :=
  ∀ t, p.2.2 = some t → adjacent p.1 t.1 ∧ a.lit p.2.1 t

def ahead (p : Point) (t : Tick) := adjacent p.1 t.1 ∧
  ∀ u, p.2.2 = some u → ¬ (a.order p.2.1).le t u

def possible (p : Point) (t : Tick) :=
  adjacent p.1 t.1 ∧ a.lit p.2.1 t ∧ ∀ u, p.2.2 = some u → ¬ (a.order p.2.1).le t u

def checks (p : Point) (t : Tick) :=
  ahead a p t ∧ ∀ u, possible a p u → (a.order p.2.1).le t u

def earliest (p : Point) (t : Tick) :=
  possible a p t ∧ ∀ u, possible a p u → (a.order p.2.1).le t u

def stepAt (s : ℝ) (p q : Point) : Prop :=
  p.2.1 < pieces s ∧
    (((¬ ∃ t, possible a p t) ∧ q = advance s p) ∨ (∃ t, earliest a p t ∧ q = jump p t))

theorem real_step (s : ℝ) (ω : Sample) (p q : Point) :
    stepAt (real ω) s p q ↔ Hop s ω p q := Iff.rfl

variable {a} {p q r : Point} {t u : Tick} {s : ℝ}

theorem possible.ahead (h : possible a p t) : Dial.ahead a p t := ⟨h.1,h.2.2⟩

theorem earliest.checks (h : earliest a p t) : Dial.checks a p t := ⟨h.1.ahead,h.2⟩

theorem checks.precedes (e : checks a p t) (f : checks a r t) (hx : p.1 = r.1)
    (hi : p.2.1 = r.2.1) (hr : valid a r) (hu : r.2.2 = some u) :
    ∃ v, p.2.2 = some v ∧ (a.order p.2.1).le u v := by
  by_contra hn
  obtain ⟨ha,ho⟩ := hr _ hu
  have h : possible a p u :=
    ⟨by rwa [hx],by rwa [hi],fun v hv hle => hn ⟨v,hv,hle⟩⟩
  have ht := e.2 _ h
  rw [hi] at ht
  exact f.1.2 _ hu ht

theorem checks.unique (e : checks a p t) (f : checks a r t) (hx : p.1 = r.1)
    (hi : p.2.1 = r.2.1) (hp : valid a p) (hr : valid a r) : p = r := by
  refine Prod.ext hx (Prod.ext hi ?_)
  cases hu : p.2.2 with
  | none =>
    cases ht : r.2.2 with
    | none => rfl
    | some t =>
      obtain ⟨_,h,_⟩ := e.precedes f hx hi hr ht
      rw [hu] at h
      contradiction
  | some u =>
    obtain ⟨z,hz,hle⟩ := f.precedes e hx.symm hi.symm hp hu
    obtain ⟨v,hv,hge⟩ := e.precedes f hx hi hr hz
    obtain rfl := Option.some.inj (hv.symm.trans hu)
    rw [hi] at hge
    rw [hz,(a.order _).le_antisymm _ _ hle hge]

theorem stepAt.result_valid (h : stepAt a s p q) : Dial.valid a q := by
  rcases h.2 with ⟨_,rfl⟩|⟨t,⟨⟨he,ho,_⟩,_⟩,rfl⟩
  · simp [Dial.valid,advance]
  intro u hu
  obtain rfl : t = u := Option.some.inj hu
  refine ⟨?_,ho⟩
  rcases he with he|he <;> simp [adjacent,jump,he]

theorem stepAt.left_unique (h : stepAt a s p q) (k : stepAt a s r q)
    (hp : valid a p) (hr : valid a r) : p = r := by
  obtain ⟨hi,ha⟩ := h
  obtain ⟨hk,hb⟩ := k
  rcases ha with ⟨hn,rfl⟩|⟨u,hu,rfl⟩ <;> rcases hb with ⟨hm,e⟩|⟨v,hv,e⟩
  · have h := congrArg (fun a : Point => a.2.1) e
    have hs : p.1 = r.1 := (congrArg Prod.fst e : (advance s p).1 = (advance s r).1)
    simp only [advance,next] at h
    have hj : p.2.1 = r.2.1 := by split_ifs at h <;> omega
    refine Prod.ext hs (Prod.ext hj ?_)
    have aux {x y : Point} (hx : valid a x) (hy : ¬ ∃ t, possible a y t)
        (hxy : x.1 = y.1) (hji : x.2.1 = y.2.1) {t} (ht : x.2.2 = some t) :
        ∃ u, y.2.2 = some u ∧ (a.order y.2.1).le t u := by
      by_contra h
      obtain ⟨hz,ho⟩ := hx _ ht
      exact hy ⟨t,by rwa [← hxy],by rwa [← hji],fun u hu hle => h ⟨u,hu,hle⟩⟩
    cases hu : p.2.2 with
    | none =>
      cases ht : r.2.2 with
      | none => rfl
      | some t =>
        obtain ⟨_,hh,_⟩ := aux hr hn hs.symm hj.symm ht
        rw [hu] at hh
        contradiction
    | some u =>
      obtain ⟨t,ht,hl⟩ := aux hp hm hs hj hu
      obtain ⟨v,hv,hg⟩ := aux hr hn hs.symm hj.symm ht
      obtain rfl := Option.some.inj (hv.symm.trans hu)
      rw [hj] at hg
      rw [ht,(a.order _).le_antisymm _ _ hl hg]
  · simp [advance,jump] at e
  · simp [advance,jump] at e
  simp only [jump,Prod.mk.injEq,Option.some.injEq] at e
  obtain ⟨h,h',rfl⟩ := e
  exact hu.checks.unique hv.checks ((Equiv.swap _ _).injective h) h' hp hr

/-- A change outside the inspected interval preserves the whole interval. -/
theorem uninspected {b : Calendar} {i : ℕ} (ord : b.order = a.order)
    (one : ∀ j u, (j,u) ≠ (i,t) → (b.lit j u ↔ a.lit j u))
    (skip : p.2.1 = i → ¬ checks a p t) :
    (∀ v, checks b p v ↔ checks a p v) ∧ (∀ y, stepAt b s p y ↔ stepAt a s p y) := by
  rcases b with ⟨o,f⟩
  change o = a.order at ord
  subst o
  have eq (u) (hne : (p.2.1,u) ≠ (i,t)) : possible ⟨a.order,f⟩ p u ↔ possible a p u := by
    exact and_congr Iff.rfl (and_congr (one _ _ hne) Iff.rfl)
  have bridge : ahead a p t → p.2.1 = i →
      ∃ u, possible a p u ∧ possible ⟨a.order,f⟩ p u ∧ (a.order p.2.1).le u t := by
    intro he hi
    have hf : ¬ ∀ u, possible a p u → (a.order p.2.1).le t u := fun h => skip hi ⟨he,h⟩
    obtain ⟨u,hf⟩ := not_forall.mp hf
    obtain ⟨hu,hn⟩ := not_imp.mp hf
    have hne : (p.2.1,u) ≠ (i,t) := fun e =>
      hn (by rw [(Prod.mk.inj e).2]; exact (a.order _).le_refl _)
    exact ⟨u,hu,(eq u hne).mpr hu,((a.order _).le_total _ _).resolve_left hn⟩
  have ea (v) : ahead ⟨a.order,f⟩ p v ↔ ahead a p v := Iff.rfl
  have liftA (v) (hv : possible a p v) :
      ∃ u, possible ⟨a.order,f⟩ p u ∧ (a.order p.2.1).le u v := by
    by_cases e : (p.2.1,v) = (i,t)
    · obtain ⟨hi,rfl⟩ := Prod.mk.inj e
      obtain ⟨u,_,hu,h⟩ := bridge hv.ahead hi
      exact ⟨u,hu,h⟩
    exact ⟨v,(eq v e).mpr hv,(a.order _).le_refl _⟩
  have liftB (v) (hv : possible ⟨a.order,f⟩ p v) :
      ∃ u, possible a p u ∧ (a.order p.2.1).le u v := by
    by_cases e : (p.2.1,v) = (i,t)
    · obtain ⟨hi,rfl⟩ := Prod.mk.inj e
      obtain ⟨u,hu,_,h⟩ := bridge ((ea _).mp hv.ahead) hi
      exact ⟨u,hu,h⟩
    exact ⟨v,(eq v e).mp hv,(a.order _).le_refl _⟩
  have hc (v) : checks ⟨a.order,f⟩ p v ↔ checks a p v := by
    simp only [checks,ea]
    refine and_congr Iff.rfl ⟨fun h u hu => ?_,fun h u hu => ?_⟩
    · obtain ⟨w,hw,hle⟩ := liftA _ hu
      exact (a.order _).le_trans _ _ _ (h _ hw) hle
    obtain ⟨w,hw,hle⟩ := liftB _ hu
    exact (a.order _).le_trans _ _ _ (h _ hw) hle
  have link (c : Calendar) (v) : earliest c p v ↔ checks c p v ∧ c.lit p.2.1 v :=
    ⟨fun h => ⟨h.checks,h.1.2.1⟩,fun ⟨h,e⟩ => ⟨⟨h.1.1,e,h.1.2⟩,h.2⟩⟩
  refine ⟨hc,fun y => and_congr Iff.rfl (or_congr (and_congr (not_congr ?_) Iff.rfl)
    (exists_congr fun v => and_congr ?_ Iff.rfl))⟩
  · exact ⟨fun ⟨_,h⟩ => (liftB _ h).imp fun _ => And.left,
      fun ⟨_,h⟩ => (liftA _ h).imp fun _ => And.left⟩
  rw [link,link,hc]
  exact and_congr_right fun h => one _ _ fun e =>
    skip (Prod.mk.inj e).1 ((Prod.mk.inj e).2 ▸ h)


end Dial
end Trace
end Toth
