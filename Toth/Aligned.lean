module

public import Toth.Watch
public import Toth.Frame

/-! Relabel ringing edges in each slab by any order-preserving list of names. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter

namespace Toth
namespace Trace

namespace Dial


open Slots Relation

def covers (F : Finset Edge) (U : Set Site) :=
  ∀ x ∈ U, ∀ e, adjacent x e → e ∈ F

abbrev Names := ℕ → Tick → Tick

structure Align (a b : Calendar) (s : ℝ) (F : Finset Edge) (f : Names) : Prop where
  edge : ∀ i t, (f i t).1 = t.1
  lit : ∀ i, i < pieces s → ∀ t, t.1 ∈ F → a.lit i t → b.lit i (f i t)
  onto : ∀ i, i < pieces s → ∀ u, u.1 ∈ F → b.lit i u → ∃ t, a.lit i t ∧ f i t = u
  order : ∀ i, i < pieces s → ∀ t, t.1 ∈ F → a.lit i t → ∀ u, u.1 ∈ F → a.lit i u →
    ((b.order i).le (f i t) (f i u) ↔ (a.order i).le t u)

def relabel (f : Names) (p : Point) : Point :=
  (p.1,p.2.1,p.2.2.map (f p.2.1))

def renamePin (f : Names) (g : Pin) : Pin := (g.1,f g.1 g.2)

variable {a b : Calendar} {s : ℝ} {U C : Set Site} {F : Finset Edge}
    {f : Names} {p q z : Point} {g : Pin} {t u : Tick} {i : ℕ}

theorem relabel_free (f : Names) (p : Point) :
    free U C (relabel f p) ↔ free U C p := by
  simp [free,timeZero,relabel]

theorem relabel_letter (f : Names) (p : Point) : letter (relabel f p) = letter p := by
  rcases p with ⟨x,i,_|t⟩ <;> by_cases h : i = 0 <;>
    simp [letter,relabel,charge,timeZero,h]

namespace Align

variable (e : Align a b s F f)

include e

theorem inj (hi : i < pieces s) (ht : t.1 ∈ F) (ha : a.lit i t)
    (hu : u.1 ∈ F) (hb : a.lit i u) (h : f i t = f i u) : t = u :=
  (a.order i).le_antisymm _ _ ((e.order i hi t ht ha u hu hb).mp (by
    rw [h]; exact (b.order _).le_refl _)) ((e.order i hi u hu hb t ht ha).mp (by
    rw [h]; exact (b.order _).le_refl _))

theorem relabel_entry (U : Set Site) (g : Pin) :
    entry U (renamePin f g) = relabel f (entry U g) := by
  simp [relabel,renamePin,entry,e.edge]

theorem relabel_jump (p : Point) (t : Tick) :
    jump (relabel f p) (f p.2.1 t) = relabel f (jump p t) := by
  simp [jump,relabel,e.edge]

variable (hc : covers F U) (hp : p.1 ∈ U) (hv : valid a p) (hi : p.2.1 < pieces s)

include hc hp hv hi in
theorem pot (ht : a.lit p.2.1 t) (htF : t.1 ∈ F) :
    possible b (relabel f p) (f p.2.1 t) ↔ possible a p t := by
  simp only [possible,relabel,e.edge,e.lit _ hi _ htF ht,ht,true_and]
  cases h : p.2.2 with
  | none => simp
  | some u =>
    obtain ⟨ha,hu⟩ := hv u h
    simp only [Option.map_some,Option.some.injEq,forall_eq']
    exact and_congr Iff.rfl (not_congr (e.order _ hi _ htF ht _ (hc _ hp _ ha) hu))

include hc hp hv hi in
theorem possible_eq (u : Tick) :
    possible b (relabel f p) u ↔ ∃ t, possible a p t ∧ f p.2.1 t = u := by
  constructor
  · intro h
    have hf : u.1 ∈ F := hc _ hp _ h.1
    obtain ⟨t,ht,rfl⟩ := e.onto _ hi u hf h.2.1
    rw [e.edge] at hf
    exact ⟨t,(e.pot hc hp hv hi ht hf).mp h,rfl⟩
  rintro ⟨t,h,rfl⟩
  exact (e.pot hc hp hv hi h.2.1 (hc _ hp _ h.1)).mpr h

include hc hp hv hi in
theorem first_eq (u : Tick) :
    earliest b (relabel f p) u ↔ ∃ t, earliest a p t ∧ f p.2.1 t = u := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := (e.possible_eq hc hp hv hi _).mp h.1
    refine ⟨t,⟨ht,fun v k => ?_⟩,rfl⟩
    exact (e.order _ hi _ (hc _ hp _ ht.1) ht.2.1 _ (hc _ hp _ k.1) k.2.1).mp
      (h.2 _ ((e.possible_eq hc hp hv hi _).mpr ⟨v,k,rfl⟩))
  rintro ⟨t,h,rfl⟩
  refine ⟨(e.possible_eq hc hp hv hi _).mpr ⟨_,h.1,rfl⟩,fun v k => ?_⟩
  obtain ⟨w,hw,rfl⟩ := (e.possible_eq hc hp hv hi _).mp k
  exact (e.order _ hi _ (hc _ hp _ h.1.1) h.1.2.1 _ (hc _ hp _ hw.1) hw.2.1).mpr (h.2 _ hw)

include hc hp hv in
theorem step_eq (z : Point) :
    stepAt b s (relabel f p) z ↔ ∃ q, stepAt a s p q ∧ relabel f q = z := by
  have same (j : p.2.1 < pieces s) :
      (∃ u, possible b (relabel f p) u) ↔ ∃ t, possible a p t := by
    simp only [e.possible_eq hc hp hv j]
    exact ⟨fun ⟨_,t,h,_⟩ => ⟨t,h⟩,fun ⟨t,h⟩ => ⟨_,t,h,rfl⟩⟩
  constructor
  · rintro ⟨j,⟨h,rfl⟩|⟨u,h,rfl⟩⟩
    · exact ⟨advance s p,⟨j,.inl ⟨(not_congr (same j)).mp h,rfl⟩⟩,rfl⟩
    obtain ⟨t,ht,rfl⟩ := (e.first_eq hc hp hv j _).mp h
    exact ⟨_,⟨j,.inr ⟨t,ht,rfl⟩⟩,(e.relabel_jump ..).symm⟩
  rintro ⟨q,⟨j,⟨h,rfl⟩|⟨t,h,rfl⟩⟩,rfl⟩
  · exact ⟨j,.inl ⟨(not_congr (same j)).mpr h,rfl⟩⟩
  exact ⟨j,.inr ⟨_,(e.first_eq hc hp hv j _).mpr ⟨t,h,rfl⟩,(e.relabel_jump ..).symm⟩⟩

end Align

theorem history.validAt {v} (h : history a s U C g v)
    (hg : a.lit g.1 g.2) : valid a v.1 := by
  cases h with
  | refl => exact entry_valid hg U
  | tail _ e => exact e.2.1.result_valid

theorem Align.history_eq (e : Align a b s F f) (hc : covers F U) (hg : a.lit g.1 g.2)
    (v : Point × Logbook) :
    history b s U C (renamePin f g) v ↔
      ∃ w, history a s U C g w ∧ (relabel f w.1,w.2) = v := by
  constructor
  · intro h
    induction h with
    | refl =>
      refine ⟨_,.refl,?_⟩
      rw [e.relabel_entry,relabel_letter]
    | @tail v z _ he ih =>
      obtain ⟨w,hw,rfl⟩ := ih
      have k := (relabel_free f w.1).mp he.1
      obtain ⟨q,hq,eq⟩ := (e.step_eq hc k.1 (hw.validAt hg) _).mp he.2.1
      refine ⟨(q,z.2),.tail hw ⟨k,hq,?_⟩,Prod.ext eq rfl⟩
      exact he.2.2.trans (by rw [← eq,relabel_letter])
  rintro ⟨w,h,rfl⟩
  induction h with
  | refl =>
    unfold history
    rw [e.relabel_entry,relabel_letter]
  | tail u he ih =>
    exact .tail ih ⟨(relabel_free _ _).mpr he.1,
      (e.step_eq hc he.1.1 (history.validAt u hg) _).mpr ⟨_,he.2.1,rfl⟩,
      he.2.2.trans (by simp only [relabel_letter])⟩

theorem Align.accepts_eq (e : Align a b s F f) (hc : covers F U)
    (hg : a.lit g.1 g.2) (hi : g.1 < pieces s) (hf : g.2.1 ∈ F) (P : Edge → Logbook → Prop) :
    accepts b s U C (renamePin f g) P ↔ accepts a s U C g P := by
  have he : (renamePin f g).2.1 = g.2.1 := e.edge _ _
  have ha : b.lit (renamePin f g).1 (renamePin f g).2 := e.lit _ hi _ hf hg
  simp only [accepts,he,ha,hg,true_and,e.history_eq hc hg]
  exact and_congr Iff.rfl ⟨fun ⟨_,⟨w,h,eq⟩,k⟩ => ⟨w,h,by rwa [← eq] at k⟩,
    fun ⟨w,h,k⟩ => ⟨_,⟨w,h,rfl⟩,k⟩⟩


end Dial
end Trace
end Toth
