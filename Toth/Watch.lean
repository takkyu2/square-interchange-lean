module

public import Toth.Dial

/-! The inspected sets of slots are determined by the path and have multiplicity at most two. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter

namespace Toth
namespace Trace

namespace Dial


open Relation Slots Readers

abbrev Pin := ℕ × Tick

def src (U : Set Site) (e : Edge) := if e.1 ∈ U then tip e else e.1
def dst (U : Set Site) (e : Edge) := if e.1 ∈ U then e.1 else tip e
def door (U : Set Site) (e : Edge) := src U e ∉ U ∧ dst U e ∈ U

def entry (U : Set Site) (g : Pin) : Point := (dst U g.2.1,g.1,some g.2)

def free (U C : Set Site) (p : Point) := p.1 ∈ U ∧ (timeZero p → p.1 ∉ C)

def reach (a : Calendar) (s : ℝ) (U C : Set Site) (g : Pin) (q : Point) :=
  ReflTransGen (fun p r => free U C p ∧ stepAt a s p r) (entry U g) q

def reads (a : Calendar) (s : ℝ) (U C : Set Site) (g w : Pin) :=
  door U g.2.1 ∧ (g = w ∨ (a.lit g.1 g.2 ∧ ∃ p, reach a s U C g p ∧
    free U C p ∧ p.2.1 = w.1 ∧ checks a p w.2))

variable {a b : Calendar} {s : ℝ} {U C : Set Site} {p q r : Point} {g j w : Pin}

theorem entry_valid (h : a.lit g.1 g.2) (U : Set Site) : valid a (entry U g) := by
  intro t ht
  obtain rfl : g.2 = t := Option.some.inj ht
  refine ⟨?_,h⟩
  unfold adjacent entry dst
  split <;> simp

theorem reach.validAt (h : reach a s U C g p) (hg : a.lit g.1 g.2) : valid a p := by
  cases h with
  | refl => exact entry_valid hg U
  | tail _ e => exact e.2.result_valid

theorem blocked (h : door U g.2.1) (e : stepAt a s p (entry U g)) : p.1 ∉ U := by
  rcases e.2 with ⟨_,he⟩|⟨t,_,he⟩
  · simp [entry,advance] at he
  obtain rfl : g.2 = t := Option.some.inj (congrArg (fun z : Point => z.2.2) he)
  have eq : dst U g.2.1 = Equiv.swap g.2.1.1 (tip g.2.1) p.1 := congrArg Prod.fst he
  have hswap := congrArg (Equiv.swap g.2.1.1 (tip g.2.1)) eq
  rw [Equiv.swap_apply_self] at hswap
  rw [← hswap]
  have hs : Equiv.swap g.2.1.1 (tip g.2.1) (dst U g.2.1) = src U g.2.1 := by
    unfold dst src
    split <;> simp
  rw [hs]; exact h.1

theorem reach.exclusive (h : reach a s U C g p) (k : reach a s U C j p)
    (hg : a.lit g.1 g.2) (hj : a.lit j.1 j.2) (dg : door U g.2.1) (dj : door U j.2.1) :
    g = j := by
  induction h with
  | refl =>
    generalize he : entry U g = z at k
    cases k with
    | refl =>
      refine Prod.ext ?_ (Option.some.inj (congrArg (fun z : Point => z.2.2) he))
      exact congrArg (fun z : Point => z.2.1) he
    | tail _ e => exact (blocked dg (he.symm ▸ e.2) e.1.1).elim
  | tail h e ih =>
    cases k with
    | refl => exact (blocked dj e.2 e.1.1).elim
    | tail k f =>
      obtain rfl := e.2.left_unique f.2 (reach.validAt h hg) (reach.validAt k hj)
      exact ih k

def side (a : Calendar) (s : ℝ) (U C : Set Site) (w : Pin) (x : Site) (g : Pin) :=
  door U g.2.1 ∧ ((g = w ∧ x = src U w.2.1) ∨
    (a.lit g.1 g.2 ∧ ∃ p, reach a s U C g p ∧ free U C p ∧
      p.2.1 = w.1 ∧ checks a p w.2 ∧ p.1 = x))

theorem reads.sideAt (h : reads a s U C g w) :
    ∃ x ∈ ({w.2.1.1,tip w.2.1} : Finset Site), side a s U C w x g := by
  rcases h with ⟨d,rfl|⟨z,p,hp,hf,i,e⟩⟩
  · exact ⟨src U g.2.1,by unfold src; split <;> simp,d,.inl ⟨rfl,rfl⟩⟩
  exact ⟨p.1,by simpa [adjacent] using e.1.1,d,.inr ⟨z,p,hp,hf,i,e,rfl⟩⟩

theorem side_inj {x : Site} (h : side a s U C w x g) (k : side a s U C w x j) :
    g = j := by
  rcases h with ⟨d,⟨rfl,rfl⟩|⟨z,p,hp,hf,i,e,rfl⟩⟩
  · rcases k with ⟨_,⟨rfl,_⟩|⟨_,p,_,f,_,_,he⟩⟩
    · rfl
    exact (d.1 (he ▸ f.1)).elim
  rcases k with ⟨dj,⟨rfl,he⟩|⟨z',q,hq,_,j',e',he⟩⟩
  · exact (dj.1 (he ▸ hf.1)).elim
  obtain rfl := e.unique e' he.symm (i.trans j'.symm) (hp.validAt z) (hq.validAt z')
  exact hp.exclusive hq z z' d dj


abbrev Label := Site × ℕ
abbrev Logbook := List Label
def letter (p : Point) : Label := (p.1,charge p)

/-- The most recent arrival is the head of the log, including any exit. -/
def history (a : Calendar) (s : ℝ) (U C : Set Site) (g : Pin) (z : Point × Logbook) :=
  ReflTransGen (fun x y => free U C x.1 ∧ stepAt a s x.1 y.1 ∧ y.2 = letter y.1 :: x.2)
    (entry U g,[letter (entry U g)]) z

def accepts (a : Calendar) (s : ℝ) (U C : Set Site) (g : Pin)
    (P : Edge → Logbook → Prop) :=
  door U g.2.1 ∧ a.lit g.1 g.2 ∧ ∃ z, history a s U C g z ∧ P g.2.1 z.2

theorem unread {P : Edge → Logbook → Prop} (ord : b.order = a.order)
    (one : ∀ i t, (i,t) ≠ w → (b.lit i t ↔ a.lit i t))
    (hn : ¬ reads a s U C g w) :
    (∀ v, reads b s U C g v ↔ reads a s U C g v) ∧
      (accepts b s U C g P ↔ accepts a s U C g P) := by
  by_cases d : door U g.2.1
  · have ne : g ≠ w := fun he => hn ⟨d,.inl he⟩
    have lit := one g.1 g.2 ne
    by_cases h : a.lit g.1 g.2
    · have fixed (x) (hx : reach a s U C g x) (hf : free U C x) :=
        uninspected (s := s) (t := w.2) (i := w.1) (p := x) ord one
          (fun j e => hn ⟨d,.inr ⟨h,x,hx,hf,j,e⟩⟩)
      have hr (x) : reach b s U C g x ↔ reach a s U C g x := by
        constructor
        · intro k
          induction k with
          | refl => exact .refl
          | tail _ e ih => exact .tail ih ⟨e.1,((fixed _ ih e.1).2 _).mp e.2⟩
        intro k
        induction k with
        | refl => exact .refl
        | tail u e ih => exact .tail ih ⟨e.1,((fixed _ u e.1).2 _).mpr e.2⟩
      have hh (z) : history b s U C g z ↔ history a s U C g z := by
        have proj {c : Calendar} {q} (e : history c s U C g q) : reach c s U C g q.1 := by
          induction e with
          | refl => exact .refl
          | tail _ f ih => exact .tail ih ⟨f.1,f.2.1⟩
        constructor
        · intro k
          induction k with
          | refl => exact .refl
          | tail _ e ih => exact .tail ih ⟨e.1,((fixed _ (proj ih) e.1).2 _).mp e.2.1,e.2.2⟩
        intro k
        induction k with
        | refl => exact .refl
        | tail u e ih => exact .tail ih ⟨e.1,((fixed _ (proj u) e.1).2 _).mpr e.2.1,e.2.2⟩
      refine ⟨fun v => ?_,by simp only [accepts,lit,hh]⟩
      simp only [reads,lit,hr]
      refine and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl
        (exists_congr fun p => and_congr_right fun k => and_congr_right fun j =>
          and_congr Iff.rfl ((fixed p k j).1 _))))
    simp [reads,accepts,lit,h]
  simp [reads,accepts,d]


def rank (t : Tick) : ℕ ×ₗ ℤ ×ₗ ℤ ×ₗ Bool :=
  toLex (t.2,toLex (t.1.1.1,toLex (t.1.1.2,t.1.2)))

@[instance_reducible] def bySlot := LinearOrder.lift' rank (by
  rintro ⟨⟨⟨x,y⟩,d⟩,i⟩ ⟨⟨⟨z,w⟩,e⟩,j⟩ h
  simp_all [rank])

variable {F : Finset Edge} {n : ℕ}

def pin (i : At s F n) : Pin := (i.1.val,i.2.1.val,i.2.2.val)

theorem pin_inj : Injective (pin (s := s) (F := F) (n := n)) := by
  intro i j h
  exact Prod.ext (Subtype.ext (Prod.mk.inj h).1)
    (Prod.ext (Subtype.ext (Prod.mk.inj (Prod.mk.inj h).2).1)
      (Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).2))

def screen (x : At s F n → Bool) : Calendar :=
  ⟨fun _ => bySlot,fun i t => ∃ g : At s F n, pin g = (i,t) ∧ x g = true⟩

theorem is_on (x : At s F n → Bool) (g : At s F n) :
    (screen x).lit (pin g).1 (pin g).2 ↔ x g = true := by
  refine ⟨?_,fun e => ⟨g,rfl,e⟩⟩
  rintro ⟨i,h,e⟩
  rwa [← pin_inj (show pin i = pin g from h)]

def seen (U C : Set Site) (g : At s F n) (x : At s F n → Bool) :=
  Finset.univ.filter fun i : At s F n => reads (screen x) s U C (pin g) (pin i)

theorem two (s : ℝ) (F : Finset Edge) (n : ℕ) (U C : Set Site) :
    ReadTwo (seen (s := s) (F := F) (n := n) U C) := by
  intro x j
  let w := pin j
  let D : Finset Site := {w.2.1.1,tip w.2.1}
  let H := users (seen U C) x j
  have ex (i : At s F n) (hi : i ∈ H) :
      ∃ y ∈ D, side (screen x) s U C w y (pin i) := by
    simp only [H,users,seen,Finset.mem_filter] at hi
    exact reads.sideAt hi.2.2
  choose! f hf he using ex
  refine (Finset.card_le_card_of_injOn (s := H) (t := D) f hf ?_).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  intro i hi k hk e
  exact pin_inj (side_inj (he i hi) (e.symm ▸ he k hk))

def claim (U C : Set Site) (P : Edge → Logbook → Prop) (g : At s F n) (x : At s F n → Bool) :=
  if accepts (screen x) s U C (pin g) P then (1:ℝ) else 0

theorem reads_claim (U C : Set Site) (P : Edge → Logbook → Prop) (g : At s F n) :
    Reads (seen U C g) (claim U C P g) := by
  have aux (x : At s F n → Bool) (i) (hi : i ∉ seen U C g x) (b : Bool) :=
    unread (P := P) (a := screen x) (b := screen (update x i b))
      (s := s) (U := U) (C := C) (w := pin i) (g := pin g) rfl
      (by
        intro k t h
        exact exists_congr fun v => and_congr_right fun e => by
          have hv : v ≠ i := fun he => h (e.symm.trans (congrArg pin he))
          rw [update_of_ne hv]) (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  refine ⟨fun x i hi b => ?_,fun x i hi b => ?_⟩
  · ext v
    simp only [seen,Finset.mem_filter,(aux x i hi b).1]
  simp only [claim,(aux x i hi b).2]

theorem claim_binary (s : ℝ) (F : Finset Edge) (n : ℕ) (U C : Set Site)
    (P : Edge → Logbook → Prop) :
    Binary (claim (s := s) (F := F) (n := n) U C P) := by
  intro g x
  unfold claim
  split <;> simp


end Dial
end Trace
end Toth
