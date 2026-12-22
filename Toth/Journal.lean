module

public import Toth.Detect

/-! Relating a reader log to the physical segment before the first stop, including the exact order of visits. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial


open Relation

inductive Journey (s : ℝ) (ω : Sample) (U C : Set Site) : Point → Point → List Point → Prop
  | nil {p} : Journey s ω U C p p []
  | cons {p q r l} : free U C p → Hop s ω p q → Journey s ω U C q r l →
      Journey s ω U C p r (p::l)

variable {s : ℝ} {ω : Sample} {D : Finset Site} {U C : Set Site} {p q r : Point}
  {l m : List Point} {g : Pin} {z : Point × Logbook}

theorem Journey.snoc (t : Journey s ω U C p q l) (a : free U C q) (b : Hop s ω q r) :
    Journey s ω U C p r (l ++ [q]) := by
  induction t with
  | nil => exact .cons a b .nil
  | cons h e _ ih => exact .cons h e (ih a b)

theorem Journey.mem (t : Journey s ω U C p q l) (k : r ∈ l) : free U C r := by
  induction t with
  | nil => simp at k
  | cons h _ _ ih =>
    rcases List.mem_cons.mp k with rfl|u
    · exact h
    exact ih u

theorem Journey.travel (t : Journey s ω U C p q l) (e : free U C p) (u : ¬free U C q) :
    Trip s ω U C p q := by
  induction t with
  | nil => exact (u e).elim
  | @cons p q r l _ h k ih =>
    by_cases v : free U C q
    · exact .head h v (ih v u)
    cases k with
    | nil => exact .last h
    | cons a _ _ => exact (v a).elim

theorem recorded (k : history (real ω) s U C g z) :
    ∃ l, Journey s ω U C (entry U g) z.1 l ∧
      z.2 = letter z.1 :: (l.map letter).reverse := by
  induction k with
  | refl => exact ⟨[],.nil,rfl⟩
  | @tail a b _ h ih =>
    obtain ⟨l,e,v⟩ := ih
    exact ⟨_,e.snoc h.1 h.2.1,by rw [h.2.2,v];simp⟩

theorem Journey.record (t : Journey s ω U C p q l) {B : Logbook}
    (h : history (real ω) s U C g (p,letter p::B)) :
    history (real ω) s U C g (q,letter q :: ((l.map letter).reverse ++ B)) := by
  induction t generalizing B with
  | nil => exact h
  | @cons p q r l a b _ ih =>
    simpa using ih (B := letter p::B) (ReflTransGen.tail h ⟨a,b,rfl⟩)

theorem history_iff :
    history (real ω) s U C g z ↔
      ∃ l, Journey s ω U C (entry U g) z.1 l ∧ z.2 = letter z.1 :: (l.map letter).reverse := by
  refine ⟨recorded,?_⟩
  rcases z with ⟨q,w⟩
  rintro ⟨l,t,e⟩
  simp only at e
  subst w
  simpa using t.record (B := []) (g := g) (ReflTransGen.refl)


variable {I : Type*} {c : Site → I}

inductive Runs : List I → List I → Prop
  | nil : Runs [] []
  | cons {a v w} : Runs v w → Runs (a::v) (a::w)
  | duplicate {a v w} : Runs (a::v) (a::w) → Runs (a::a::v) (a::w)

theorem Journey.stitch (t : Journey s ω D C p q l) (e : free D C p) (u : ¬free D C q)
    (c : Site → I) :
    ∃ m, Stitch s ω D C c p q m ∧ Runs (l.map (unit c)) ((p::m).map (unit c)) := by
  induction t with
  | nil => exact (u e).elim
  | @cons p q r l a b k ih =>
    by_cases v : free D C q
    · obtain ⟨m,f,w⟩ := ih v u
      by_cases y : free (zone D c p) C q
      · have h : unit c q = unit c p := (in_zone.mp y.1).2
        refine ⟨m,f.more b y,?_⟩
        cases k with
        | nil => exact (u v).elim
        | cons =>
          simp only [List.map_cons,h] at w ⊢
          exact .duplicate w
      exact ⟨_,.head ⟨.last b,y⟩ v f,.cons w⟩
    cases k with
    | nil =>
      exact ⟨_,.last ⟨.last b,fun h => u ⟨zone_subset _ _ _ h.1,h.2⟩⟩ u,.cons .nil⟩
    | cons f _ _ => exact (v f).elim

theorem Journey.route (t : Journey s ω D C p q l) (e : free D C p) (u : ¬free D C q)
    (h : port s ω D C p) (c : Site → I) :
    ∃ P : Route, Starts s ω D C c p P ∧ P.terminal = q ∧
      Runs (l.map (unit c)) (P.letters.map (unit c)) := by
  obtain ⟨m,f,w⟩ := t.stitch e u c
  exact ⟨⟨p::m,q⟩,⟨h,f.links (h.feed_in c),rfl⟩,rfl,w⟩



namespace Runs

variable {v w : List I}

theorem same (k : Runs v w) (x : I) : x ∈ v ↔ x ∈ w := by
  induction k with
  | nil => exact Iff.rfl
  | cons _ ih => simp only [List.mem_cons,ih]
  | duplicate _ ih =>
    simp only [List.mem_cons,or_self_left] at ih ⊢
    exact ih

theorem prefix_eq (k : Runs v w) (a b : List I) (e : v = a ++ b) :
    ∃ s t, w = s ++ t ∧ ∀ x, x ∈ a ↔ x ∈ s := by
  induction k generalizing a b with
  | nil => simp at e; exact ⟨[],[],rfl,by simp [e.1]⟩
  | @cons z v w _ ih =>
    cases a with
    | nil => exact ⟨[],_,rfl,fun _ => Iff.rfl⟩
    | cons y a =>
      obtain ⟨rfl,g⟩ := List.cons.inj e
      obtain ⟨s,t,rfl,h⟩ := ih a b g
      exact ⟨z::s,t,rfl,by simp [h]⟩
  | @duplicate z v w _ ih =>
    cases a with
    | nil => exact ⟨[],_,rfl,fun _ => Iff.rfl⟩
    | cons y a =>
      obtain ⟨rfl,g⟩ := List.cons.inj e
      cases a with
      | nil => exact ⟨[z],w,rfl,fun _ => Iff.rfl⟩
      | cons y a =>
        obtain ⟨rfl,_⟩ := List.cons.inj g
        obtain ⟨s,t,l,h⟩ := ih (z::a) b g
        exact ⟨s,t,l,by simpa [or_self_left] using h⟩

theorem suffix_eq (k : Runs v w) (a b : List I) (e : v = a ++ b) :
    ∃ s t, w = s ++ t ∧ ∀ x, x ∈ b ↔ x ∈ t := by
  induction k generalizing a b with
  | nil => simp at e; exact ⟨[],[],rfl,by simp [e.2]⟩
  | @cons z v w h ih =>
    cases a with
    | nil => exact ⟨[],_,rfl,by rw [← List.nil_append b,← e]; exact (Runs.cons h).same⟩
    | cons y a =>
      obtain ⟨rfl,g⟩ := List.cons.inj e
      obtain ⟨s,t,rfl,tag⟩ := ih a b g
      exact ⟨z::s,t,rfl,tag⟩
  | @duplicate z v w h ih =>
    cases a with
    | nil => exact ⟨[],_,rfl,by rw [← List.nil_append b,← e]; exact (Runs.duplicate h).same⟩
    | cons y a => exact ih a b (List.cons.inj e).2

end Runs


end Room
end Trace
end Toth
