module

public import Toth.March

/-! A physical list of visits starting at a cut and excluding the terminal. The starting visit need not be free. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

open Wiring

variable {I : Type*} {s : ℝ} {ω : Sample} {D : Finset Site} {U C W : Set Site}
  {p q r z : Point} {x y : Site} {P Q : Route} {l m : List Point} {c : Site → I}

inductive Trail (s : ℝ) (ω : Sample) (U C : Set Site) : Point → Point → List Point → Prop
  | last {p q : Point} : p.1 ∈ U → Hop s ω p q → Trail s ω U C p q [p]
  | head {p q r : Point} {l : List Point} : p.1 ∈ U → Hop s ω p q → free U C q → Trail s ω U C q r l →
      Trail s ω U C p r (p::l)

theorem trail (h : Trip s ω U C p q) (e : p.1 ∈ U) : ∃ l, Trail s ω U C p q l := by
  induction h with
  | last a => exact ⟨_,.last e a⟩
  | head a b _ ih =>
    obtain ⟨_,k⟩ := ih b.1
    exact ⟨_,.head e a b k⟩

theorem Trail.mem (t : Trail s ω U C p q l) (k : z ∈ l) : z.1 ∈ U := by
  induction t with
  | last a _ => simpa [List.mem_singleton.mp k] using a
  | head a _ _ _ ih =>
    rcases List.mem_cons.mp k with rfl|g
    · exact a
    exact ih g

theorem Trail.trip (t : Trail s ω U C p q l) : Trip s ω U C p q := by
  induction t with
  | last _ k => exact .last k
  | head _ k e _ ih => exact .head k e ih

theorem Trail.mono (t : Trail s ω U C p q l) (h : U ⊆ W) :
    Trail s ω W C p q l := by
  induction t with
  | last a k => exact .last (h a) k
  | head a k e _ ih => exact .head (h a) k ⟨h e.1,e.2⟩ ih

theorem Trail.relax (t : Trail s ω U C p q l) (h : W ⊆ C) :
    Trail s ω U W p q l := by
  induction t with
  | last a k => exact .last a k
  | head a k e _ ih => exact .head a k ⟨e.1,fun b c => e.2 b (h c)⟩ ih

theorem Trail.journey (t : Trail s ω U C p q l) (e : free U C p) :
    Journey s ω U C p q l := by
  induction t with
  | last _ k => exact .cons e k .nil
  | head _ k f _ ih => exact .cons e k (ih f)

theorem Journey.identical (t : Journey s ω U C p q l) (h : ¬free U C q)
    (u : Journey s ω U C p r m) (e : ¬free U C r) : q = r ∧ l = m := by
  induction t generalizing m with
  | nil =>
    cases u with
    | nil => exact ⟨rfl,rfl⟩
    | cons a => exact (h a).elim
  | cons a b _ ih =>
    cases u with
    | nil => exact (e a).elim
    | cons _ c u =>
      obtain rfl := b.unique c
      obtain ⟨rfl,rfl⟩ := ih h u
      exact ⟨rfl,rfl⟩

theorem Trail.stitch (t : Trail s ω D C p q l) (h : ¬free D C q) (c : Site → I) :
    ∃ m, Stitch s ω D C c p q m ∧ Runs (l.map (unit c)) ((p::m).map (unit c)) := by
  induction t with
  | last _ b =>
    exact ⟨_,.last ⟨.last b,fun e => h ⟨zone_subset _ _ _ e.1,e.2⟩⟩ h,.cons .nil⟩
  | @head p q r l _ b v t ih =>
    obtain ⟨m,f,w⟩ := ih h
    by_cases y : free (zone D c p) C q
    · have e : unit c q = unit c p := (in_zone.mp y.1).2
      refine ⟨m,f.more b y,?_⟩
      cases t <;> simp only [List.map_cons,e] at w ⊢ <;> exact .duplicate w
    exact ⟨_,.head ⟨.last b,y⟩ v f,.cons w⟩

theorem Trail.route (t : Trail s ω D C p q l) (e : ¬free D C q)
    (a : port s ω D C p) (c : Site → I) :
    ∃ P, Starts s ω D C c p P ∧ P.terminal = q ∧
      Runs (l.map (unit c)) (P.letters.map (unit c)) := by
  obtain ⟨m,f,w⟩ := t.stitch e c
  exact ⟨⟨p::m,q⟩,⟨a,f.links (a.feed_in c),rfl⟩,rfl,w⟩

theorem Trail.record (t : Trail s ω D C p q l) (e : ¬free D C q)
    (a : Starts s ω D C c p P) :
    P.terminal = q ∧ Runs (l.map (unit c)) (P.letters.map (unit c)) := by
  obtain ⟨_,h,k⟩ := t.route e a.1 c
  exact h.unique a ▸ k


theorem Stitch.end_cell (t : Stitch s ω D C c p q l) (a : p.1 ∈ D) :
    Block (unit c) (unit c (mirror q)) (p::l) := by
  induction t with
  | last k _ =>
    exact ⟨_,[],rfl, (in_zone.mp (k.1.mirror_mem (self_mem c a))).2.symm⟩
  | @head p q r l _ i _ ih =>
    obtain ⟨x,w,h,e⟩ := ih i.1
    exact ⟨x,w++[p],by rw [List.reverse_cons,h];rfl,e⟩

theorem end_cell {A : Type*} {cell : A → I} {v : I → Bool} {i : I} {a b : List A}
    (t : Ear.Thin cell v a b) (u : Block cell i a) : i ∈ b.map cell := by
  induction t with
  | nil => simp [Block] at u
  | @pass x p e _ _ ih =>
    cases p with
    | nil =>
      obtain ⟨z,w,g,k⟩ := u
      have h : x = z := (List.cons.inj g).1
      simp [h,k]
    | cons y p =>
      obtain ⟨z,w,g,k⟩ := u
      rw [List.reverse_cons] at g
      obtain ⟨r,y₁⟩ := List.exists_cons_of_ne_nil (show (y::p).reverse ≠ [] by simp)
      obtain ⟨d,y₁⟩ := y₁
      rw [y₁,List.cons_append] at g
      exact List.mem_cons_of_mem _ (ih ⟨r,d,y₁,by rw [(List.cons.inj g).1];exact k⟩)
  | @cut x w p e _ h _ _ ih =>
    cases p with
    | nil =>
      rw [List.append_nil] at u
      obtain ⟨l,a,d,f⟩ := u
      obtain ⟨z,b,r,g⟩ := h
      have y := (List.cons.inj (r.symm.trans d)).1
      rw [List.map_cons,← g,y,f]
      exact .head _
    | cons y p =>
      obtain ⟨z,w,g,k⟩ := u
      rw [List.reverse_append] at g
      obtain ⟨r,d,y₁⟩ := List.exists_cons_of_ne_nil (show (y::p).reverse ≠ [] by simp)
      rw [y₁,List.cons_append] at g
      exact List.mem_cons_of_mem _ (ih ⟨r,d,y₁,by rw [(List.cons.inj g).1];exact k⟩)

end Room
end Trace
end Toth
