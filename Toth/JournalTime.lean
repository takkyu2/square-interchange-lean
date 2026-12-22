module

public import Toth.Post
public import Toth.Chunks

/-! Visits to actual units, including their multiplicities, and both inequalities for their elapsed time. -/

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

open Pace

theorem Trail.start (t : Trail s ω U C p q l) : ∃ m, l = p::m := by
  cases t <;> exact ⟨_,rfl⟩

theorem Trail.first (t : Trail s ω U C p q l) : p ∈ l := by
  obtain ⟨_,rfl⟩ := t.start
  exact .head _

theorem Trail.suffix (t : Trail s ω U C p q l) (e : z ∈ l) :
    ∃ k, Trail s ω U C z q k ∧ k.length ≤ l.length := by
  induction t with
  | last h a =>
    obtain rfl := List.mem_singleton.mp e
    exact ⟨_,.last h a,le_rfl⟩
  | head h a b t ih =>
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨_,.head h a b t,le_rfl⟩
    obtain ⟨_,u,v⟩ := ih e
    exact ⟨_,u,v.trans (Nat.le_succ _)⟩

theorem Trail.unique (t : Trail s ω U C p q l) (h : ¬free U C q)
    (w : Trail s ω U C p r m) (e : ¬free U C r) : q = r ∧ l = m := by
  cases t with
  | last a k =>
    cases w with
    | last _ u => exact ⟨k.unique u,rfl⟩
    | head _ u f _ => exact (h ((k.unique u).symm ▸ f)).elim
  | head _ k i t =>
    cases w with
    | last _ u => exact (e (k.unique u ▸ i)).elim
    | head _ u _ w =>
      obtain rfl := k.unique u
      obtain ⟨rfl,rfl⟩ := (t.journey i).identical h (w.journey i) e
      exact ⟨rfl,rfl⟩

theorem Trail.nodup (t : Trail s ω U C p q l) (h : ¬free U C q) : l.Nodup := by
  induction t with
  | last => simp
  | @head p q r l a e i t ih =>
    refine List.nodup_cons.mpr ⟨?_,ih h⟩
    intro w
    obtain ⟨k,u,v⟩ := t.suffix w
    obtain rfl := (u.unique h (.head a e i t) h).2
    simp at v

theorem Trail.common (t : Trail s ω U C p q l) (h : ¬free U C q)
    (w : Trail s ω U C z r m) (e : ¬free U C r)
    {x : Point} (a : x ∈ l) (b : x ∈ m) : q = r := by
  obtain ⟨_,u,_⟩ := t.suffix a
  obtain ⟨_,v,_⟩ := w.suffix b
  exact u.trip.unique h v.trip e

theorem Trail.chain (t : Trail s ω U C p q l) : l.IsChain (Hop s ω) := by
  induction t with
  | last => simp
  | head _ e _ t ih =>
    obtain ⟨_,rfl⟩ := t.start
    exact List.isChain_cons_cons.mpr ⟨e,ih⟩

theorem Trail.clock {N B : ℝ} (t : Trail s ω D C p q l) (h : ¬free D C q)
    (u : port s ω D C p) (w : Temperate s N B D ω) (a : 1 ≤ N) :
    (l.length:ℝ) ≤ N * ((laps l:ℝ)+2+B) := by
  have k : Valid ω p ∧ p.2.1 < pieces s := by
    rcases u with ⟨_,_,e⟩|⟨i,tick,h,o,d,rfl⟩
    · rw [eq_base e]
      exact ⟨by simp [Valid,base],Nat.succ_pos _⟩
    exact ⟨entry_valid (a := real ω) (g := (i,tick)) o D,h⟩
  obtain ⟨m,rfl⟩ := t.start
  have c := w p (t.mem t.first) k.2 m k.1 t.chain (List.nodup_cons.mp (t.nodup h)).2
  have d : laps m ≤ laps (p::m) := by simp [laps]
  rw [List.length_cons,Nat.cast_succ]
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d) (zero_le_one.trans a)]

theorem visitsOfRuns {a b : List I} (t : Runs a b) (e : a = l.map (unit c))
    (h : ∀ z ∈ l, z.1 ∈ D) : Pace.Visits (area D c) b l := by
  induction t generalizing l with
  | nil =>
    cases l with
    | nil => exact .nil
    | cons => contradiction
  | cons t ih =>
    cases l with
    | nil => contradiction
    | cons z l =>
      obtain ⟨rfl,w⟩ := List.cons.inj e
      refine .cons (u := [z]) (by simp) ?_ (ih w fun x i => h _ (.tail _ i))
      intro x m
      obtain rfl := List.mem_singleton.mp m
      exact Finset.mem_filter.mpr ⟨h _ (.head _),rfl⟩
  | @duplicate i a b t ih =>
    cases l with
    | nil => contradiction
    | cons z m =>
      obtain ⟨f,w⟩ := List.cons.inj e
      have v := ih w fun x k => h _ (.tail _ k)
      cases v with
      | @cons _ _ u v n g r =>
        refine .cons (u := z::u) (by simp) ?_ r
        intro x k
        rcases List.mem_cons.mp k with rfl|k
        · exact Finset.mem_filter.mpr ⟨h _ (.head _),f.symm⟩
        exact g _ k

theorem recast {a : List I} (h : Pace.Visits (area D c) a l) (e : a = m.map (unit c)) :
    Pace.Visits (zone D c) m l := by
  induction h generalizing m with
  | nil =>
    cases m with
    | nil => exact .nil
    | cons => contradiction
  | cons k g _ ih =>
    cases m with
    | nil => contradiction
    | cons z m =>
      obtain ⟨rfl,h⟩ := List.cons.inj e
      exact .cons k g (ih h)

theorem Trail.visits (t : Trail s ω D C p q l) (h : ¬free D C q) (a : Starts s ω D C c p P) :
    Pace.Visits (zone D c) P.letters l :=
  recast (visitsOfRuns (t.record h a).2 rfl (fun _ => t.mem)) rfl

theorem Starts.recorded (a : Starts s ω D C c p P) :
    ∃ l, Trail s ω D C p P.terminal l ∧ l.Nodup ∧ Pace.Visits (zone D c) P.letters l := by
  obtain ⟨m,_,h⟩ := a.shape
  obtain ⟨l,t⟩ := trail h.trip a.1.inside
  exact ⟨_,t,t.nodup h.finish,t.visits h.finish a⟩

end Room
end Trace
end Toth
