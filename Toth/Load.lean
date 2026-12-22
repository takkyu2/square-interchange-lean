module

public import Toth.JournalTime

/-! Bound the two shorter records by the visits in the component of their marked endpoint. -/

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

open Account.Tube.Divider Pace

theorem further (v : free U C p) (h : p ≠ base x) : free U (insert x C) p := by
  refine ⟨v.1,fun t => ?_⟩
  rintro (e|e)
  · exact h ((eq_base t).trans (congrArg base e))
  exact v.2 t e

theorem Trail.before (t : Trail s ω U C p q l) (h : base x ∈ l) (a : p ≠ base x) :
    Trip s ω U (insert x C) p (base x) := by
  induction t with
  | last => exact (a (List.mem_singleton.mp h).symm).elim
  | @head p q r l m e v t ih =>
    rcases List.mem_cons.mp h with w|w
    · exact (a w.symm).elim
    by_cases b : q = base x
    · exact .last (b ▸ e)
    exact .head e (further v b) (ih w b)

theorem Trail.extra (t : Trail s ω U C p q l) (h : base x ∉ l) :
    Trail s ω U (insert x C) p q l := by
  induction t with
  | last m k => exact .last m k
  | @head p q r l m e v t ih =>
    have b : base x ∉ l := fun f => h (.tail _ f)
    exact .head m e (further v (by rintro rfl;exact b t.first)) (ih b)

theorem Trail.after (t : Trail s ω U C p q l) (h : base x ∈ l) :
    Trip s ω U (insert x C) (base x) q := by
  induction t with
  | last _ k =>
    obtain rfl := List.mem_singleton.mp h
    exact .last k
  | @head p q r l m e v t ih =>
    by_cases b : base x ∈ l
    · exact ih b
    obtain rfl := (List.mem_cons.mp h).resolve_right b
    exact .head e (further v (by rintro rfl;exact b t.first)) (t.extra b).trip

theorem Trip.relax (t : Trip s ω U C p q) (h : W ⊆ C) :
    Trip s ω U W p q := by
  induction t with
  | last k => exact .last k
  | head k e _ ih => exact .head k ⟨e.1,fun b c => e.2 b (h c)⟩ ih

theorem Trail.time_bound (t : Trail s ω D C p q l) (h : ¬free D C q)
    (e : x ∈ C) (w : p = base x ∨ q = base x) :
    laps l ≤ (company s D x ω).card + 1 := by
  rw [laps_eq,← List.toFinset_card_of_nodup ((t.nodup h).filter _)]
  apply le_trans _ (Finset.card_insert_le x (company s D x ω))
  apply le_trans _ (Finset.card_image_le (f := base))
  refine Finset.card_le_card ?_
  intro z hz
  obtain ⟨i,b⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
  have g := eq_base (of_decide_eq_true b)
  refine Finset.mem_image.mpr ⟨z.1,?_,g.symm⟩
  by_cases a : z.1 = x
  · exact Finset.mem_insert.mpr (.inl a)
  have u : base z.1 ∈ l := by rwa [← g]
  refine Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨a,t.mem i⟩,?_⟩))
  rcases w with rfl|rfl
  · refine Or.inl ((t.before u (fun k => a (congrArg Prod.fst k.symm))).relax ?_)
    exact Set.insert_subset (Or.inr e) (Set.singleton_subset_iff.mpr (Or.inl rfl))
  exact Or.inr ((t.after u).relax
    (Set.insert_subset (Or.inl rfl) (Set.singleton_subset_iff.mpr (Or.inr e))))

theorem Starts.short {N B : ℝ} (a : Starts s ω D C c p P) (e : x ∈ C)
    (w : p = base x ∨ P.terminal = base x) (h : Temperate s N B D ω) (u : 1 ≤ N) :
    (P.letters.length:ℝ) ≤ N * (loadAt s D x ω + 3 + B) := by
  obtain ⟨l,t,_,r⟩ := a.recorded
  obtain ⟨_,_,z⟩ := a.shape
  have b := Nat.cast_le (α := ℝ) |>.mpr (t.time_bound z.finish e w)
  rw [Nat.cast_add,Nat.cast_one] at b
  refine (Nat.cast_le.mpr r.length).trans ((t.clock z.finish a.1 h u).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans u)
  unfold loadAt
  linarith


open Marks Marks.Arms

theorem Trail.track (t : Trail s ω U C p q l) (b : q.1 ∈ U) :
    ∃ n, Track s ω U p q n ∧ n + charge p = laps l + charge q := by
  induction t with
  | last _ k =>
    refine ⟨_,.snoc .nil k b,?_⟩
    simp [laps,add_comm]
  | head _ k e _ ih =>
    obtain ⟨n,g,a⟩ := ih b
    refine ⟨_,Track.concat (.snoc .nil k e.1) g,?_⟩
    simp only [laps,List.map_cons,List.sum_cons] at *
    omega

theorem connects_of_track {n N : ℕ} (h : Track s ω U (base x) (base y) n)
    (hw : ∀ i, Regular (ω i)) (e : x ≠ y) (b : n ≤ N) :
    connects (plane s ω) U N x y := by
  have w : ∃ k, (plane s ω)^[k] x = y := ⟨n,h.position hw⟩
  have a := Nat.find_spec w
  have c := Nat.find_min' w (h.position hw)
  generalize g : Nat.find w = k at a c
  cases k with
  | zero => exact (e a).elim
  | succ k =>
    refine ⟨k,by omega,?_,a,?_⟩
    · intro i hi f
      apply Nat.find_min w (m := k-i) (by omega)
      have d := congrArg ((plane s ω)^[k-i]) f
      rw [← iterate_add_apply,show k-i+(i+1)=k+1 by omega,a] at d
      exact d.symm
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_middle.mp hz
    obtain ⟨z,u,_,v⟩ := h.visit (i := i) (by omega)
    rwa [u.position hw]

theorem Starts.connects {N k : ℕ} (a : Starts s ω D C c (base x) P)
    (h : P.terminal = base y) (d : y ∈ D) (w : x ≠ y) (hw : ∀ i, Regular (ω i))
    (b : ∀ p, (zone D c p).card ≤ k) (e : P.letters.length*k ≤ N) :
    Marks.Arms.connects (plane s ω) D N x y := by
  obtain ⟨l,t,u,r⟩ := a.recorded
  rw [h] at t
  obtain ⟨n,g,f⟩ := t.track d
  simp only [charge_base,Nat.add_right_cancel_iff] at f
  exact connects_of_track g hw w (f.le.trans ((r.cost u b).trans e))

end Room
end Trace
end Toth
