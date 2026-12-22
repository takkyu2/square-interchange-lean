module

public import Toth.Track
public import Toth.Flux

/-! Different inlets cannot merge in a restricted diagram. No labelled infinite ends are used. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Trace

def Valid (ω : Sample) (p : Point) :=
  ∀ t, p.2.2 = some t → adjacent p.1 t.1 ∧ occurs (ω p.2.1) t

def Inlet (s : ℝ) (ω : Sample) (U : Set Site) (p : Point) :=
  Valid ω p ∧ p.1 ∈ U ∧ ∀ a, Hop s ω a p → a.1 ∉ U

variable {s : ℝ} {ω : Sample} {p q r : Point} {n m : ℕ} {U : Set Site}
  {x y : Site} {d : Dir} {j k : Index}

theorem Hop.valid (h : Hop s ω p q) : Valid ω q := by
  rcases h.2 with ⟨_,rfl⟩|⟨t,⟨⟨he,ho,_⟩,_⟩,rfl⟩
  · simp [Valid,advance]
  intro u hu
  obtain rfl : t = u := Option.some.inj hu
  refine ⟨?_,ho⟩
  rcases he with he|he <;> simp [adjacent,jump,he]

theorem Track.valid (h : Track s ω U p q n) (hp : Valid ω p) : Valid ω q := by
  cases h with
  | nil => exact hp
  | snoc _ e _ => exact e.valid

theorem Hop.prev (a : Hop s ω p q) (b : Hop s ω r q) :
    p.1 = r.1 ∧ p.2.1 = r.2.1 := by
  obtain ⟨hi,ha⟩ := a
  obtain ⟨hk,hb⟩ := b
  rcases ha with ⟨_,rfl⟩|⟨u,_,rfl⟩ <;> rcases hb with ⟨_,e⟩|⟨v,_,e⟩
  · have h := congrArg (fun a : Point => a.2.1) e
    refine ⟨(congrArg Prod.fst e : (advance s p).1 = (advance s r).1),?_⟩
    simp only [advance,next] at h
    split_ifs at h <;> omega
  · simp [advance,jump] at e
  · simp [advance,jump] at e
  simp only [jump,Prod.mk.injEq,Option.some.injEq] at e
  obtain ⟨h,h',rfl⟩ := e
  exact ⟨(Equiv.swap _ _).injective h,h'⟩

theorem Hop.precedes (a : Hop s ω p q) (b : Hop s ω r q) (hr : Valid ω r)
    {t : Tick} (ht : r.2.2 = some t) :
    ∃ u, p.2.2 = some u ∧ (tickOrder (ω p.2.1)).le t u := by
  by_contra hn
  obtain ⟨hs,hi⟩ := a.prev b
  obtain ⟨he,ho⟩ := hr _ ht
  have ht' : available ω p t := ⟨by rwa [hs],by rwa [hi],fun u hu hle => hn ⟨u,hu,hle⟩⟩
  rcases a.2 with ⟨n,_⟩|⟨u,f,e⟩
  · exact n ⟨_,ht'⟩
  rcases b.2 with ⟨_,g⟩|⟨v,h,g⟩
  · have := e.symm.trans g
    simp [advance,jump] at this
  obtain rfl : u = v := Option.some.inj (congrArg (fun a : Point => a.2.2) (e.symm.trans g))
  have hle := f.2 t ht'
  rw [hi] at hle
  exact h.1.2.2 t ht hle

theorem Hop.left_unique (a : Hop s ω p q) (b : Hop s ω r q)
    (hp : Valid ω p) (hr : Valid ω r) : p = r := by
  obtain ⟨hs,hi⟩ := a.prev b
  refine Prod.ext hs (Prod.ext hi ?_)
  cases hu : p.2.2 with
  | none =>
    cases ht : r.2.2 with
    | none => rfl
    | some t =>
      obtain ⟨_,h,_⟩ := a.precedes b hr ht
      rw [hu] at h
      contradiction
  | some u =>
    obtain ⟨t,ht,hle⟩ := b.precedes a hp hu
    obtain ⟨v,hv,hge⟩ := a.precedes b hr ht
    obtain rfl := Option.some.inj (hv.symm.trans hu)
    rw [hi] at hge
    rw [ht,(tickOrder _).le_antisymm _ _ hle hge]

theorem Track.recover (h : Track s ω U p q n) (a : Inlet s ω U p)
    (g : Track s ω U r q m) (b : Inlet s ω U r) : p = r ∧ n = m := by
  induction h generalizing m with
  | nil =>
    cases g with
    | nil => exact ⟨rfl,rfl⟩
    | snoc g e _ => exact (a.2.2 _ e (g.end_mem b.2.1)).elim
  | @snoc u v i h e _ ih =>
    cases g with
    | nil => exact (b.2.2 _ e (h.end_mem a.2.1)).elim
    | snoc g f _ =>
      obtain rfl := e.left_unique f (h.valid a.1) (g.valid b.1)
      obtain ⟨he,rfl⟩ := ih g
      exact ⟨he,rfl⟩

def above (d : Dir) (t : ℤ) := {x | t < coord d x}

theorem adj_move (x : Site) (d : Dir) :
    adjacent (move x d) (leg x d) ∧
      Equiv.swap (leg x d).1 (tip (leg x d)) (move x d) = x := by
  rcases d with ⟨a,b⟩
  cases a <;> simp [adjacent,leg,move,tip]

theorem Active.inlet (h : Active s ω x d k) :
    Inlet s ω (above d (coord d x)) (landing x d k) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain rfl : (leg x d,k.2) = t := Option.some.inj ht
    exact ⟨(adj_move _ _).1,h.2⟩
  · simp [above,landing,coord_move]
  intro a e
  rcases e.2 with ⟨_,u⟩|⟨t,_,u⟩
  · simp [advance,landing] at u
  obtain rfl : (leg x d,k.2) = t := Option.some.inj (congrArg (fun p : Point => p.2.2) u)
  have he : move x d = Equiv.swap (leg x d).1 (tip (leg x d)) a.1 := congrArg Prod.fst u
  have eq := congrArg (Equiv.swap (leg x d).1 (tip (leg x d))) he
  rw [(adj_move ..).2,Equiv.swap_apply_self] at eq
  exact fun m => lt_irrefl _ (show coord d x < coord d x by
    change coord d x < coord d a.1 at m
    rwa [← eq] at m)

theorem landing_injective (h : landing x d j = landing y d k) : x = y ∧ j = k := by
  simp only [landing,Prod.mk.injEq,Option.some.injEq] at h
  exact ⟨by cases he : d.1 <;> simpa [move,he] using h.1,Prod.ext h.2.1 h.2.2.2⟩

end Trace
end Toth
