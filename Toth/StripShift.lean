module

public import Toth.Strip

/-! Measurability and translation of positive strip excursions. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Trace

open Relation

theorem finite_certificate {X : Type*} {a b : X} (R : X → X → Prop) :
    ReflTransGen R a b ↔ ∃ D : Finset (X × X),
      ReflTransGen (fun u v => (u,v) ∈ D) a b ∧ ∀ p ∈ D, R p.1 p.2 := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨∅,.refl,by simp⟩
    | @tail x y _ he ih =>
      obtain ⟨D,h,hD⟩ := ih
      refine ⟨insert (x,y) D,.tail (b := x) ?_ (Finset.mem_insert_self _ _),?_⟩
      · exact ReflTransGen.mono (fun _ _ ha => Finset.mem_insert_of_mem ha) _ _ h
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl|e
      · exact he
      exact hD _ e
  rintro ⟨D,h,hD⟩
  exact ReflTransGen.mono (fun x y e => hD (x,y) e) _ _ h

theorem measurable_path {X Ω : Type*} [Countable X] [MeasurableSpace Ω]
    {R : Ω → X → X → Prop} (hr : ∀ a b, Measurable fun ω => R ω a b) (a b : X) :
    Measurable fun ω => ReflTransGen (R ω) a b := by
  rw [show (fun ω => ReflTransGen (R ω) a b) = (fun ω => ∃ D : Finset (X × X),
      ReflTransGen (fun u v => (u,v) ∈ D) a b ∧ ∀ p ∈ D, R ω p.1 p.2) from
    funext fun ω => propext (finite_certificate _)]
  exact Measurable.exists fun D => measurable_const.and (Measurable.forall fun p =>
    measurable_const.imp (hr _ _))

theorem measurable_through (s : ℝ) (x : Site) (d : Dir) (n : ℕ) (k : Index) :
    Measurable fun ω => Through s ω x d n k := by
  have ma : Measurable fun ω => Active s ω x d k :=
    measurable_const.and (measurableSet_setOfPred.mp (measurableSet_lt measurable_const
      ((measurable_pi_apply (leg x d)).comp (measurable_pi_apply k.1)).fst))
  exact ma.and (Measurable.exists fun y => (measurable_path
    (R := fun ω u v => Hop s ω u v ∧ coord d x < coord d v.1)
    (fun u v => (measurable_hop s u v).and measurable_const) _ y).and measurable_const)

theorem equiv_path {X Y : Type*} (e : X ≃ Y) {R : X → X → Prop} {T : Y → Y → Prop}
    (h : ∀ a b, R a b ↔ T (e a) (e b)) (x y : X) :
    ReflTransGen R x y ↔ ReflTransGen T (e x) (e y) := by
  refine ⟨ReflTransGen.lift e (fun a b => (h a b).mp) x y,fun ht => ?_⟩
  have hi (a b : Y) (hp : T a b) : R (e.symm a) (e.symm b) :=
    (h _ _).mpr (by simpa using hp)
  have r : ReflTransGen R (e.symm (e x)) (e.symm (e y)) :=
    ReflTransGen.lift e.symm hi _ _ ht
  simpa using r

def offset (v : Site) : Equiv.Perm Point :=
  (Equiv.addRight v).prodCongr ((Equiv.refl _).prodCongr (tickShift v).optionCongr)

theorem offset_available (v : Site) (ω : Sample) (p : Point) (t : Tick) :
    available (shift v ω) p t ↔ available ω (offset v p) (tickShift v t) := by
  rcases p with ⟨x,i,r⟩
  refine and_congr ?_ (and_congr Iff.rfl ?_)
  · change (x = t.1.1 ∨ x = tip t.1) ↔
      (x+v = t.1.1+v ∨ x+v = tip (edgeShift v t.1))
    rw [shift_tip]
    simp
  cases r with
  | none =>
    change later _ none _ ↔ later _ none _
    simp [later]
  | some u =>
    change later (pull v (ω i)) (some u) t ↔ later (ω i) (some (tickShift v u)) (tickShift v t)
    simp only [later,Option.some.injEq,forall_eq',order_shift]

theorem offset_first (v : Site) (ω : Sample) (p : Point) (t : Tick) :
    first (shift v ω) p t ↔ first ω (offset v p) (tickShift v t) := by
  refine and_congr (offset_available ..) ?_
  apply (tickShift v).forall_congr
  intro u
  rw [offset_available]
  exact imp_congr_right fun _ => (order_shift ..).symm

theorem offset_jump (v : Site) (p : Point) (t : Tick) :
    offset v (jump p t) = jump (offset v p) (tickShift v t) := by
  change (Equiv.swap t.1.1 (tip t.1) p.1+v,p.2.1,some (tickShift v t)) =
    (Equiv.swap (t.1.1+v) (tip (edgeShift v t.1)) (p.1+v),p.2.1,some (tickShift v t))
  rw [shift_tip]
  simp only [Equiv.swap_apply_def,add_left_inj]
  split_ifs <;> rfl

theorem offset_hop (s : ℝ) (v : Site) (ω : Sample) (p q : Point) :
    Hop s (shift v ω) p q ↔ Hop s ω (offset v p) (offset v q) := by
  refine and_congr Iff.rfl (or_congr (and_congr (not_congr ?_) ?_) ?_)
  · exact (tickShift v).exists_congr (offset_available v ω p)
  · exact (offset v).injective.eq_iff.symm
  apply (tickShift v).exists_congr
  intro t
  rw [offset_first,← offset_jump,(offset v).injective.eq_iff]

theorem offset_landing (v x : Site) (d : Dir) (k : Index) :
    offset v (landing x d k) = landing (x+v) d k := by
  have h : edgeShift v (leg x d) = leg (x+v) d := by
    change ((if d.1 then x else x - step d.2) + v,d.2) =
      (if d.1 then x + v else x + v - step d.2,d.2)
    split
    · rfl
    rw [sub_add_eq_add_sub]
  change (move x d+v,k.1,some (edgeShift v (leg x d),k.2)) = _
  rw [h]
  unfold landing move
  split
  · rw [add_right_comm]
  rw [sub_add_eq_add_sub]

theorem offset_beyond (s : ℝ) (v : Site) (ω : Sample) (x : Site) (d : Dir) (a b : Point) :
    Beyond s (shift v ω) d (coord d x) a b ↔
      Beyond s ω d (coord d (x+v)) (offset v a) (offset v b) := by
  refine equiv_path (offset v) (fun p q => and_congr (offset_hop ..) ?_) a b
  change coord d x < coord d q.1 ↔ coord d (x+v) < coord d (q.1+v)
  simp [coord_add]

theorem offset_through (s : ℝ) (v : Site) (ω : Sample) (x : Site) (d : Dir) (n : ℕ) (k : Index) :
    Through s (shift v ω) x d n k ↔ Through s ω (x+v) d n k := by
  have hh : edgeShift v (leg x d) = leg (x+v) d := by
    change ((if d.1 then x else x - step d.2) + v,d.2) =
      (if d.1 then x + v else x + v - step d.2,d.2)
    split
    · rfl
    rw [sub_add_eq_add_sub]
  refine and_congr ?_ ((offset v).exists_congr fun y => ?_)
  · simp only [Active,shift,pull,hh]
  rw [offset_beyond,offset_landing]
  apply and_congr Iff.rfl
  change coord d x + n ≤ coord d y.1 ↔ coord d (x+v) + n ≤ coord d (y.1+v)
  rw [coord_add,coord_add]
  omega

end Trace
end Toth
