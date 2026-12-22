module

public import Toth.Ordinary

/-! Interior returns at the cut points. Deleting a cycle confined to the dark region leaves exterior return maps unchanged. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit

namespace Cover


open Excursion Cycles

variable {p q : Site → Site} {x y a b : Site} {V U : Set Site} {W : Finset Site}

theorem hit_injective (hp : Injective p) (ha : a ∈ U) (hb : b ∈ U)
    (e : Arrival (graph p) U a x) (f : Arrival (graph p) U b x) : a = b := by
  obtain ⟨m,rfl,_,h⟩ := iterator.mp e
  obtain ⟨n,t,_,k⟩ := iterator.mp f
  have avoid {m n : ℕ} {a b : Site} (t : p^[n+1] b = p^[m+1] a) (ha : a ∈ U)
      (k : ∀ j < n, p^[j+1] b ∉ U) : n ≤ m := by
    by_contra! g
    have l := t
    conv_lhs at l => rw [show n+1 = (m+1)+(n-m-1+1) by omega,iterate_add_apply]
    exact k _ (by omega) ((hp.iterate _ l).symm ▸ ha)
  obtain rfl := le_antisymm (avoid t ha k) (avoid t.symm hb h)
  exact hp.iterate _ t.symm

def ports (W : Finset Site) (x y : Site) := {z | z ∉ W ∨ z = x ∨ z = y}

def Captive (W : Finset Site) (p : Site → Site) (x y : Site) :=
  Arrival (graph p) (ports W x y) x x

theorem Captive.blocks (h : Captive W p x y) (hx : x ∈ W) (ne : x ≠ y) :
    0 < minimalPeriod p x ∧ loop p x ⊆ W ∧ y ∉ loop p x := by
  obtain ⟨n,e,_,m⟩ := iterator.mp h
  have t : minimalPeriod p x = n+1 :=
    period_iff.mpr ⟨fun j hj g => m j hj (.inr (.inl g)),e⟩
  refine ⟨by omega,?_,?_⟩ <;> rw [loop_eq t]
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|a
    · exact hx
    obtain ⟨j,u,rfl⟩ := mem_middle.mp a
    exact by_contra fun k => m _ u (.inl k)
  intro hz
  rcases Finset.mem_insert.mp hz with rfl|a
  · exact ne rfl
  obtain ⟨j,u,rfl⟩ := mem_middle.mp a
  exact m _ u (.inr (.inr rfl))

theorem swap_hit {z : Site} (h : Arrival (graph p) (ports W x y) a b) (e : Equiv.swap x y z = a) :
    Arrival (graph (switched p x y)) (ports W x y) z b := by
  suffices t : ∀ z, Equiv.swap x y z = a →
      Arrival (graph (switched p x y)) (ports W x y) z b from t z e
  clear e
  induction h with
  | last k u =>
    intro z g
    exact .last (show p (Equiv.swap x y z) = _ by rwa [g]) u
  | @head a b c k u _ ih =>
    intro z g
    exact .head (show p (Equiv.swap x y z) = b by rwa [g]) u
      (ih b (Equiv.swap_apply_of_ne_of_ne (fun v => u (.inr (.inl v)))
        (fun v => u (.inr (.inr v)))))


theorem undo (p : Site → Site) (x y : Site) :
    switched (switched p x y) x y = p := by
  funext z
  simp [switched]

theorem ports_symm (W : Finset Site) (x y : Site) : ports W x y = ports W y x := by
  ext
  simp [ports,or_comm]

theorem Captive.same (h : Captive W p x y) (hp : Injective p)
    (hx : x ∈ W) (ne : x ≠ y) : Same {z | z ∉ W} p (switched p x y) := by
  let A := ports W x y
  let B := A \ {x}
  let q := switched p x y
  have sub : B ⊆ A := fun _ e => e.1
  have ax : x ∈ A := .inr (.inl rfl)
  have first : Arrival (graph q) A y x := swap_hit h (Equiv.swap_apply_right ..)
  have skip (a b) (ea : a ∈ B) (k : Arrival (graph p) A a b) : b ∈ B := by
    refine ⟨k.mem,?_⟩
    rintro (rfl : b = x)
    exact ea.2 (hit_injective hp ea.1 ax k h)
  have step (a b) (ea : a ∈ B) :
      Arrival (graph p) B a b ↔ Arrival (graph q) B a b := by
    rw [refine_iff (H := graph p) sub,refine_iff (H := graph q) sub]
    constructor
    · intro m
      cases m with
      | head k u _ => exact (u (skip _ _ ea k)).elim
      | last k u =>
        by_cases l : a = y
        · subst a
          exact .head first (fun v => v.2 rfl) (.last (swap_hit k (Equiv.swap_apply_left ..)) u)
        exact .last (swap_hit k (Equiv.swap_apply_of_ne_of_ne ea.2 l)) u
    have rev {a b} (g : Arrival (graph q) A a b) {z} (e : Equiv.swap x y z = a) :
        Arrival (graph p) A z b := by
      have k := swap_hit g e
      rw [show switched q x y = p from undo ..] at k
      exact k
    have det : ∀ u v w, graph q u v → graph q u w → v = w :=
      fun _ _ _ f g => Eq.trans (Eq.symm f) g
    intro m
    by_cases l : a = y
    · subst a
      cases m with
      | last k u => exact (u.2 (k.unique first det)).elim
      | head k _ t =>
        rw [k.unique first det] at t
        cases t with
        | head k u _ => exact (u (skip _ _ ea (rev k (Equiv.swap_apply_right ..)))).elim
        | last k u => exact .last (rev k (Equiv.swap_apply_right ..)) u
    have v := Equiv.swap_apply_of_ne_of_ne (show a ≠ x from ea.2) l
    cases m with
    | head k u _ => exact (u (skip _ _ ea (rev k v))).elim
    | last k u => exact .last (rev k v) u
  intro V hv a ha b
  have m : V ⊆ B := fun z hz => ⟨.inl (hv hz),by rintro (rfl : z = x); exact hv hz hx⟩
  exact ⟨fun k => refine_congr m m (fun _ e b => (step _ b e).mp) k (m ha),
    fun k => refine_congr m m (fun _ e b => (step _ b e).mpr) k (m ha)⟩



def Dormant (W : Finset Site) (x y : Site) (p : Site → Site) : Prop :=
  Captive W p x y ∨ Captive W p y x ∨
  Captive W (switched p x y) x y ∨ Captive W (switched p x y) y x

theorem exchange_symm (p : Site → Site) (x y : Site) :
    switched p y x = switched p x y := by rw [switched,Equiv.swap_comm,switched]

theorem Dormant.invisible (h : Dormant W x y p) (hp : Injective p) (hx : x ∈ W) (hy : y ∈ W)
    (ne : x ≠ y) : Same {z | z ∉ W} p (switched p x y) := by
  have hq : Injective (switched p x y) := hp.comp (Equiv.swap x y).injective
  rcases h with h|h|h|h
  · exact h.same hp hx ne
  · rw [← exchange_symm];exact h.same hp hy ne.symm
  · have e := (h.same hq hx ne).symm
    rwa [undo] at e
  have e := (h.same hq hy ne.symm).symm
  rwa [exchange_symm _ x y,undo] at e

theorem Dormant.left (h : Arrival (graph p) (ports W x y) x b) (e : b = x ∨ b = y) :
    Dormant W x y p := by
  rcases e with rfl|rfl
  · exact .inl h
  refine .inr (.inr (.inr ?_))
  rw [Captive,ports_symm]
  exact swap_hit h (Equiv.swap_apply_right ..)

theorem Dormant.right (h : Arrival (graph p) (ports W x y) y b) (e : b = x ∨ b = y) :
    Dormant W x y p := by
  rcases e with rfl|rfl
  · exact .inr (.inr (.inl (swap_hit h (Equiv.swap_apply_left ..))))
  rw [ports_symm] at h
  exact .inr (.inl h)

theorem Captive.not_middle {η : Mask} {n : ℕ} (h : Captive W p x y)
    (hx : x ∈ W) (ne : x ≠ y) (d : η ∈ dark W) (k : Arc p η a n) :
    x ∉ Marks.middle p a n := by
  obtain ⟨t,u,_⟩ := h.blocks hx ne
  intro m
  obtain ⟨j,hj,e⟩ := mem_middle.mp m
  have v : p^[n+1] a ∈ loop p x := by
    refine (mem_loop ..).mpr ⟨t,n-j,?_⟩
    rw [← e,← iterate_add_apply,show n-j+(j+1) = n+1 by omega]
  exact Bool.false_ne_true ((d _ (u v)).symm.trans k.2)


end Cover
end Bands
end Marks
end Toth
