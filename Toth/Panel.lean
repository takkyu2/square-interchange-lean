module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Logic.Equiv.Basic

/-! Cutting a finite permutation at a set of ports. Only the first return is observed. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Panel

variable {S : Type*} {f : Equiv.Perm S} {U V : Set S} {x y z : S}

inductive Hit (f : Equiv.Perm S) (U : Set S) : S → S → Prop
  | stop {x : S} : x ∈ U → Hit f U x x
  | next {x y : S} : x ∉ U → Hit f U (f x) y → Hit f U x y

theorem Hit.unique (h : Hit f U x y) (k : Hit f U x z) : y = z := by
  induction h with
  | stop h => cases k with
    | stop => rfl
    | next a => contradiction
  | next h _ ih => cases k with
    | stop => contradiction
    | next _ b => exact ih b

theorem Hit.mem (h : Hit f U x y) : y ∈ U := by
  induction h with
  | stop h => exact h
  | next _ _ ih => exact ih

theorem Hit.exists_of_iterate (n : ℕ) (h : f^[n] x ∈ U) : ∃ y, Hit f U x y := by
  induction n generalizing x with
  | zero => exact ⟨x,.stop h⟩
  | succ n ih =>
    by_cases hx : x ∈ U
    · exact ⟨x,.stop hx⟩
    obtain ⟨y,hy⟩ := ih (x := f x) h
    exact ⟨y,.next hx hy⟩

theorem returns [Finite S] (f : Equiv.Perm S) (hx : x ∈ U) : ∃ y, Hit f U (f x) y := by
  obtain ⟨n,hn,he⟩ := mem_periodicPts.mp (f.injective.mem_periodicPts x)
  cases n with
  | zero => omega
  | succ n =>
    apply Hit.exists_of_iterate n
    change f^[n+1] x = x at he
    exact he.symm ▸ hx

def tint (f : Equiv.Perm S) (U : Set S) (x : S) : Option S :=
  if h : ∃ y, Hit f U x y then some h.choose else none

theorem Hit.tint_eq (h : Hit f U x y) : tint f U x = some y := by
  have e : ∃ v, Hit f U x v := ⟨y,h⟩
  rw [tint,dite_eq_left e,e.choose_spec.unique h]

theorem tint_out (f : Equiv.Perm S) (hx : x ∉ U) : tint f U x = tint f U (f x) := by
  by_cases e : ∃ y, Hit f U (f x) y
  · obtain ⟨y,h⟩ := e
    rw [(Hit.next hx h).tint_eq,h.tint_eq]
  have n : ¬ ∃ y, Hit f U x y := by
    rintro ⟨y,h⟩
    cases h with
    | stop => contradiction
    | next _ h => exact e ⟨_,h⟩
  rw [tint,dite_eq_right n,tint,dite_eq_right e]

def exitAt (f : Equiv.Perm S) (U : Set S) (x : S) := tint f U (f x)

def Paints (f : Equiv.Perm S) (U : Set S) (g : S → Option S) : Prop :=
  (∀ x ∈ U, g x = some x) ∧ (∀ x ∉ U, g x = g (f x))

theorem painted (f : Equiv.Perm S) (U : Set S) : Paints f U (tint f U) :=
  ⟨fun _ hx => (Hit.stop hx).tint_eq,fun _ hx => tint_out f hx⟩

theorem Hit.color {T : Type*} {g : S → T} (h : Hit f U x y)
    (e : ∀ v ∉ U, g v = g (f v)) : g x = g y := by
  induction h with
  | stop => rfl
  | next h _ ih => exact (e _ h).trans ih

theorem Paints.exit_eq [Finite S] {g : S → Option S} (h : Paints f U g) (hx : x ∈ U) :
    exitAt f U x = g (f x) := by
  obtain ⟨y,hy⟩ := returns f hx
  rw [exitAt,hy.tint_eq,hy.color h.2,h.1 y hy.mem]

theorem Hit.back (h : Hit f U (f x) y) (hx : x ∈ U) : Hit f.symm U (f.symm y) x := by
  generalize e : f x = z at h
  have k : Hit f.symm U (f.symm z) x := by rw [← e,f.symm_apply_apply]; exact .stop hx
  clear e
  induction h with
  | stop => exact k
  | next a _ ih =>
    apply ih
    rw [f.symm_apply_apply]
    exact .next a k

theorem exit_inj [Finite S] (f : Equiv.Perm S) (U : Set S) :
    InjOn (exitAt f U) U := by
  intro x hx y hy h
  obtain ⟨u,hu⟩ := returns f hx
  obtain ⟨v,hv⟩ := returns f hy
  change tint f U _ = tint f U _ at h
  rw [hu.tint_eq,hv.tint_eq] at h
  obtain rfl := Option.some.inj h
  exact (hu.back hx).unique (hv.back hy)

def port [Finite S] (f : Equiv.Perm S) (U : Set S) (x : U) : U :=
  ⟨(returns f x.property).choose,(returns f x.property).choose_spec.mem⟩

theorem port_hit [Finite S] (f : Equiv.Perm S) (U : Set S) (x : U) :
    Hit f U (f x) (port f U x) := (returns f x.property).choose_spec

theorem port_exit [Finite S] (f : Equiv.Perm S) (U : Set S) (x : U) :
    exitAt f U x = some (port f U x).val := (port_hit f U x).tint_eq

def induced [Finite S] (f : Equiv.Perm S) (U : Set S) : Equiv.Perm U where
  toFun := port f U
  invFun := port f.symm U
  left_inv x := Subtype.ext ((port_hit f.symm U _).unique ((port_hit f U x).back x.property))
  right_inv x := Subtype.ext ((port_hit f U _).unique ((port_hit f.symm U x).back x.property))


/-- A switch on the port set itself precomposes the first-return map. -/
theorem on_ports [Finite S] (f p : Equiv.Perm S) (hp : ∀ x ∉ U, p x = x)
    (hx : x ∈ U) : exitAt (p.trans f) U x = exitAt f U (p x) := by
  have h : Paints (p.trans f) U (tint f U) := by
    refine ⟨(painted f U).1,fun v hv => ?_⟩
    rw [Equiv.trans_apply,hp v hv,tint_out f hv]
  exact h.exit_eq hx

/-- Contraction at intermediate cuts commutes with first return. -/
theorem contract [Finite S] (f : Equiv.Perm S) (h : U ⊆ V) (x : V) (hx : x.val ∈ U) :
    let W : Set ↥V := Subtype.val ⁻¹' U
    Option.map Subtype.val (exitAt (induced f V) W x) = exitAt f U x.val := by
  intro W
  have e (z : V) (hz : z ∉ W) : tint f U z.val = tint f U ((induced f V) z).val := by
    rw [tint_out f (show z.val ∉ U from hz)]
    exact (port_hit f V z).color fun v hv => tint_out f fun t => hv (h t)
  obtain ⟨y,hy⟩ := returns (induced f V) (show x ∈ W from hx)
  rw [exitAt,hy.tint_eq,Option.map_some,exitAt]
  have eq := (port_hit f V x).color (g := tint f U)
    (fun v hv => tint_out f fun t => hv (h t))
  have hc := hy.color (g := fun t => tint f U t.val) e
  exact ((eq.trans hc).trans ((painted f U).1 y.val hy.mem)).symm

/-- Only the order inside a segment disjoint from the cuts changes by rotation. -/
theorem rotate [Finite S] (f g : Equiv.Perm S) (hg : ∀ x ∈ U, g x = x)
    (hx : x ∈ U) : exitAt (f.trans g) U x = exitAt (g.trans f) U x := by
  have h : Paints (g.trans f) U (tint (f.trans g) U ∘ g) := by
    refine ⟨fun y hy => ?_,fun y hy => ?_⟩
    · rw [comp_apply,hg _ hy,(painted _ _).1 _ hy]
    have ne : g y ∉ U := fun e => hy ((g.injective (hg _ e)) ▸ e)
    exact tint_out (f.trans g) ne
  rw [h.exit_eq hx,comp_apply,Equiv.trans_apply,hg _ hx]
  rfl

end Panel
end Toth
