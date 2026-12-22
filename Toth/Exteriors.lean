module

public import Toth.Sewn

/-! Complete boundary action of a chosen crossing switch or a three-switch relay. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Wiring

variable {A B I : Type*} {f g : A → A ⊕ B} {x y z : A} {cell : A → I} {keep : A → Bool}
  {P : Set A} {d e : A → B}

structure Resolves (f : A → A ⊕ B) (P : Set A) (d : A → B) : Prop where
  distinct : InjOn d P
  path : ∀ x ∈ P, ∃ a : Path A B, Follows f a ∧ inlet a = .inl x ∧ a.terminal = d x

theorem Resolves.eq (h : Resolves f P d) (k : Resolves f P e) (x : A) (a : x ∈ P) :
    d x = e x := by
  obtain ⟨p,u,v,t⟩ := h.path x a
  obtain ⟨q,r,s,l⟩ := k.path x a
  exact t.symm.trans ((congrArg Path.terminal (u.unique r (v.trans s.symm))).trans l)

theorem Resolves.exchanged (r : Resolves f P d) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y)
    {p q p' q' : Path A B} (hp : Follows f p) (hq : Follows f q)
    (a : inlet p = .inl x) (b : inlet q = .inl y)
    (ex : Exchange cell keep p q p' q') :
    ∃ g, Step cell keep (.inl x) (.inl y) f g ∧ Resolves g P (d ∘ Equiv.swap x y) := by
  have dst {t : A} (m : t ∈ P) {v : Path A B} (w : Follows f v)
      (i : inlet v = .inl t) : v.terminal = d t := by
    obtain ⟨v',w',i',k⟩ := r.path t m
    exact (congrArg Path.terminal (w.unique w' (i.trans i'.symm))).trans k
  have dx := dst hx hp a
  have dy := dst hy hq b
  have n : p.terminal ≠ q.terminal := by
    rw [dx,dy]
    exact fun h => hxy (r.distinct hx hy h)
  obtain ⟨g,s,u,v,k⟩ := ex.realize hp hq (hp.pair_nodup hq n)
  rw [a,b] at s
  have m : MapsTo (Equiv.swap x y) P P := by
    intro t ht
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine ⟨g,s,r.distinct.comp (Equiv.swap x y).injective.injOn m,?_⟩
  intro t ht
  by_cases h : t = x
  · subst t
    exact ⟨p',u,ex.inlets.1.trans a,by rw [comp_apply,Equiv.swap_apply_left,ex.exits.1,dy]⟩
  by_cases j : t = y
  · subst t
    exact ⟨q',v,ex.inlets.2.trans b,by rw [comp_apply,Equiv.swap_apply_right,ex.exits.2,dx]⟩
  obtain ⟨z,w,i,l⟩ := r.path t ht
  have pp : p.terminal ≠ z.terminal := by
    rw [dx,l]
    exact fun e => h (r.distinct ht hx e.symm)
  have qq : q.terminal ≠ z.terminal := by
    rw [dy,l]
    exact fun e => j (r.distinct ht hy e.symm)
  refine ⟨z,k z (List.disjoint_left.mpr ?_) w,i,by rw [comp_apply,Equiv.swap_apply_of_ne_of_ne h j,l]⟩
  intro t ht hy
  exact (List.mem_append.mp ht).elim (fun e => List.disjoint_left.mp (hp.disjoint w pp) e hy)
    (fun e => List.disjoint_left.mp (hq.disjoint w qq) e hy)

theorem Step.resolve (h : Step cell keep (.inl x) (.inl y) f g) (r : Resolves f P d)
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    Resolves g P (d ∘ Equiv.swap x y) := by
  have old := h
  obtain ⟨z,t,⟨p,q,hp,hq,a,b,l,u,m,v,el,em,k⟩,_⟩ := h
  have ex : Exchange cell keep p q ⟨l ++ z::v,q.terminal⟩ ⟨m ++ t::u,p.terminal⟩ :=
    ⟨l,z,u,m,t,v,el,em,k,rfl,rfl⟩
  obtain ⟨g',s,f⟩ := r.exchanged hx hy hxy hp hq a b ex
  exact (s.unique old) ▸ f

theorem swap_relay (h : x ≠ y) (k : x ≠ z) (j : y ≠ z) :
    ((d ∘ Equiv.swap x z) ∘ Equiv.swap y x) ∘ Equiv.swap y z = d ∘ Equiv.swap x y := by
  funext t
  by_cases a : t = x
  · simp [a,Equiv.swap_apply_of_ne_of_ne h k,Equiv.swap_apply_of_ne_of_ne h.symm j]
  by_cases b : t = y
  · simp [b,Equiv.swap_apply_of_ne_of_ne j.symm k.symm]
  by_cases c : t = z
  · simp [c,Equiv.swap_apply_of_ne_of_ne k.symm j.symm]
  simp [Equiv.swap_apply_of_ne_of_ne a b,Equiv.swap_apply_of_ne_of_ne b c,
    Equiv.swap_apply_of_ne_of_ne a c,Equiv.swap_apply_of_ne_of_ne b a]

theorem Three.resolve (h : Three cell keep (.inl x) (.inl y) (.inl z) f g) (r : Resolves f P d)
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (u : x ≠ y) (v : x ≠ z) (w : y ≠ z) :
    Resolves g P (d ∘ Equiv.swap x y) := by
  obtain ⟨f₁,f₂,a,b,c⟩ := h
  rw [← swap_relay u v w]
  exact c.resolve (b.resolve (a.resolve r hx hz v) hy hx u.symm) hy hz w

end Wiring

namespace Trace
namespace Room

open Wiring Dial

variable {I : Type*} {c : Site → I} {D : Finset Site} {C : Set Site} {s : ℝ}
  {ω ξ : Sample} {p q r : Point} {keep : Point → Bool}

theorem resolved (s : ℝ) (ω : Sample) (D : Finset Site) (C : Set Site) (c : Site → I) :
    Resolves (routes s ω D C c) {x | port s ω D C x} (dest s ω D C) := by
  refine ⟨dest_inj s ω D C,fun p hp => ?_⟩
  obtain ⟨a,h⟩ := port.start hp c
  exact ⟨a,h.2.1,h.2.2,h.end_eq⟩

def Changed (s : ℝ) (D : Finset Site) (C : Set Site) (p q : Point) (ω ξ : Sample) :=
  ∀ x, port s ω D C x → dest s ξ D C x = dest s ω D C (Equiv.swap p q x)

theorem single_change (e : ∀ x, port s ω D C x ↔ port s ξ D C x)
    (a : port s ω D C p) (b : port s ω D C q) (k : p ≠ q)
    (h : Step (unit c) keep (.inl p) (.inl q) (routes s ω D C c) (routes s ξ D C c)) :
    Changed s D C p q ω ξ := by
  have g := resolved s ξ D C c
  rw [show {x | port s ξ D C x} = {x | port s ω D C x} from Set.ext fun x => (e x).symm] at g
  exact g.eq (h.resolve (resolved _ _ _ _ _) a b k)

theorem three_change (e : ∀ x, port s ω D C x ↔ port s ξ D C x)
    (a : port s ω D C p) (b : port s ω D C q) (d : port s ω D C r)
    (k : p ≠ q) (m : p ≠ r) (n : q ≠ r)
    (h : Three (unit c) keep (.inl p) (.inl q) (.inl r)
      (routes s ω D C c) (routes s ξ D C c)) :
    Changed s D C p q ω ξ := by
  have g := resolved s ξ D C c
  rw [show {x | port s ξ D C x} = {x | port s ω D C x} from Set.ext fun x => (e x).symm] at g
  exact g.eq (h.resolve (resolved _ _ _ _ _) a b d k m n)

end Room
end Trace
end Toth
