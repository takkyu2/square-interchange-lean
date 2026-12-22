module

public import Toth.Exteriors

/-! Unselected routes keep their entire itineraries through all three exchanges. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Wiring


variable {A B I : Type*} {f g : A → A ⊕ B} {x y z t : A} {cell : A → I} {keep : A → Bool}
  {P : Set A} {d : A → B} {p q : Path A B}

theorem Resolves.ends (r : Resolves f P d) (hx : x ∈ P) (hp : Follows f p)
    (a : inlet p = .inl x) : p.terminal = d x := by
  obtain ⟨v,w,i,l⟩ := r.path x hx
  exact (congrArg Path.terminal (hp.unique w (a.trans i.symm))).trans l

theorem Resolves.disjoint (r : Resolves f P d) (hx : x ∈ P) (hy : y ∈ P) (k : x ≠ y)
    (hp : Follows f p) (hq : Follows f q) (a : inlet p = .inl x) (b : inlet q = .inl y) :
    p.letters.Disjoint q.letters := by
  apply hp.disjoint hq
  rw [r.ends hx hp a,r.ends hy hq b]
  exact fun e => k (r.distinct hx hy e)

theorem Step.rest (h : Step cell keep (.inl x) (.inl y) f g) (r : Resolves f P d)
    (hx : x ∈ P) (hy : y ∈ P) (ht : t ∈ P) (u : x ≠ t) (v : y ≠ t)
    (hp : Follows f p) (a : inlet p = .inl t) : Follows g p := by
  obtain ⟨z,w,⟨m,n,hm,hn,i,j,_,_,_,_,l,e,_⟩,_,s⟩ := h
  exact s.preserve hp
    (List.disjoint_left.mp (r.disjoint hx ht u hm hp i a) (by simp [l]))
    (List.disjoint_left.mp (r.disjoint hy ht v hn hp j a) (by simp [e]))

theorem Three.rest (h : Three cell keep (.inl x) (.inl y) (.inl z) f g) (r : Resolves f P d)
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (ht : t ∈ P)
    (u : x ≠ y) (v : x ≠ z) (a : x ≠ t) (b : y ≠ t) (c : z ≠ t)
    (hp : Follows f p) (e : inlet p = .inl t) : Follows g p := by
  obtain ⟨_,_,h₁,h₂,h₃⟩ := h
  have r₁ := h₁.resolve r hx hz v
  exact h₃.rest (h₂.resolve r₁ hy hx u.symm) hy hz ht b c
    (h₂.rest r₁ hy hx ht b a (h₁.rest r hx hz ht a c hp e) e) e

end Wiring
end Toth
