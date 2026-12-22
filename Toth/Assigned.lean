module

public import Toth.Allocate

/-! Allow a finite family of prescribed entrances and exits indexed independently of the circuit. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Panel

open Real Function

variable {J E S : Type*} [Finite S] {U T : Finset S} {g : E → S × S}
  {f : J → Equiv.Perm S} {L A B C : List J} {d : ℕ} {x y b t : S}
  {i j : J} {z : S → S} {w : J → List E}


theorem indexed {I R : Type*} [Fintype I] [Fintype R]
    (h : Pulses U f L) (n : Network g U d) (o : L.Nodup)
    {p q : I → S} {r : R → S} (m : ∀ i, p i ∈ U) (k : ∀ i, q i ∈ U)
    (a : Injective p) (e : Injective q)
    (u : ∀ t, r t ∉ U ∧ ∀ i ∈ L, f i (r t) = r t)
    (g' : Injective r) (size : Fintype.card I ≤ Fintype.card R) :
    ∃ w : J → List E, lengthOn L w ≤ 4*d*Fintype.card I ∧
      ∀ i, exitAt (chain g f w L) U (p i) = some (q i) := by
  let V := Finset.univ.image p
  let T := Finset.univ.image r
  let l : S → S := Function.extend p q id
  have le (i) : l (p i) = q i := a.extend_apply q id i
  have iv : V.card = Fintype.card I := by rw [Finset.card_image_of_injective _ a,Finset.card_univ]
  have it : T.card = Fintype.card R := by rw [Finset.card_image_of_injective _ g',Finset.card_univ]
  have ex (x) (hx : x ∈ V) : ∃ i, p i = x := by simpa [V] using hx
  have vi : V ⊆ U := by
    intro x hx
    obtain ⟨i,rfl⟩ := ex x hx
    exact m _
  have vo : ∀ x ∈ V, l x ∈ U := by
    intro x hx
    obtain ⟨i,rfl⟩ := ex x hx
    rw [le]
    exact k _
  have li : InjOn l (↑V : Set S) := by
    intro x hx y hy eq
    obtain ⟨i,rfl⟩ := ex x hx
    obtain ⟨j,rfl⟩ := ex y hy
    rw [le,le] at eq
    exact congrArg p (e eq)
  have st : V.card ≤ T.card := by rwa [iv,it]
  obtain ⟨w,b,t⟩ := fill h n o vi vo li (fun x hx => by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact u j) st
  rw [iv] at b
  refine ⟨w,b,fun i => ?_⟩
  rw [t (p i) (Finset.mem_image.mpr ⟨_,Finset.mem_univ i,rfl⟩),le]

end Panel
end Toth
