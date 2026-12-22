module

public import Toth.Reserve

/-! Realize an injective list of required connections. The program length only counts the prescribed connections. -/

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


variable {V : Finset S} {a : S → S}

def lengthOn (L : List J) (w : J → List E) :=
  ∑ i ∈ L.toFinset, (w i).length

theorem lengthOn_prefix (L : List J) (w : J → List E) (i j : J) (u v : List E) :
    lengthOn L (fun k => patch i j u v k ++ w k) ≤ u.length + v.length + lengthOn L w := by
  simp only [lengthOn,List.length_append,patch,Finset.sum_add_distrib]
  refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _
  · simp [apply_ite List.length,Finset.sum_ite_eq']; split <;> simp
  simp [apply_ite List.length,Finset.sum_ite_eq']; split <;> simp

omit [Finite S] in
theorem lengthOn_blank (L : List J) :
    lengthOn L (blank J E) = 0 := by simp [lengthOn,blank]

theorem serves_all (L : List J) (g : E → S × S) (f : J → Equiv.Perm S)
    (w : J → List E) (U : Finset S) :
    ∃ z, agreement g f L U z w ∧ ∀ y ∈ U, ∃ x ∈ U, z x = y := by
  let P := chain g f w L
  let pu := induced P U
  let z (x) := if h : x ∈ (↑U : Set S) then (pu ⟨x,h⟩).val else x
  refine ⟨z,?_,?_⟩
  · intro t l
    rw [show z t = (pu ⟨t,l⟩).val from dite_eq_left (show t ∈ (↑U : Set S) from l)]
    exact port_exit P U ⟨t,l⟩
  intro y l
  let x := pu.symm ⟨y,l⟩
  refine ⟨x,x.property,?_⟩
  rw [show z x = (pu x).val from dite_eq_left x.property]
  simp [x]

def Assigns (g : E → S × S) (f : J → Equiv.Perm S) (w : J → List E) (L : List J)
    (U V : Finset S) (a : S → S) :=
  ∀ x ∈ V, exitAt (chain g f w L) U x = some (a x)

theorem meet_one (h : Pulses U f L) (n : Network g U d) (o : L.Nodup)
    (hx : x ∈ U) (e : a x ∈ U) (fresh : x ∉ V) (inside : V ⊆ U)
    (no : ∀ t ∈ V, a t ≠ a x) (r : Assigns g f w L U V a)
    (u : Quiet g f w L U b) :
    ∃ w' : J → List E, lengthOn L w' ≤ 4*d + lengthOn L w ∧
      Assigns g f w' L U (insert x V) a ∧
      ∀ t, Quiet g f w L U t → t ≠ b → Quiet g f w' L U t := by
  obtain ⟨z,k,s⟩ := serves_all L g f w U
  obtain ⟨y,hy,eq⟩ := s _ e
  obtain ⟨i,mi,hi⟩ := h _ hx
  obtain ⟨j,mj,hj⟩ := h _ hy
  obtain ⟨l,p,c,g',t⟩ := more h n o hi hj mi mj k u
  refine ⟨_,(lengthOn_prefix ..).trans (Nat.add_le_add_right c _),?_,t⟩
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl|m
  · simpa [eq] using g' l hx
  have zl := Option.some.inj ((k l (inside m)).symm.trans (r l m))
  have lx : l ≠ x := fun h => fresh (h ▸ m)
  have ly : l ≠ y := fun f => no _ m (zl.symm.trans ((congrArg z f).trans eq))
  rw [g' _ (inside m),comp_apply,Equiv.swap_apply_of_ne_of_ne lx ly,zl]

theorem reserve_fill (h : Pulses U f L) (n : Network g U d) (o : L.Nodup)
    (inside : V ⊆ U) (exits : ∀ x ∈ V, a x ∈ U) (inj : InjOn a (↑V : Set S))
    (u : ∀ t ∈ T, Quiet g f w L U t) (size : V.card ≤ T.card) :
    ∃ w' : J → List E, lengthOn L w' ≤ 4*d*V.card + lengthOn L w ∧
      Assigns g f w' L U V a ∧ ∃ W ⊆ T, T.card ≤ W.card + V.card ∧
        ∀ t ∈ W, Quiet g f w' L U t := by
  induction V using Finset.induction with
  | empty => exact ⟨w,by simp,by simp [Assigns],T,Finset.Subset.refl _,by simp,u⟩
  | @insert x V fresh ih =>
    have i := Finset.insert_subset_iff.mp inside
    rw [Finset.card_insert_of_notMem fresh] at size ⊢
    obtain ⟨r,c,e,W,t,k,l⟩ := ih i.2 (fun z hz => exits _ (Finset.mem_insert_of_mem hz))
      (inj.mono (by intro t ht;exact Finset.mem_insert_of_mem ht)) (by omega)
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
    have neq (y) (m : y ∈ V) : a y ≠ a x := by
      intro g
      exact fresh ((inj (Finset.mem_insert_of_mem m) (Finset.mem_insert_self ..) g) ▸ m)
    obtain ⟨r',q,f,v⟩ := meet_one h n o i.1 (exits _ (Finset.mem_insert_self ..)) fresh i.2 neq e (l _ hb)
    refine ⟨r',by rw [Nat.mul_succ];omega,f,W.erase b,(Finset.erase_subset ..).trans t,
      by have := Finset.pred_card_le_card_erase (s := W) (a := b);omega,?_⟩
    intro a m
    obtain ⟨ab,i⟩ := Finset.mem_erase.mp m
    exact v _ (l _ i) ab

theorem fill (h : Pulses U f L) (n : Network g U d) (o : L.Nodup)
    (inside : V ⊆ U) (exits : ∀ x ∈ V, a x ∈ U) (inj : InjOn a (↑V : Set S))
    (u : ∀ t ∈ T, t ∉ U ∧ ∀ i ∈ L, f i t = t) (size : V.card ≤ T.card) :
    ∃ w : J → List E, lengthOn L w ≤ 4*d*V.card ∧ Assigns g f w L U V a := by
  obtain ⟨w,l,k,_⟩ := reserve_fill (w := blank J E) h n o inside exits inj
    (fun t m => ⟨(u _ m).1,fun i e => ⟨(u _ m).2 _ e,rfl⟩⟩) size
  rw [lengthOn_blank,Nat.add_zero] at l
  exact ⟨w,l,k⟩


end Panel
end Toth
