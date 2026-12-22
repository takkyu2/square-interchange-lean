module

public import Toth.ProtectedGaps

/-! Program a swap by prepending two short words to a given schedule. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Panel

open Real Function


variable {J E S : Type*} [Fintype S] {U : Finset S} {g : E → S × S}
  {f : J → Equiv.Perm S} {L A B C : List J} {d : ℕ} {x y : S} {i j : J} {z : S → S}


variable {w : J → List E}

def addRow (w : J → List E) (i : J) (u : List E) := update w i (u ++ w i)

theorem addRow_nil (w : J → List E) (i : J) : addRow w i [] = w := by simp [addRow]

theorem addRows (h : i ≠ j) (w : J → List E) (u v : List E) :
    addRow (addRow w i u) j v = update (update w i (u ++ w i)) j (v ++ w j) := by
  simp [addRow,h.symm]

theorem commute (h : i ≠ j) (w : J → List E) (u v : List E) :
    addRow (addRow w i u) j v = addRow (addRow w j v) i u := by
  rw [addRows h,addRows h.symm]
  funext a
  by_cases g : a = i
  · simp [g,h]
  by_cases k : a = j <;> simp [g,k,h.symm]

def Augments (g : E → S × S) (f : J → Equiv.Perm S) (L : List J)
    (U : Finset S) (z : S → S) (x y : S) (i j : J) (d : ℕ) (w : J → List E) : Prop :=
  ∃ u v, u.length + v.length ≤ 6*d ∧
    agreement g f L U (z ∘ Equiv.swap x y) (addRow (addRow w i u) j v)

theorem augment_two (h : Pulses U f L) (n : Network g U d)
    (o : Order A i B j C) (hx : Triggers U f x i) (hy : Triggers U f y j)
    (size : 2 * U.card + 1 < Fintype.card S)
    (k : agreement g f (A ++ i :: (B ++ j :: C)) U z w) :
    Augments g f (A ++ i :: (B ++ j :: C)) U z x y i j d w := by
  have ne := o.placement.2.2.1
  have t := (two_rotate h n w o z (w i) (w j)).mp (by simp [k])
  obtain ⟨u,v,hu,hv,a⟩ := (sections_of_order h n w o hx hy size).change n _ _ _ t
  refine ⟨u,v,by omega,?_⟩
  rw [addRows ne]
  exact (two_rotate h n w o _ _ _).mpr a

theorem augment_same (h : Pulses U f L) (n : Network g U d)
    (o : (A ++ i :: B).Nodup) (hx : Triggers U f x i) (hy : Triggers U f y i)
    (k : agreement g f (A ++ i :: B) U z w) :
    Augments g f (A ++ i :: B) U z x y i i d w := by
  have lA : i ∉ A := fun m => (List.nodup_append.mp o).2.2 _ m i (by simp) rfl
  have lB := (List.nodup_cons.mp (List.nodup_append.mp o).2.1).1
  let p := (runWord g (w i)).trans ((chain g f w B).trans (lead g f w A i))
  have enter {t : S} (a : Triggers U f t i) : p t ∉ U := by
    simp only [p,Equiv.trans_apply,n.still _ a.1,a.fixed n w lB]
    exact lead_enter a n w lA
  have a := enter hx
  have b := enter hy
  obtain ⟨l,hl,e⟩ := (n.connected.swap a b).word
  have t := (chain_rotate h n w o (w i) z).mp (by simpa using k)
  refine ⟨l,[],by simp;omega,?_⟩
  rw [addRow_nil,addRow]
  apply (chain_rotate h n w o _ _).mpr
  intro r hr
  rw [run_append,e]
  exact (same_section p a b hr hx.1 hy.1).trans (t _ (swap_mem hx.1 hy.1 hr))

theorem augment (h : Pulses U f L) (n : Network g U d)
    (o : L.Nodup) (hx : Triggers U f x i) (hy : Triggers U f y j)
    (mi : i ∈ L) (mj : j ∈ L) (size : 2 * U.card + 1 < Fintype.card S)
    (k : agreement g f L U z w) : Augments g f L U z x y i j d w := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mi
  simp only [List.mem_append,List.mem_cons] at mj
  rcases mj with m|rfl|m
  · obtain ⟨v,w,rfl⟩ := List.append_of_mem m
    rw [List.append_assoc,List.cons_append] at o k ⊢
    obtain ⟨u,v,le,r⟩ := augment_two h n ⟨o⟩ hy hx size k
    exact ⟨v,u,by omega,by rw [Equiv.swap_comm x y,commute (show i ≠ j from
      fun e => (Order.placement ⟨o⟩).2.2.1 e.symm)];exact r⟩
  · exact augment_same h n o hx hy k
  obtain ⟨v,w,rfl⟩ := List.append_of_mem m
  exact augment_two h n ⟨o⟩ hx hy size k

end Panel
end Toth
