module

public import Toth.Agenda

/-! Deterministic programming of a chosen pair of arrivals by two insertions at most. The index type need not be finite. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Panel

open Real Function


variable {J E S : Type*} [Fintype S] {U : Finset S} {g : E → S × S}
  {f : J → Equiv.Perm S} {L A B C : List J} {d : ℕ} {x y : S} {i j : J} {z : S → S}

def patch (i j : J) (u v : List E) (l : J) : List E :=
  (if l = i then u else []) ++ (if l = j then v else [])

theorem patch_swap {u v : List E} (ne : i ≠ j) : patch i j u v = patch j i v u := by
  funext k
  by_cases h : k = i
  · simp [patch,h,ne]
  simp [patch,h]

theorem patch_eq (ne : i ≠ j) (u v : List E) :
    patch i j u v = Function.update (Function.update (fun _ => []) i u) j v := by
  funext k
  by_cases h : k = j
  · simp [patch,h,Ne.symm ne]
  by_cases t : k = i
  · simp [patch,t,ne]
  simp [patch,t,h]

theorem patch_one (i : J) (u : List E) :
    patch i i u [] = Function.update (fun _ => []) i u := by
  funext k
  by_cases h : k = i <;> simp [patch,h]

def blank (J E : Type*) (_ : J) : List E := []

def Fits (g : E → S × S) (f : J → Equiv.Perm S) (L : List J)
    (U : Finset S) (z : S → S) (x y : S) (i j : J) (d : ℕ) : Prop :=
  ∃ u v, u.length + v.length ≤ 6*d ∧ agreement g f L U (z ∘ Equiv.swap x y) (patch i j u v)

theorem blank_two (_ne : i ≠ j) :
    Function.update (Function.update (blank J E) i []) j [] = blank J E := by
  funext k; simp [Function.update,blank]

theorem fits_ordered (h : Pulses U f L) (n : Network g U d)
    (o : Order A i B j C) (hx : Triggers U f x i) (hy : Triggers U f y j)
    (size : 2 * U.card + 1 < Fintype.card S)
    (k : agreement g f (A ++ i :: (B ++ j :: C)) U z (blank J E)) :
    Fits g f (A ++ i :: (B ++ j :: C)) U z x y i j d := by
  have ne := o.placement.2.2.1
  have t := (two_rotate h n (blank J E) o z [] []).mp (by rwa [blank_two ne])
  obtain ⟨u,v,hu,hv,w⟩ := (sections_of_order h n (blank J E) o hx hy size).change n _ _ _ t
  refine ⟨u,v,by omega,?_⟩
  rw [patch_eq ne]
  exact (two_rotate h n (blank J E) o _ u v).mpr (by simpa using w)

theorem fits_same (h : Pulses U f L) (n : Network g U d)
    (o : (A ++ i :: B).Nodup) (hx : Triggers U f x i) (hy : Triggers U f y i)
    (k : agreement g f (A ++ i :: B) U z (blank J E)) :
    Fits g f (A ++ i :: B) U z x y i i d := by
  let w := blank J E
  have lA : i ∉ A := fun m => (List.nodup_append.mp o).2.2 _ m i (by simp) rfl
  have lB := (List.nodup_cons.mp (List.nodup_append.mp o).2.1).1
  let p := (chain g f w B).trans (lead g f w A i)
  have enter {t : S} (k : Triggers U f t i) : p t ∉ U := by
    rw [show p t = lead g f w A i (chain g f w B t) from rfl,k.fixed n w lB]
    exact lead_enter k n w lA
  have a := enter hx
  have b := enter hy
  obtain ⟨l,hl,e⟩ := (n.connected.swap a b).word
  have id : Function.update w i [] = w := by funext j; simp [Function.update,w,blank]
  have t := (chain_rotate h n w o [] z).mp (by rw [id];exact k)
  refine ⟨l,[],by simp;omega,?_⟩
  rw [patch_one]
  apply (chain_rotate h n w o _ _).mpr
  intro r hr
  rw [e]
  exact (same_section p a b hr hx.1 hy.1).trans (t _ (swap_mem hx.1 hy.1 hr))

theorem fits (h : Pulses U f L) (n : Network g U d)
    (o : L.Nodup) (hx : Triggers U f x i) (hy : Triggers U f y j)
    (mi : i ∈ L) (mj : j ∈ L) (size : 2 * U.card + 1 < Fintype.card S)
    (k : agreement g f L U z (blank J E)) : Fits g f L U z x y i j d := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mi
  simp only [List.mem_append,List.mem_cons] at mj
  rcases mj with m|rfl|m
  · obtain ⟨v,w,rfl⟩ := List.append_of_mem m
    rw [List.append_assoc,List.cons_append] at o k ⊢
    obtain ⟨u,v,le,r⟩ := fits_ordered h n ⟨o⟩ hy hx size k
    exact ⟨v,u,by omega,by rw [Equiv.swap_comm x y,patch_swap (show i ≠ j from
      fun e => (Order.placement ⟨o⟩).2.2.1 e.symm)];exact r⟩
  · exact fits_same h n o hx hy k
  obtain ⟨v,w,rfl⟩ := List.append_of_mem m
  exact fits_ordered h n ⟨o⟩ hx hy size k

end Panel
end Toth
