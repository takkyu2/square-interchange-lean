module

public import Toth.Sheet

/-! A time-ordered list of pulses followed by internal words. A cut may move several ports at once. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Panel

open Real Function

variable {J E S : Type*} {U : Finset S} {g : E → S × S}
  {f : J → Equiv.Perm S} {L A B C : List J} {d : ℕ} {x y : S} {i j : J}

def chain (g : E → S × S) (f : J → Equiv.Perm S) (w : J → List E) :
    List J → Equiv.Perm S
  | [] => Equiv.refl S
  | i :: L => (f i).trans ((runWord g (w i)).trans (chain g f w L))

theorem chain_add (g : E → S × S) (f : J → Equiv.Perm S) (w : J → List E) (A B : List J) :
    chain g f w (A ++ B) = (chain g f w A).trans (chain g f w B) := by
  induction A with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,chain,ih,chain]; rfl

theorem chain_put (g : E → S × S) (f : J → Equiv.Perm S) (w : J → List E)
    (h : i ∉ L) (u : List E) :
    chain g f (Function.update w i u) L = chain g f w L := by
  induction L with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [chain,chain,Function.update_of_ne (Ne.symm h.1),ih h.2]

def Triggers (U : Finset S) (f : J → Equiv.Perm S) (x : S) (i : J) : Prop :=
  x ∈ U ∧ f i x ∉ U ∧ ∀ j, j ≠ i → f j x = x

def Pulses (U : Finset S) (f : J → Equiv.Perm S) (L : List J) : Prop :=
  ∀ x ∈ U, ∃ i ∈ L, Triggers U f x i

theorem Triggers.fixed (h : Triggers U f x i) (n : Network g U d)
    (w : J → List E) (l : i ∉ L) : chain g f w L x = x := by
  induction L with
  | nil => rfl
  | cons j m ih =>
    simp only [List.mem_cons,not_or] at l
    rw [chain,Equiv.trans_apply,h.2.2 j (Ne.symm l.1),Equiv.trans_apply,n.still _ h.1,ih l.2]

theorem Pulses.sep (h : Pulses U f L) (n : Network g U d) (w : J → List E)
    (e : (A ++ B).Nodup) : Split (chain g f w A) (chain g f w B) U := by
  intro x hx
  obtain ⟨i,_,u⟩ := h _ hx
  by_cases b : i ∈ A
  · exact .inr (u.fixed n w (fun k => (List.nodup_append.mp e).2.2 i b i k rfl))
  exact .inl (u.fixed n w b)

def lead (g : E → S × S) (f : J → Equiv.Perm S) (w : J → List E) (A : List J) (i : J) :=
  (chain g f w A).trans (f i)

theorem lead_fixed (h : Triggers U f x j) (n : Network g U d) (w : J → List E)
    (l : j ∉ A ++ [i]) : lead g f w A i x = x := by
  simp only [List.mem_append,List.mem_singleton,not_or] at l
  rw [lead,Equiv.trans_apply,h.fixed n w l.1,h.2.2 _ (Ne.symm l.2)]

theorem lead_enter (h : Triggers U f x i) (n : Network g U d) (w : J → List E)
    (l : i ∉ A) : lead g f w A i x ∉ U := by
  rw [lead,Equiv.trans_apply,h.fixed n w l]
  exact h.2.1

def agreement (g : E → S × S) (f : J → Equiv.Perm S) (L : List J)
    (U : Finset S) (z : S → S) (w : J → List E) := serves U z (chain g f w L)

theorem chain_rotate [Finite S] (h : Pulses U f L) (n : Network g U d) (w : J → List E)
    (e : (A ++ i :: B).Nodup) (u : List E) (z : S → S) :
    agreement g f (A ++ i :: B) U z (Function.update w i u) ↔
      serves U z ((runWord g u).trans ((chain g f w B).trans (lead g f w A i))) := by
  have ei : i ∉ A := fun m => (List.nodup_append.mp e).2.2 i m i (by simp) rfl
  have eb := (List.nodup_cons.mp (List.nodup_append.mp e).2.1).1
  have s : Split (lead g f w A i) ((runWord g u).trans (chain g f w B)) U := by
    intro x hx
    obtain ⟨j,_,k⟩ := h x hx
    by_cases v : j ∈ B
    · refine .inl (lead_fixed k n w ?_)
      simp only [List.mem_append,List.mem_singleton,not_or]
      exact ⟨fun t => (List.nodup_append.mp e).2.2 j t j (by simp [v]) rfl,
        fun t => eb (t ▸ v)⟩
    right
    rw [Equiv.trans_apply,n.still _ hx,k.fixed n w v]
  unfold agreement
  rw [chain_add,chain,chain_put _ _ _ ei,chain_put _ _ _ eb,Function.update_self]
  exact forall_congr' fun x => forall_congr' fun ht =>
    iff_of_eq (congrArg (· = some (z x)) (s.rotate ht))


structure Order (A : List J) (i : J) (B : List J) (j : J) (C : List J) : Prop where
  good : (A ++ i :: (B ++ j :: C)).Nodup

theorem Order.placement (h : Order A i B j C) :
    i ∉ A ∧ i ∉ B ∧ i ≠ j ∧ i ∉ C ∧ j ∉ A ∧ j ∉ B ∧ j ∉ C ∧
      ∀ k ∈ B, k ∉ A ∧ k ∉ C := by
  obtain ⟨_,z,w⟩ := List.nodup_append.mp h.good
  obtain ⟨v,l⟩ := List.nodup_cons.mp z
  obtain ⟨_,a,b⟩ := List.nodup_append.mp l
  simp only [List.mem_append,List.mem_cons,not_or] at v
  exact ⟨fun e => w i e i (by simp) rfl,v.1,v.2.1,v.2.2,
    fun e => w j e j (by simp) rfl,fun e => b j e j (by simp) rfl,
    (List.nodup_cons.mp a).1,fun k hk =>
      ⟨fun e => w k e k (by simp [hk]) rfl,fun e => b k hk k (by simp [e]) rfl⟩⟩

theorem two_rotate [Finite S] (h : Pulses U f L) (n : Network g U d)
    (w : J → List E) (e : Order A i B j C) (z : S → S) (u v : List E) :
    agreement g f (A ++ i :: (B ++ j :: C)) U z
      (Function.update (Function.update w i u) j v) ↔
    routes g U (lead g f w B j) ((chain g f w C).trans (lead g f w A i)) z u v := by
  obtain ⟨_,_,ne,_,ja,jb,jc,_⟩ := e.placement
  rw [Function.update_comm ne,chain_rotate h n _ e.good,chain_add,chain,
    chain_put _ _ _ jb,chain_put _ _ _ jc,Function.update_self,lead,chain_put _ _ _ ja]
  rfl

theorem sections_of_order [Fintype S] (h : Pulses U f L) (n : Network g U d)
    (w : J → List E) (o : Order A i B j C) (hx : Triggers U f x i) (hy : Triggers U f y j)
    (size : 2 * U.card + 1 < Fintype.card S) :
    Sections U (lead g f w B j) ((chain g f w C).trans (lead g f w A i)) x y := by
  obtain ⟨ia,ib,k,ic,ja,jb,jc,v⟩ := o.placement
  refine ⟨size,?_,hx.1,hy.1,?_,lead_fixed hx n w (by simp [ib,k]),?_,lead_enter hy n w jb⟩
  · intro t ht
    obtain ⟨u,_,l⟩ := h _ ht
    by_cases e : u ∈ B ++ [j]
    · have a : u ∉ A ++ [i] ∧ u ∉ C := by
        simp only [List.mem_append,List.mem_singleton] at e
        rcases e with e|rfl
        · exact ⟨by simp [(v _ e).1,show u ≠ i from fun q => ib (q ▸ e)],(v _ e).2⟩
        exact ⟨by simp [ja,Ne.symm k],jc⟩
      right
      rw [Equiv.trans_apply,l.fixed n w a.2,lead_fixed l n w a.1]
    exact .inl (lead_fixed l n w e)
  · rintro rfl
    exact hx.2.1 (by rw [hy.2.2 i k];exact hy.1)
  rw [Equiv.trans_apply,hx.fixed n w ic]
  exact lead_enter hx n w ia



variable [Fintype J] [Fintype S] [Fintype E] {r : J → ℝ} {K : ℝ≥0∞}

def Within (E S : Type*) [Fintype E] [Fintype S] (r : ℝ) (d : ℕ) (K : ℝ≥0∞) :=
  0 < r ∧ ∃ N, Adequate (Fintype.card E) (2*d*Fintype.card S) r N ∧
    fee r N (4*d) ≤ K ∧ fee r N (2*d) ≤ K

theorem ordered_switch (h : Pulses U f L) (n : Network g U d)
    (o : Order A i B j C) (hx : Triggers U f x i) (hy : Triggers U f y j)
    (size : 2 * U.card + 1 < Fintype.card S)
    (ti : Within E S (r i) d K) (tj : Within E S (r j) d K) (z : S → S) :
    series r (agreement g f (A ++ i :: (B ++ j :: C)) U z) ≤ K^2 *
      series r (agreement g f (A ++ i :: (B ++ j :: C)) U (z ∘ Equiv.swap x y)) := by
  apply compare_two o.placement.2.2.1
  intro w
  have e (z : S → S) : (fun u v => agreement g f (A ++ i :: (B ++ j :: C)) U z
      (Function.update (Function.update w i u) j v)) =
      routes g U (lead g f w B j) ((chain g f w C).trans (lead g f w A i)) z :=
    funext fun u => funext fun v => propext (two_rotate h n w o z u v)
  rw [e,e]
  obtain ⟨a,N,hn,l,_⟩ := ti
  obtain ⟨b,M,hm,_,m⟩ := tj
  apply ((sections_of_order h n w o hx hy size).compare n a b hn hm z).trans
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul' l m) bot_le

theorem round_switch (h : Pulses U f L) (n : Network g U d)
    (o : (A ++ i :: B).Nodup) (hx : Triggers U f x i) (hy : Triggers U f y i)
    (ti : Within E S (r i) d K) (hk : 1 ≤ K) (z : S → S) :
    series r (agreement g f (A ++ i :: B) U z) ≤ K^2 *
      series r (agreement g f (A ++ i :: B) U (z ∘ Equiv.swap x y)) := by
  apply compare_one i
  intro w
  have e (z : S → S) : (fun u => agreement g f (A ++ i :: B) U z (Function.update w i u)) =
      fun u => serves U z ((runWord g u).trans ((chain g f w B).trans (lead g f w A i))) :=
    funext fun u => propext (chain_rotate h n w o u z)
  rw [e,e]
  obtain ⟨a,N,hn,_,l⟩ := ti
  have lA : i ∉ A := fun m => (List.nodup_append.mp o).2.2 _ m i (by simp) rfl
  have lB := (List.nodup_cons.mp (List.nodup_append.mp o).2.1).1
  have enter {t : S} (k : Triggers U f t i) : ((chain g f w B).trans (lead g f w A i)) t ∉ U := by
    rw [Equiv.trans_apply,k.fixed n w lB]
    exact lead_enter k n w lA
  apply (simultaneous_compare n hx.1 hy.1 (enter hx) (enter hy) a hn z).trans
  exact mul_le_mul_of_nonneg_right (l.trans (le_self_pow₀ hk (by decide))) bot_le

theorem agenda_switch (h : Pulses U f L) (n : Network g U d)
    (o : L.Nodup) (hx : Triggers U f x i) (hy : Triggers U f y j)
    (mi : i ∈ L) (mj : j ∈ L) (size : 2 * U.card + 1 < Fintype.card S)
    (ti : Within E S (r i) d K) (tj : Within E S (r j) d K)
    (hk : 1 ≤ K) (z : S → S) :
    series r (agreement g f L U z) ≤ K^2 *
      series r (agreement g f L U (z ∘ Equiv.swap x y)) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mi
  simp only [List.mem_append,List.mem_cons] at mj
  rcases mj with m|rfl|m
  · obtain ⟨v,w,rfl⟩ := List.append_of_mem m
    rw [List.append_assoc,List.cons_append] at o ⊢
    rw [Equiv.swap_comm x y]
    exact ordered_switch h n ⟨o⟩ hy hx size tj ti z
  · exact round_switch h n o hx hy ti hk z
  obtain ⟨v,w,rfl⟩ := List.append_of_mem m
  exact ordered_switch h n ⟨o⟩ hx hy size ti tj z


end Panel
end Toth
