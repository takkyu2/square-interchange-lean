module

public import Toth.Fits

/-! Use only a single idle internal position to exchange two routes, irrespective of the number of boundary events. -/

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


def Quiet (g : E → S × S) (f : J → Equiv.Perm S) (w : J → List E)
    (L : List J) (U : Finset S) (b : S) :=
  b ∉ U ∧ ∀ i ∈ L, f i b = b ∧ runWord g (w i) b = b

omit [Finite S] in
theorem Quiet.fixed (h : Quiet g f w L U b) (l : A ⊆ L) : chain g f w A b = b := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    obtain ⟨u,v⟩ := h.2 i (l (.head _))
    rw [chain,Equiv.trans_apply,u,Equiv.trans_apply,v,ih (fun _ m => l (.tail _ m))]

omit [Finite S] in
theorem Quiet.hinge (h : Quiet g f w L U b) (l : A ⊆ L) (a : i ∈ L) :
    lead g f w A i b = b := by
  rw [lead,Equiv.trans_apply,h.fixed l,(h.2 i a).1]

omit [Finite S] in
theorem Quiet.insert (h : Quiet g f w L U t) (u v : List E)
    (a : runWord g u t = t) (b : runWord g v t = t) (i j : J) :
    Quiet g f (fun k => patch i j u v k ++ w k) L U t := by
  refine ⟨h.1,fun k e => ⟨(h.2 k e).1,?_⟩⟩
  change runWord g (patch i j u v k ++ w k) t = t
  rw [patch,run_append,run_append]
  split_ifs <;> simp only [Equiv.trans_apply,a,b,show runWord g [] t = t from rfl,(h.2 k e).2]

omit [Finite S] in
theorem stays_away {p : Equiv.Perm S} (u : p t = t) (h : t ∉ U) (a : x ∈ U) :
    t ≠ p x := fun m => h (p.injective (u.trans m) ▸ a)

theorem idle_change {p q : Equiv.Perm S} {u v : List E}
    (n : Network g U d) (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (m : routes g U p q z u v)
    (a : both g p q u v x ∉ U) (c : p y ∉ U)
    (hb : b ∉ U) (pb : p b = b) (qb : q b = b)
    (ub : runWord g u b = b) (vb : runWord g v b = b) :
    ∃ r s, r.length + s.length ≤ 4*d ∧ routes g U p q (z ∘ Equiv.swap x y) (r ++ u) (s ++ v) ∧
      ∀ t, t ≠ b → t ∉ U → p t = t → q t = t → runWord g u t = t → runWord g v t = t →
        runWord g r t = t ∧ runWord g s t = t := by
  let l := (runWord g u).trans p
  let k := (runWord g v).trans q
  have e : l b = b := by simp [l,ub,pb]
  have yb : k (l b) = b := by simp [e,k,vb,qb]
  have j : l y ∉ U := by simpa only [l,Equiv.trans_apply,n.still _ hy]
  have ca : Carrier (l.trans k) U x y b :=
    ⟨hx,hy,ne,a,hb,by rw [Equiv.trans_apply,yb];exact hb,
     (stays_away (p := l.trans k) yb hb hx).symm⟩
  obtain ⟨r,hr,er⟩ := (n.connected.swap a hb).word
  obtain ⟨s,hs,es⟩ := (n.connected.swap j hb).word
  refine ⟨r,s,by omega,?_,?_⟩
  · intro t ht
    have eq := sections l k ca ht
    dsimp only [splice] at eq
    rw [yb,e,Equiv.swap_self,Equiv.refl_trans] at eq
    unfold both
    rw [run_append,run_append,er,es]
    exact eq.trans (m _ (swap_mem hx hy ht))
  intro t tb tu pt qt ut vt
  have lt : l t = t := by simp [l,ut,pt]
  have jt : both g p q u v t = t := by simp [both,ut,vt,pt,qt]
  rw [er,es]
  exact ⟨Equiv.swap_apply_of_ne_of_ne (stays_away jt tu hx) tb,
    Equiv.swap_apply_of_ne_of_ne (stays_away lt tu hy) tb⟩

def More (g : E → S × S) (f : J → Equiv.Perm S)
    (L : List J) (U : Finset S) (z : S → S) (w : J → List E) (b x y : S) (i j : J) (d : ℕ) :=
  ∃ u v : List E, u.length + v.length ≤ 4*d ∧
    agreement g f L U (z ∘ Equiv.swap x y) (fun k => patch i j u v k ++ w k) ∧
    ∀ t, Quiet g f w L U t → t ≠ b → Quiet g f (fun k => patch i j u v k ++ w k) L U t

omit [Finite S] in
theorem add_patch (e : i ≠ j) (u v : List E) :
    (fun k => patch i j u v k ++ w k) =
      Function.update (Function.update w i (u ++ w i)) j (v ++ w j) := by
  funext k
  by_cases d : k = i
  · simp [d,patch,e]
  by_cases m : k = j
  · simp [m,patch,e.symm]
  simp [patch,m,d]

theorem more_ordered (h : Pulses U f L) (n : Network g U d)
    (o : Order A i B j C) (hx : Triggers U f x i) (hy : Triggers U f y j)
    (a : agreement g f (A ++ i :: (B ++ j :: C)) U z w)
    (hb : Quiet g f w (A ++ i :: (B ++ j :: C)) U b) :
    More g f (A ++ i :: (B ++ j :: C)) U z w b x y i j d := by
  obtain ⟨ia,ib,ne,ic,_,jb,_,_⟩ := o.placement
  let p := lead g f w B j
  let q := (chain g f w C).trans (lead g f w A i)
  have r (t : S) (e : Quiet g f w (A ++ i :: (B ++ j :: C)) U t) :
      p t = t ∧ q t = t ∧ runWord g (w i) t = t ∧ runWord g (w j) t = t := by
    refine ⟨e.hinge (by intro u h; simp [h]) (by simp),?_,
      (e.2 _ (by simp)).2,(e.2 _ (by simp)).2⟩
    rw [show q t = lead g f w A i (chain g f w C t) from rfl,
      e.fixed (by intro u h; simp [h])]
    exact e.hinge (by intro u h; simp [h]) (by simp)
  have enter : both g p q (w i) (w j) x ∉ U := by
    change q (runWord g (w j) (p (runWord g (w i) x))) ∉ U
    rw [n.still _ hx.1,
      show p x = x from lead_fixed hx n w (by simp [ib,ne]),n.still _ hx.1,
      show q x = lead g f w A i (chain g f w C x) from rfl,hx.fixed n w ic]
    exact lead_enter hx n w ia
  have xy : x ≠ y := by
    rintro rfl
    exact hx.2.1 (by rw [hy.2.2 i ne];exact hy.1)
  have t := (two_rotate h n w o z (w i) (w j)).mp (by simpa)
  obtain ⟨p₀,q₀,u₀,v₀⟩ := r b hb
  obtain ⟨u,v,l,k,e⟩ := idle_change n hx.1 hy.1 xy t enter
    (lead_enter hy n w jb) hb.1 p₀ q₀ u₀ v₀
  refine ⟨u,v,l,?_,?_⟩
  · rw [add_patch ne]
    exact (two_rotate h n w o _ _ _).mpr k
  intro t ht tb
  obtain ⟨p₁,q₁,u₁,v₁⟩ := r t ht
  have ja := e t tb ht.1 p₁ q₁ u₁ v₁
  exact ht.insert u v ja.1 ja.2 i j


theorem more_same (h : Pulses U f L) (n : Network g U d)
    (o : (A ++ i :: B).Nodup) (hx : Triggers U f x i) (hy : Triggers U f y i)
    (a : agreement g f (A ++ i :: B) U z w) (b : S) :
    More g f (A ++ i :: B) U z w b x y i i d := by
  have lA : i ∉ A := fun m => (List.nodup_append.mp o).2.2 _ m i (by simp) rfl
  have lB := (List.nodup_cons.mp (List.nodup_append.mp o).2.1).1
  let p := (runWord g (w i)).trans ((chain g f w B).trans (lead g f w A i))
  have enter {t : S} (k : Triggers U f t i) : p t ∉ U := by
    change lead g f w A i (chain g f w B (runWord g (w i) t)) ∉ U
    rw [n.still _ k.1,k.fixed n w lB]
    exact lead_enter k n w lA
  have u := enter hx
  have v := enter hy
  obtain ⟨l,hl,e⟩ := (n.connected.swap u v).word
  have t := (chain_rotate h n w o (w i) z).mp (by simpa)
  refine ⟨l,[],by simp;omega,?_,?_⟩
  · have k : (fun j => patch i i l [] j ++ w j) = Function.update w i (l ++ w i) := by
      funext j; by_cases a : j = i <;> simp [Function.update,patch,a]
    rw [k]
    apply (chain_rotate h n w o _ _).mpr
    intro r hr
    rw [run_append,e]
    exact (same_section p u v hr hx.1 hy.1).trans (t _ (swap_mem hx.1 hy.1 hr))
  intro t ht _
  have pt : p t = t := by
    change lead g f w A i (chain g f w B (runWord g (w i) t)) = t
    rw [(ht.2 _ (by simp)).2,
      ht.fixed (by intro u h; simp [h])]
    exact ht.hinge (by intro u h; simp [h]) (by simp)
  refine ht.insert _ _ ?_ rfl _ _
  rw [e]
  exact Equiv.swap_apply_of_ne_of_ne (stays_away pt ht.1 hx.1) (stays_away pt ht.1 hy.1)

theorem more (h : Pulses U f L) (n : Network g U d) (o : L.Nodup)
    (hx : Triggers U f x i) (hy : Triggers U f y j) (mi : i ∈ L) (mj : j ∈ L)
    (a : agreement g f L U z w) (hb : Quiet g f w L U b) :
    More g f L U z w b x y i j d := by
  obtain ⟨A,t,rfl⟩ := List.append_of_mem mi
  simp only [List.mem_append,List.mem_cons] at mj
  rcases mj with m|rfl|m
  · obtain ⟨B,C,rfl⟩ := List.append_of_mem m
    rw [List.append_assoc,List.cons_append] at o a hb ⊢
    obtain ⟨u,v,le,r,e⟩ := more_ordered h n ⟨o⟩ hy hx a hb
    have ne : i ≠ j := fun k => (Order.placement ⟨o⟩).2.2.1 k.symm
    refine ⟨v,u,by omega,?_,?_⟩
    · rwa [Equiv.swap_comm x y,patch_swap ne]
    rw [patch_swap ne]
    exact e
  · exact more_same h n o hx hy a b
  obtain ⟨B,C,rfl⟩ := List.append_of_mem m
  exact more_ordered h n ⟨o⟩ hx hy a hb


end Panel
end Toth
