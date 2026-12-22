module

public import Toth.Named
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! One named insertion in an arbitrary slot. Specifying its edge suffices for inversion, even when its position was chosen adaptively. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots
namespace Cuts

open Real Function

namespace Named


variable {J : Type} {F : Finset Edge} {D : J → Set unitInterval}
  {w v v' : Report F J} {j i : J} {e : F} {t : Tick}

def nextName (w : Report F J) (e : F) : Tick := (e.val,w.1 e)

def add (w : Report F J) (e : F) (j : J) (p : ℕ) : Report F J :=
  (update w.1 e (w.1 e + 1),update w.2 j ((w.2 j).insertIdx p (nextName w e)))

structure Adds (w v : Report F J) (e : F) (j : J) : Prop where
  good : Sound w
  op : ∃ p ≤ (w.2 j).length, v = add w e j p

theorem Sound.fresh (h : Sound w) (e : F) (j : J) : nextName w e ∉ w.2 j := by
  intro k
  obtain ⟨f,hf,a⟩ := (h.complete _).mpr ⟨j,k⟩
  obtain rfl : f = e := Subtype.ext hf
  exact (lt_irrefl _ a)

namespace Adds

theorem count (h : Adds w v e j) : v.1 e = w.1 e + 1 := by
  obtain ⟨p,_,rfl⟩ := h.op
  simp [add]

theorem other (h : Adds w v e j) {f : F} (k : f ≠ e) : v.1 f = w.1 f := by
  obtain ⟨p,_,rfl⟩ := h.op
  simp [add,k]

theorem stable (h : Adds w v e j) (k : i ≠ j) : v.2 i = w.2 i := by
  obtain ⟨p,_,rfl⟩ := h.op
  simp [add,k]

theorem len (h : Adds w v e j) : lens v j = lens w j + 1 := by
  obtain ⟨p,k,rfl⟩ := h.op
  simp [lens,add,List.length_insertIdx,k]

theorem active (h : Adds w v e j) :
    live F v.1 t ↔ t = nextName w e ∨ live F w.1 t := by
  constructor
  · rintro ⟨f,hf,k⟩
    by_cases u : f = e
    · subst f
      rw [h.count] at k
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k) with l|l
      · exact .inr ⟨_,hf,l⟩
      exact .inl (Prod.ext hf.symm l)
    rw [h.other u] at k
    exact .inr ⟨_,hf,k⟩
  rintro (rfl|⟨f,hf,k⟩)
  · exact ⟨e,rfl,by rw [h.count];exact Nat.lt_succ_self _⟩
  refine ⟨f,hf,?_⟩
  by_cases u : f = e
  · subst f; rw [h.count];omega
  rwa [h.other u]

theorem mem (h : Adds w v e j) :
    t ∈ v.2 i ↔ i = j ∧ t = nextName w e ∨ t ∈ w.2 i := by
  by_cases g : i = j
  · subst i
    obtain ⟨p,a,rfl⟩ := h.op
    simp [add,List.mem_insertIdx a]
  simp [h.stable g,g]

theorem sound (h : Adds w v e j) : Sound v := by
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases g : i = j
    · subst i
      obtain ⟨p,a,rfl⟩ := h.op
      simp only [add,update_self]
      exact (List.perm_insertIdx _ _ a).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨h.good.fresh _ _,h.good.noDup _⟩)
    rw [h.stable g]
    exact h.good.noDup _
  · intro a b ne
    refine List.disjoint_left.mpr fun t g k => ?_
    rcases h.mem.mp g with ⟨rfl,rfl⟩|g
    · rcases h.mem.mp k with k|k
      · exact ne k.1.symm
      exact h.good.fresh _ _ k
    rcases h.mem.mp k with ⟨rfl,rfl⟩|k
    · exact h.good.fresh _ _ g
    exact List.disjoint_left.mp (h.good.disjoint a b ne) g k
  intro t
  simp only [h.active,h.good.complete,h.mem,exists_or,exists_eq_left]

theorem filter_out {A : Type*} {z : A} {L : List A} (p : ℕ) (g : A → Bool) (a : g z = false) :
    (L.insertIdx p z).filter g = L.filter g := by
  induction L generalizing p with
  | nil => cases p <;> simp [List.insertIdx,a]
  | cons w L ih =>
    cases p with
    | zero => simp [a]
    | succ p => simp [List.filter_cons,ih]

theorem strip (h : Adds w v e j) (i : J) :
    (v.2 i).filter (fun t => decide (t ≠ nextName w e)) = w.2 i := by
  have f (i) : (w.2 i).filter (fun t => decide (t ≠ nextName w e)) = w.2 i :=
    List.filter_eq_self.mpr fun _ k => decide_eq_true (by rintro rfl;exact h.good.fresh _ _ k)
  by_cases g : i = j
  · subst i
    obtain ⟨p,a,rfl⟩ := h.op
    simp only [add,update_self]
    rw [filter_out p _ (by simp),f]
  rw [h.stable g,f]


theorem recover (h : Adds w v e j) (l : Adds v' v e i) : w = v' := by
  have eq : w.1 = v'.1 := by
    funext f
    by_cases he : f = e
    · subst f;exact Nat.succ.inj (h.count.symm.trans l.count)
    exact (h.other he).symm.trans (l.other he)
  refine Prod.ext eq (funext fun k => ?_)
  rw [← h.strip k,← l.strip k,nextName,nextName,eq]


theorem shift {A : Type*} [Fintype A] (a : A) (u v : A → ℝ) (x y : ℝ)
    (eq : ∀ b, b ≠ a → v b = u b) (at_a : u a * x = v a * y) :
    (∏ b, u b) * x = (∏ b, v b) * y := by
  rw [Fintype.prod_eq_mul_prod_compl a u,Fintype.prod_eq_mul_prod_compl a v,
    mul_right_comm,mul_right_comm _ _ y,at_a]
  congr 1
  exact Finset.prod_congr rfl fun _ e => (eq _ (by simpa using e)).symm

theorem factorial (x : ℝ) (n : ℕ) :
    x^n / (n.factorial : ℝ) * x =
      x^(n+1) / ((n+1).factorial : ℝ) * (n+1:ℝ) := by
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem ratio [Fintype J] (h : Adds w v e j) (s : ℝ) (D : J → Set unitInterval) :
    massOf s D w * mass s (D j) =
      massOf s D v * ((w.1 e + 1:ℝ)*(lens w j + 1:ℝ)) := by
  have k := shift e (fun f => (poissonMeasure (rate s)).real {w.1 f})
    (fun f => (poissonMeasure (rate s)).real {v.1 f}) (rate s:ℝ) (w.1 e+1)
    (fun f g => by rw [h.other g]) (by
      rw [h.count,poissonMeasure_real_singleton,poissonMeasure_real_singleton]
      simp only [mul_div_assoc,mul_assoc]
      rw [factorial])
  have m := shift j (fun i => volume.real (D i) ^ lens w i / (lens w i).factorial)
    (fun i => volume.real (D i) ^ lens v i / (lens v i).factorial) (volume.real (D j)) (lens w j+1)
    (fun i g => by simp [lens,h.stable g]) (by rw [h.len];exact factorial ..)
  unfold massOf mass
  rw [mul_mul_mul_comm,mul_mul_mul_comm (∏ f : F, (poissonMeasure (rate s)).real {v.1 f}),k,m]

theorem bound [Fintype J] (h : Adds w v e j) {s B : ℝ} (m : 0 < mass s (D j))
    (le : (w.1 e + 1:ℝ)*(lens w j + 1:ℝ) ≤ B * mass s (D j)) :
    massOf s D w ≤ B * massOf s D v := by
  rw [← mul_le_mul_iff_left₀ m,h.ratio,mul_comm B,mul_assoc]
  apply mul_le_mul_of_nonneg_left le
  unfold massOf
  have nn (a : F) : 0 ≤ (poissonMeasure (rate s)).real {v.1 a} := measureReal_nonneg
  have nv (i) : 0 ≤ volume.real (D i) := measureReal_nonneg
  exact mul_nonneg (Finset.prod_nonneg fun i _ => nn i) (Finset.prod_nonneg fun i _ =>
    div_nonneg (pow_nonneg (nv i) _) (by positivity))

end Adds

end Named
end Cuts
end Slots
end Toth
