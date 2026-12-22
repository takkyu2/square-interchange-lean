module

public import Toth.Program
public import Mathlib.GroupTheory.Perm.Support

/-! A linear number of transpositions suffices to compress any word on the internal graph. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Panel

variable {E S : Type*} {g : E → S × S} {U : Set S}
    {d k : ℕ} {p : Equiv.Perm S} {x y : S} {R : S → S → Prop}

def Allowed (g : E → S × S) (x y : S) : Prop :=
  ∃ e, Equiv.swap (g e).1 (g e).2 = Equiv.swap x y

structure Network (g : E → S × S) (U : Set S) (d : ℕ) : Prop where
  inside : ∀ e, (g e).1 ∉ U ∧ (g e).2 ∉ U
  connected : Connected (Allowed g) U d

def runWord (g : E → S × S) (w : List E) := play (w.map g)

theorem run_append (g : E → S × S) (w v : List E) :
    runWord g (w ++ v) = (runWord g w).trans (runWord g v) := by
  rw [runWord,List.map_append,play_append]; rfl

theorem Network.still (h : Network g U d) (w : List E) (hx : x ∈ U) : runWord g w x = x := by
  induction w with
  | nil => rfl
  | cons i l ih =>
    change runWord g l (Equiv.swap (g i).1 (g i).2 x) = x
    rw [Equiv.swap_apply_of_ne_of_ne (fun f : x = (g i).1 => (h.inside i).1 (f ▸ hx))
      (fun f : x = (g i).2 => (h.inside i).2 (f ▸ hx))]
    exact ih

theorem Builds.word (h : Builds (Allowed g) k p) :
    ∃ w : List E, w.length ≤ k ∧ runWord g w = p := by
  obtain ⟨l,hi,h,rfl⟩ := h
  induction l generalizing k with
  | nil => exact ⟨[],Nat.zero_le _,rfl⟩
  | cons i l ih =>
    obtain ⟨a,e⟩ := h i (by simp)
    obtain ⟨w,b,c⟩ := ih (k := l.length) le_rfl (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨a::w,(Nat.succ_le_succ b).trans hi,?_⟩
    change (Equiv.swap (g a).1 (g a).2).trans (runWord g w) = _
    rw [e,c]; rfl

variable [Fintype S]

theorem Connected.route (h : Connected R U d) (p : Equiv.Perm S)
    (hp : ∀ x ∈ U, p x = x) (k : ℕ) (hk : p.support.card ≤ k) :
    Builds R (2*d*k) p := by
  induction k generalizing p with
  | zero =>
    obtain rfl := Equiv.Perm.support_eq_empty_iff.mp
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk))
    exact .stay ..
  | succ k ih =>
    by_cases e : p.support = ∅
    · obtain rfl := Equiv.Perm.support_eq_empty_iff.mp e
      exact .stay ..
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr e
    have nx := Equiv.Perm.mem_support.mp hx
    have o : x ∉ U := fun hx => nx (hp x hx)
    have no : p x ∉ U := fun t => nx (p.injective (hp (p x) t))
    let t := Equiv.swap x (p x)
    let q : Equiv.Perm S := p.trans t
    have keep (w) (hw : w ∈ U) : q w = w := by
      simp only [q,t,Equiv.trans_apply,hp _ hw]
      exact Equiv.swap_apply_of_ne_of_ne (fun f => o (f ▸ hw)) (fun f => no (f ▸ hw))
    have sub : q.support ⊆ p.support.erase x := by
      intro w hw
      have n := Equiv.Perm.mem_support.mp hw
      have n₁ : w ≠ x := by
        rintro rfl
        exact n (by simp [q,t])
      refine Finset.mem_erase.mpr ⟨n₁,Equiv.Perm.mem_support.mpr ?_⟩
      intro eq
      have n₂ : w ≠ p x := fun f => n₁ (p.injective (eq.trans f))
      exact n (by simp [q,t,eq,Equiv.swap_apply_of_ne_of_ne n₁ n₂])
    have bound := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem hx] at bound
    have z := ih q keep (by omega)
    have b := z.trans (h.swap o no)
    have eq : q.trans (Equiv.swap x (p x)) = p := by ext w; simp [q,t]
    rw [eq] at b
    rwa [Nat.mul_succ]

theorem Network.compress (h : Network g U d) (w : List E) :
    ∃ v : List E, v.length ≤ 2*d*Fintype.card S ∧ runWord g v = runWord g w :=
  (h.connected.route _ (fun _ hx => h.still w hx) _ (Finset.card_le_univ _)).word

end Panel
end Toth
