module

public import Toth.Prepend
public import Toth.Compress

/-! Comparison of complete routing records at fixed exterior action, for two arbitrary positive gaps. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Panel

open Real Function

variable {S E : Type*} [Fintype S] {U : Finset S} {g : E → S × S} {x y : S}
  {p q : Equiv.Perm S} {d N M : ℕ} {r s : ℝ}

def serves (U : Finset S) (z : S → S) (p : Equiv.Perm S) : Prop :=
  ∀ t ∈ U, exitAt p U t = some (z t)

def both (g : E → S × S) (p q : Equiv.Perm S) (u v : List E) : Equiv.Perm S :=
  ((runWord g u).trans p).trans ((runWord g v).trans q)

def routes (g : E → S × S) (U : Finset S) (p q : Equiv.Perm S)
    (z : S → S) (u v : List E) := serves U z (both g p q u v)

omit [Fintype S] in
theorem swap_mem (h : x ∈ U) (k : y ∈ U) {t : S} (i : t ∈ U) : Equiv.swap x y t ∈ U := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

structure Sections (U : Finset S) (p q : Equiv.Perm S) (x y : S) : Prop where
  cap : 2 * U.card + 1 < Fintype.card S
  sep : Split p q U
  left : x ∈ U
  right : y ∈ U
  ne : x ≠ y
  early : p x = x
  starts : q x ∉ U
  enters : p y ∉ U

theorem Sections.change (h : Sections U p q x y) (n : Network g U d)
    (z : S → S) (u v : List E) (m : routes g U p q z u v) :
    ∃ a b : List E, a.length ≤ 4*d ∧ b.length ≤ 2*d ∧
      routes g U p q (z ∘ Equiv.swap x y) (a ++ u) (b ++ v) := by
  let f := (runWord g u).trans p
  let j := (runWord g v).trans q
  have a (t) (ht : t ∈ U) : f t = p t := by simp [f,n.still u ht]
  have b (t) (ht : t ∈ U) : j t = q t := by simp [j,n.still v ht]
  have hs : Split f j U := by
    intro t ht
    rw [a t ht,b t ht]
    exact h.sep _ ht
  have ha : j (f x) ∉ U := by rw [a _ h.left,h.early,b _ h.left]; exact h.starts
  have hb : f y ∉ U := by rw [a _ h.right]; exact h.enters
  obtain ⟨r,t,hr,ht,w⟩ := exchange U n.connected h.cap hs h.left h.right h.ne ha hb
  obtain ⟨l,hl,rfl⟩ := hr.word
  obtain ⟨k,hk,rfl⟩ := ht.word
  refine ⟨l,k,hl,hk,?_⟩
  intro i hi
  unfold both
  rw [run_append,run_append]
  exact (w _ hi).trans (m _ (swap_mem h.left h.right hi))

theorem Sections.compare [Fintype E] (h : Sections U p q x y) (n : Network g U d)
    (hr : 0 < r) (hs : 0 < s)
    (e : Adequate (Fintype.card E) (2*d*Fintype.card S) r N)
    (e' : Adequate (Fintype.card E) (2*d*Fintype.card S) s M) (z : S → S) :
    pairValue r s (routes g U p q z) ≤ fee r N (4*d) * fee s M (2*d) *
      pairValue r s (routes g U p q (z ∘ Equiv.swap x y)) := by
  apply pair_transfer hr hs e e' _ _ (h.change n z)
  · intro u v b
    obtain ⟨t,ht,c⟩ := n.compress u
    refine ⟨t,?_,ht⟩
    unfold routes both
    rwa [c]
  intro u v t _ b
  obtain ⟨a,ha,c⟩ := n.compress v
  refine ⟨a,?_,ha⟩
  unfold routes both
  rwa [run_append,c,← run_append]

theorem simultaneous_compare [Fintype E] (n : Network g U d)
    (hx : x ∈ U) (hy : y ∈ U) (a : p x ∉ U) (b : p y ∉ U)
    (hr : 0 < r) (e : Adequate (Fintype.card E) (2*d*Fintype.card S) r N) (z : S → S) :
    value r (fun w => serves U z ((runWord g w).trans p)) ≤ fee r N (2*d) *
      value r (fun w => serves U (z ∘ Equiv.swap x y) ((runWord g w).trans p)) := by
  apply transmit hr e
  · intro u c
    obtain ⟨t,ht,d⟩ := n.compress u
    exact ⟨t,by rwa [d],ht⟩
  intro u c
  let f : Equiv.Perm S := (runWord g u).trans p
  have ha : f x ∉ U := by simp [f,n.still u hx,a]
  have hb : f y ∉ U := by simp [f,n.still u hy,b]
  obtain ⟨l,hl,e⟩ := (n.connected.swap ha hb).word
  refine ⟨l,hl,?_⟩
  intro t ht
  rw [run_append,e]
  exact (same_section f ha hb ht hx hy).trans (c _ (swap_mem hx hy ht))

end Panel
end Toth
