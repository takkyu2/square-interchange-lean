module

public import Toth.Files

/-! Lifting the finite insertion ratio to arbitrary input restrictions and measurable output requirements. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots
namespace Cuts

open Real Function

namespace Named


variable {s : ℝ} {J : Block s → Type} [∀ i, Fintype (J i)]
  {F : Finset Edge} {D : (i : Block s) → J i → Set unitInterval}
  {B : ℝ} {T : Finset (Block s × F)}

inductive Script (D : (i : Block s) → J i → Set unitInterval) (B : ℝ)
    (T : Finset (Block s × F)) : File F J → File F J → ℕ → Prop
  | stay {u n} : Script D B T u u n
  | more {e u v w n} : e ∈ T → Plant D B u v e → Script D B T v w n → Script D B T u w (n+1)

variable {u v w : File F J} {n m : ℕ}

omit [∀ i, Fintype (J i)] in
theorem Script.mono (t : Script D B T u v n) (g : n ≤ m) : Script D B T u v m := by
  induction t generalizing m with
  | stay => exact .stay
  | more e a _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .more e a (ih (by omega))

omit [∀ i, Fintype (J i)] in
theorem Script.join (t : Script D B T u v n) (k : Script D B T v w m) :
    Script D B T u w (n+m) := by
  induction t with
  | stay => exact k.mono (Nat.le_add_left ..)
  | more e a _ ih => rw [Nat.succ_add];exact .more e a (ih k)

def screen (F : Finset Edge) (D : (i : Block s) → J i → Set unitInterval)
    (P : File F J → Prop) : Set Sample := {ω | P (file F D ω)}

def before (D : (i : Block s) → J i → Set unitInterval) (B : ℝ)
    (e : Block s × F) (P : File F J → Prop) (u : File F J) :=
  ∃ v, Plant D B u v e ∧ P v

def part (D : (i : Block s) → J i → Set unitInterval)
    (P : File F J → Prop) (u : File F J) : Set Sample :=
  {ω | P u ∧ file F D ω = u}

theorem split_screen (a : Division D) (P : File F J → Prop) :
    law s (screen F D P) = ∑' v, law s (part D P v) := by
  have e : screen F D P = ⋃ v, part D P v := by ext; simp [screen,part]
  rw [e]
  apply measure_iUnion₀
  · exact fun _ _ ne => Disjoint.aedisjoint (Set.disjoint_left.mpr fun _ h k =>
      ne (h.2.symm.trans k.2))
  intro v
  by_cases h : P v
  · simp only [part,h,true_and]; exact null_meas a _
  simp [part,h]

theorem one_edge (a : Division D) (P : File F J → Prop) (B : ℝ) (e : Block s × F) :
    law s (screen F D (before D B e P)) ≤ ENNReal.ofReal B * law s (screen F D P) := by
  let A (v : File F J) := {ω | Plant D B (file F D ω) v e ∧ P v}
  have t : screen F D (before D B e P) = ⋃ v, A v := by ext; simp [screen,before,A]
  rw [t,split_screen a P,← ENNReal.tsum_mul_left]
  refine (measure_iUnion_le A).trans (tsum_le_tsum fun v => ?_)
  by_cases j : (A v).Nonempty
  · obtain ⟨ω,h,k⟩ := j
    have i : A v ⊆ atom D (file F D ω) := fun _ x => x.1.recover h
    have b : part D P v = atom D v := by ext; simp [part,atom,k]
    rw [b]
    exact (measure_mono i).trans (h.price a)
  rw [Set.not_nonempty_iff_eq_empty.mp j,measure_empty]
  exact bot_le

def value (T : Finset (Block s × F)) (B : ℝ) : ℝ≥0∞ :=
  1 + T.card * ENNReal.ofReal B

theorem script_bound (a : Division D) (P : File F J → Prop)
    (B : ℝ) (T : Finset (Block s × F)) (n : ℕ) :
    law s (screen F D (fun u => ∃ v, Script D B T u v n ∧ P v)) ≤
      value T B ^ n * law s (screen F D P) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    apply measure_mono
    rintro ω ⟨v,t,h⟩
    cases t
    exact h
  | succ n ih =>
    let Q (u) := ∃ v, Script D B T u v n ∧ P v
    have sub : screen F D (fun u => ∃ v, Script D B T u v (n+1) ∧ P v) ⊆
        screen F D Q ∪ ⋃ e ∈ T, screen F D (before D B e Q) := by
      rintro ω ⟨v,t,h⟩
      cases t with
      | stay => exact .inl ⟨_,.stay,h⟩
      | @more e u w _ _ j p k => exact .inr (mem_iUnion₂.mpr ⟨e,j,w,p,_,k,h⟩)
    refine (measure_mono sub).trans ((measure_union_le ..).trans (le_trans
      (add_le_add le_rfl ((measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun e _ => one_edge a Q B e))) ?_))
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,← one_add_mul,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih bot_le


theorem compare (a : Division D) {X Y : Set Sample}
    (t : ∀ᵐ ω ∂law s, ω ∈ X → ∃ v, Script D B T (file F D ω) v n ∧ atom D v ≤ᵐ[law s] Y) :
    law s X ≤ value T B ^ n * law s Y := by
  let P (v : File F J) := atom D v ≤ᵐ[law s] Y
  have k : screen F D P ≤ᵐ[law s] Y := by
    have g (v : File F J) : ∀ᵐ ω ∂law s, P v → ω ∈ atom D v → ω ∈ Y := by
      by_cases e : P v
      · filter_upwards [show ∀ᵐ ω ∂law s, ω ∈ atom D v → ω ∈ Y from e] with ω i
        exact fun _ => i
      simp [e]
    filter_upwards [ae_all_iff.mpr g] with ω i
    exact fun h => i _ h rfl
  exact (measure_mono_ae (show X ≤ᵐ[law s] screen F D
    (fun u => ∃ v, Script D B T u v n ∧ P v) from t)).trans
      ((script_bound a P B T n).trans (mul_le_mul_of_nonneg_left (measure_mono_ae k) bot_le))


end Named
end Cuts
end Slots
end Toth
