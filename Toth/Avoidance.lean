module

public import Toth.Arms
import Mathlib.Tactic.Choose

/-! An arbitrary short list of forbidden vertices removes only a bounded number of weighted pairs. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Arms


variable {π : Site → Site} {D : Set Site} {N : ℕ} {A B : Finset Site}
    {x y : Site} {i j : ℕ} {s t : ℝ}

theorem count_bad (f : Site × Site → Site) (E : Finset Site)
    (recover : ∀ p q : Site × Site, ∀ n, route π D N p.1 p.2 n → route π D N q.1 q.2 n →
      f p = f q → p = q) :
    ((pairs π D N A B).filter fun p => f p ∈ E).card ≤ E.card * N := by
  let R := (pairs π D N A B).filter fun p => f p ∈ E
  have aux (p : R) : ∃ n, route π D N p.val.1 p.val.2 n :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp p.prop).1).2
  choose n hn using aux
  let code (p : R) : ↥E × Fin N :=
    (⟨f p.val,(Finset.mem_filter.mp p.prop).2⟩,⟨n p,(hn p).1⟩)
  have inj : Injective code := by
    intro p q e
    have he : n p = n q := congrArg (fun y : ↥E × Fin N => y.2.val) e
    exact Subtype.ext (recover _ _ _ (hn p) (he.symm ▸ hn q)
      (congrArg (fun y : ↥E × Fin N => y.1.val) e))
  simpa [R,Fintype.card_prod] using Fintype.card_le_of_injective code inj

theorem avoid (hf : Injective π) (D : Set Site) (N : ℕ) (A B E : Finset Site) :
    (pairs π D N A B).card ≤ (pairs π D N (A \ E) (B \ E)).card + 2 * E.card * N := by
  let P := pairs π D N A B
  let X := P.filter fun p => p.1 ∈ E
  let Y := P.filter fun p => p.2 ∈ E
  let Q := pairs π D N (A \ E) (B \ E)
  have a : X.card ≤ E.card*N := by
    apply count_bad Prod.fst
    intro p q n u v e
    exact Prod.ext e (u.2.2.1.symm.trans ((congrArg (π^[n+1]) e).trans v.2.2.1))
  have b : Y.card ≤ E.card*N := by
    apply count_bad Prod.snd
    intro p q n u v e
    exact Prod.ext (hf.iterate _ (u.2.2.1.trans (e.trans v.2.2.1.symm))) e
  have sub : P ⊆ Q ∪ (X ∪ Y) := by
    intro p hp
    by_cases h : p.1 ∈ E
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩))
    by_cases k : p.2 ∈ E
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,k⟩))
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨ha,h⟩,Finset.mem_sdiff.mpr ⟨hb,k⟩⟩,he⟩)
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_union_le ..).trans
  apply Nat.add_le_add_left
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add a b).trans (by rw [mul_assoc,two_mul]))

theorem select_after (hf : Injective π) {C z : ℝ} (hp : 0 < t) (hn : (N:ℝ) ≤ C*t)
    (hz : 16*C ≤ z) (h : z/4 < t⁻¹^2 * (pairs π D N A B).card)
    (E : Finset Site) (he : (E.card:ℝ) ≤ t) :
    z/8 < t⁻¹^2 * (pairs π D N (A \ E) (B \ E)).card := by
  have hi := avoid hf D N A B E
  have h' : ((pairs π D N A B).card:ℝ) ≤
      (pairs π D N (A \ E) (B \ E)).card + 2 * E.card * N := by exact_mod_cast hi
  have e := mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    hn (Nat.cast_nonneg _) (by positivity)
  have k : t⁻¹^2 * (2*t*(C*t)) = 2*C := by field_simp
  linarith only [h,hz,k,mul_le_mul_of_nonneg_left e (sq_nonneg t⁻¹),
    mul_le_mul_of_nonneg_left h' (sq_nonneg t⁻¹)]

def ample (s t z : ℝ) (D : Set Site) (N : ℕ) (A B : Finset Site) (ω : Sample) :=
  ∀ E : Finset Site, (E.card:ℝ) ≤ t →
    z/8 < t⁻¹^2 * number s D N (A \ E) (B \ E) ω

open Real

theorem simultaneous {ι : Type*} {a C Z : ℝ} (hs : 0 < s) (ht : 2 ≤ t)
    (ha : 0 ≤ a) (hz : 0 < Z) (hn : (N:ℝ) ≤ C*t) (hlarge : 16*C ≤ a*exp (-2*C)*Z)
    (W : Finset ι) (D : ι → Set Site) (A B : ι → Finset Site)
    (size : ∀ i ∈ W, (Z*t)^2 ≤ ((A i).card:ℝ)*(B i).card)
    (h : ∀ i ∈ W, ∀ x ∈ A i, ∀ y ∈ B i, a / Z ≤
      (law s).real {ω | connects (plane s ω) (D i) N x y}) :
    let z := a * exp (-2*C) * Z
    (law s).real {ω | ¬ ∀ i ∈ W, ample s t z (D i) N (A i) (B i) ω} ≤
      W.card * exp (-z/64) := by
  let z := a * exp (-2*C) * Z
  let bad (i : ι) := {ω | t⁻¹^2 * number s (D i) N (A i) (B i) ω ≤ z/4}
  have h1 : {ω | ¬ ∀ i ∈ W, ample s t z (D i) N (A i) (B i) ω} ≤ᵐ[law s]
      ⋃ i ∈ W, bad i := by
    filter_upwards [ae_regular s hs] with ω hw
    intro e
    by_contra he
    apply e
    intro i hi E hE
    have hno : ω ∉ bad i := fun v => he (Set.mem_iUnion₂.mpr ⟨i,hi,v⟩)
    exact select_after (stable_plane (s := s) hw).1.1 (by linarith : 0 < t) hn hlarge
      (D := D i) (A := A i) (B := B i) (lt_of_not_ge hno) E hE
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h1)).trans
  apply (measureReal_biUnion_finset_le W bad).trans
  apply (Finset.sum_le_sum (s := W) (fun i hi =>
    internal_arms hs ht (D i) N (A i) (B i) ha hz hn (size i hi) (h i hi))).trans
  simp


end Arms
end Marks
end Toth
