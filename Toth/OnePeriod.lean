module

public import Toth.Root
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! One-period moment bounds without a stopping-time hypothesis at a repeated clock. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

def square (r : ℕ) : Finset Site :=
  Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r

theorem square_card (r : ℕ) : (square r).card = (2*r+1)^2 := by
  rw [square, Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

theorem within_square {x : Site} {r : ℕ} (h : span 0 x ≤ r) : x ∈ square r := by
  simp only [span, Prod.fst_zero, Prod.snd_zero] at h
  simp only [square, Finset.mem_product, Finset.mem_Icc]
  omega

theorem span_triangle (x y z : Site) : span x z ≤ span x y + span y z := by
  unfold span
  omega

theorem span_add (x y : Site) : span 0 (x+y) ≤ span 0 x + span 0 y := by
  simp only [span, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
  omega

theorem movement {s : ℝ} {ω : Sample} {n : ℕ}
    (good : ∀ i ∈ Finset.range (pieces s), ∀ x ∈ square (pieces s*n),
      Trapped (ω i) ∅ x n) : span 0 (pos s 1 ω) ≤ pieces s*n := by
  have stepwise (m : ℕ) (hm : m ≤ pieces s) :
      ∃ y, span 0 y ≤ m*n ∧ ∀ᶠ L in atTop,
        (List.range m).foldl (fun x i => slab L (ω i) x) (0 : Site) = y := by
    induction m with
    | zero => exact ⟨0, by simp [span], Eventually.of_forall fun _ => rfl⟩
    | succ m ih =>
      obtain ⟨x, hx, lim⟩ := ih (by omega)
      have ht := good m (Finset.mem_range.mpr hm) x
        (within_square (hx.trans (Nat.mul_le_mul_right _ (by omega))))
      obtain ⟨S, cl, mem, bd⟩ := ht.closed
      obtain ⟨st, stay⟩ := cl.stable mem
      refine ⟨localRun S (ω m) x, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact (span_triangle _ x _).trans (Nat.add_le_add hx (bd _ stay))
      · filter_upwards [lim, st] with L a b
        rw [List.range_succ, List.foldl_append, a]
        exact b
  obtain ⟨x, hx, h⟩ := stepwise (pieces s) le_rfl
  have e : pos s 1 ω = x := eq_plane_of_eventually (s := s) (ω := ω) (x := 0) h
  exact e.symm ▸ hx

theorem move_tail (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (law s).real {ω | pieces s*n < span 0 (pos s 1 ω)} ≤
      pieces s * (2*(pieces s : ℝ)*n+1)^2 * (1/2 : ℝ)^n := by
  let B := fun ix : ℕ × Site => {ω : Sample | ¬Trapped (ω ix.1) ∅ ix.2 n}
  let F := Finset.range (pieces s) ×ˢ square (pieces s*n)
  have sub : {ω | pieces s*n < span 0 (pos s 1 ω)} ⊆ ⋃ ix ∈ F, B ix := by
    intro ω h
    by_contra he
    apply not_lt_of_ge (movement (s := s) (ω := ω) (n := n) ?_) h
    intro i hi x hx
    exact of_not_not fun bad => he (mem_iUnion₂.mpr ⟨(i,x), Finset.mem_product.mpr ⟨hi,hx⟩, bad⟩)
  have bd (ix : ℕ × Site) : (law s).real (B ix) ≤ (1/2 : ℝ)^n := by
    have mp : MeasurePreserving (fun ω : Sample => ω ix.1) (law s) (layerLaw s) :=
      measurePreserving_eval_infinitePi _ _
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (mp.measure_preimage_le
      {c | ¬Trapped c ∅ ix.2 n})).trans (trap_tail s hs _ _)
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le F B).trans
  apply (Finset.sum_le_sum (s := F) (fun ix _ => bd ix)).trans
  simp [F, Finset.card_product, square_card, mul_assoc]

def walkSize (s : ℝ) (n : ℕ) (ω : Sample) : ℝ := span 0 (pos s n ω)

@[fun_prop] theorem measurable_walkSize (s : ℝ) (n : ℕ) : Measurable (walkSize s n) :=
  (measurable_of_countable fun x => (span 0 x : ℝ)).comp (measurable_pos s n)

theorem walkSize_nonneg (s : ℝ) (n : ℕ) (ω : Sample) : 0 ≤ walkSize s n ω :=
  Nat.cast_nonneg _

theorem summable_succ_pow_geom (k : ℕ) {q : ℝ} (hq : ‖q‖ < 1) :
    Summable (fun i : ℕ => ((i : ℝ) + 1)^k * q^i) := by
  by_cases e : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro i hi
    rw [zero_pow (by simpa using hi : i ≠ 0), mul_zero]
  have h : Summable (fun n : ℕ => (n : ℝ)^k * q^n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hq
  have h' := (summable_nat_add_iff 1).mpr h
  refine (h'.mul_right q⁻¹).congr fun i => ?_
  rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ e, mul_one]

theorem integrable_step (s : ℝ) (hs : 0 < s) (k : ℕ) :
    Integrable (fun ω => walkSize s 1 ω ^ k) (law s) := by
  let M := pieces s
  have hm : 0 < M := Nat.succ_pos _
  let E := fun n : ℕ => {ω | span 0 (pos s 1 ω) ≤ M*(n+1) ∧
    (n = 0 ∨ M*n < span 0 (pos s 1 ω))}
  have cover : ⋃ n, E n = univ := by
    apply eq_univ_of_forall
    intro ω
    let d := span 0 (pos s 1 ω)
    let n := (d-1)/M
    have hi : d-1 < (n+1)*M := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
    have lo : n*M ≤ d-1 := Nat.div_mul_le_self _ _
    apply mem_iUnion.mpr
    refine ⟨n, show d ≤ M*(n+1) ∧ (n = 0 ∨ M*n < d) from ?_⟩
    rw [Nat.mul_comm M, Nat.mul_comm M]
    have hz : d = 0 → n = 0 := by intro h; simp [n, h]
    omega
  have meas (n : ℕ) : MeasurableSet (E n) := by
    have h := measurable_pos s 1
    exact h ((Set.to_countable _).measurableSet
      (s := {x | span 0 x ≤ M*(n+1) ∧ (n = 0 ∨ M*n < span 0 x)}))
  let f := fun ω => walkSize s 1 ω ^ k
  let A := fun n : ℕ => ((M : ℝ) * (n+1))^k
  have point (n : ℕ) : ∀ᵐ ω ∂(law s).restrict (E n), ‖f ω‖ ≤ A n := by
    filter_upwards [ae_restrict_mem (meas n)] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (walkSize_nonneg s 1 ω) k)]
    exact pow_le_pow_left₀ (walkSize_nonneg _ _ _) (by
      unfold walkSize
      exact_mod_cast hω.1) k
  have int (n : ℕ) : IntegrableOn f (E n) (law s) :=
    (integrable_const (A n)).mono' ((measurable_walkSize s 1).pow_const k).aestronglyMeasurable
      (point n)
  have bound (n : ℕ) : (law s).real (E n) ≤
      M * (2*(M : ℝ)+1)^2 * ((n : ℝ)+1)^2 * (1/2 : ℝ)^n := by
    by_cases hn : n = 0
    · subst n
      refine measureReal_le_one.trans ?_
      have mh : (1 : ℝ) ≤ M := by exact_mod_cast hm
      simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one]
      exact one_le_mul_of_one_le_of_one_le mh (one_le_pow₀ (by linarith))
    · have inc : E n ⊆ {ω | M*n < span 0 (pos s 1 ω)} :=
        fun ω h => h.2.resolve_left hn
      apply ((measureReal_mono inc (measure_ne_top _ _)).trans (move_tail s hs n)).trans
      rw [mul_assoc (M : ℝ) (_ ^ 2) (_ ^ 2), ← mul_pow]
      unfold M
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (pieces s)]
  have sum : Summable (fun n => (law s).real (E n) * A n) := by
    have g := (summable_succ_pow_geom (2+k) (q := 1/2) (by norm_num)).mul_left
      ((M : ℝ) * (2*M+1)^2 * (M : ℝ)^k)
    refine g.of_nonneg_of_le (fun n => mul_nonneg measureReal_nonneg
      (by unfold A; positivity)) fun n => ?_
    refine (mul_le_mul_of_nonneg_right (bound n) (by unfold A; positivity : 0 ≤ A n)).trans ?_
    unfold A
    rw [pow_add, mul_pow]
    exact le_of_eq (by ring)
  rw [← integrableOn_univ, ← cover]
  refine integrableOn_iUnion_of_summable_integral_norm int
    (sum.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_))
  have p := integral_mono_ae (int n).norm (integrable_const (A n)) (point n)
  simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] using p

end Toth
