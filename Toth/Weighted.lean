module

public import Toth.Permit

/-! Conditional records with an output price for the loss of visits in a changed region. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Records
namespace Given

open Marks Function

namespace Selection

open ENNReal

open Marks.Bands.Cover

variable {D : Type*} {p x y : D → ℝ≥0∞} {a b : D → D → ℝ≥0∞} {B : ℝ≥0∞}

theorem column_le (hp : ∀ i, p i ≠ ∞) (hc : ∀ j, ∑' i, b i j ≤ B * p j) (j) :
    ∑' i, factor p b i j * p i ≤ B := by
  by_cases e : p j = 0
  · have z (i : D) : b i j = 0 := by
      have u := (le_tsum (fun i => b i j) i).trans (hc j)
      rwa [e,mul_zero,nonpos_iff_eq_zero] at u
    simp [factor,z]
  rw [← ENNReal.mul_le_mul_iff_left e (hp _),← ENNReal.tsum_mul_right]
  refine le_trans (tsum_le_tsum fun i => ?_) (hc j)
  rw [factor,mul_assoc]
  by_cases k : p i = 0
  · simp [k]
  exact (ENNReal.div_mul_cancel (mul_ne_zero k e)
    (ENNReal.mul_ne_top (hp _) (hp _))).le

theorem mix_column (hp : ∀ i, p i ≠ ∞) (hc : ∀ j, ∑' i, b i j ≤ B * p j)
    (u : ∑' i, x i ≤ 1) : mix p (swapRows b) x p ≤ B := by
  have e (i j) : factor p (swapRows b) i j = factor p b j i := by
    simp only [factor,swapRows,mul_comm (p i)]
  unfold mix
  simp_rw [e]
  apply (tsum_le_tsum fun i => mul_le_mul_right (column_le hp hc i) (x i)).trans
  rw [ENNReal.tsum_mul_right]
  exact (mul_le_mul_left u _).trans (one_mul _).le

theorem mix_bill {X Y : ℝ≥0∞} (p : D → ℝ≥0∞)
    (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → a i j ≠ 0 → a i j * X ≤ b i j * Y) :
    mix p a x y * X ≤ mix p b x y * Y := by
  unfold mix
  rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun i => ?_
  by_cases u : x i = 0
  · simp [u]
  rw [mul_assoc,mul_assoc (x i),← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_right]
  refine mul_le_mul_right (tsum_le_tsum fun j => ?_) _
  by_cases v : y j = 0
  · simp [v]
  by_cases z : a i j = 0
  · simp [factor,z]
  rw [mul_right_comm,mul_right_comm _ (y j)]
  refine mul_le_mul_left ?_ _
  rw [factor,factor,div_eq_mul_inv,div_eq_mul_inv,mul_right_comm,
    mul_right_comm (b i j)]
  exact mul_le_mul_left (h i j u v z) _

section

variable {s C δ : ℝ} {A J : Finset Edge} {r : Draw D} {f g : Mass D}

structure Fund (s : ℝ) (r : Draw D) (A J : Finset Edge) (f g : Mass D) (C δ : ℝ) : Prop where
  bound : 0 ≤ C
  err : 0 ≤ δ
  left : Balance s r A J f C
  right : KernelData s r A J g
  debt : ∀ ω j, ∑' i, g ω i j ≤ ENNReal.ofReal C * prior s r J ω j
  mass : 1 ≤ (∫⁻ ω, ∑' i, ∑' j, f ω i j ∂law s) + ENNReal.ofReal δ

theorem Fund.permit [Countable D] (h : Fund s r A J f g C δ) :
    Permit (law s) (law s) (Refresh.swap J) (pay s r J f) (pay s r J (dual g)) C δ := by
  refine ⟨Refresh.swap_mp _ _,h.left.visible_pay,h.right.rev.visible_pay,h.left.cap,
    fun ω => (h.right.rev.cost ω).le.trans ?_,?_,h.bound,h.err⟩
  · exact mix_column (h.right.finite s ω) (h.debt ω) (h.right.prob ω)
  have v := h.mass
  rwa [← h.left.total] at v

def Charge (r : Draw D) (J : Finset Edge) (f g : Mass D)
    (ω ζ : Sample) (X Y : ℝ) : Prop :=
  ∀ i j, r ω i ≠ 0 → r (replace J ω ζ) j ≠ 0 → f ω i j ≠ 0 →
    f ω i j * ENNReal.ofReal X ≤ g ω i j * ENNReal.ofReal Y

theorem Fund.charge (h : Fund s r A J f g C δ) {ω ζ : Sample} {X Y : ℝ}
    (d : Charge r J f g ω ζ X Y) :
    pay s r J f (ω,ζ) * ENNReal.ofReal X ≤ pay s r J (dual g) (Refresh.swap J (ω,ζ)) * ENNReal.ofReal Y := by
  rw [← h.right.flip]
  exact mix_bill _ (x := r ω) (y := read r J ω ζ) d

end

end Selection
end Given
end Records
end Toth
