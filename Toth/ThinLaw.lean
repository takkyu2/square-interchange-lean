module

public import Toth.Tally

/-! The lower count survives restriction of a probability measure to mass at least three quarters. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal

namespace Toth.Tally

variable {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Finset α} {Y : Ω → Finset β} {ν : Measure Ω}

theorem thin_lower [Countable α] [Countable β] (a : Regular μ X) (b : Regular μ Y)
    (x : 512 ≤ avg μ X) (y : 512 ≤ avg μ Y) (d : ν ≤ μ) (v : 3/4 ≤ ν.real univ) :
    ENNReal.ofReal (avg μ X * avg μ Y / 32) ≤ ∑' i, ν (pair X Y i) := by
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (d _) (measure_lt_top μ _)⟩
  let W := {ω | size X ω ≤ avg μ X/4} ∪ {ω | size Y ω ≤ avg μ Y/4}
  have h : ν.real W ≤ 1/4 :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (d W)).trans
      ((measureReal_union_le _ _).trans ((add_le_add (bottom a x) (bottom b y)).trans
        (by norm_num)))
  have t : 1/2 ≤ ν.real Wᶜ := by
    have g := measureReal_union_le (μ := ν) W Wᶜ
    rw [union_compl_self] at g
    linarith
  let n := ⌈avg μ X * avg μ Y / 16⌉₊
  have j : ↑n * ν Wᶜ ≤ ∑' i, ν (pair X Y i) := by
    apply Many.charge
    intro ω h
    have m : avg μ X/4 < size X ω ∧ avg μ Y/4 < size Y ω := by simpa [W] using h
    refine ⟨(X ω ×ˢ Y ω),?_,fun _ k => Finset.mem_product.mp k⟩
    rw [Finset.card_product]
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul]
    have v := mul_le_mul m.1.le m.2.le (by linarith : 0 ≤ avg μ Y / 4) (a.focus.nonneg _)
    unfold size at v
    linarith
  refine le_trans ?_ j
  have t' : 0 ≤ avg μ X * avg μ Y / 16 :=
    div_nonneg (mul_nonneg a.focus.mean_nonneg b.focus.mean_nonneg) (by norm_num)
  rw [ENNReal.ofReal_le_iff_le_toReal (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_natCast]
  have e : avg μ X * avg μ Y / 16 ≤ n := Nat.le_ceil _
  have w := mul_le_mul e t (by norm_num) (t'.trans e)
  change _ ≤ (n:ℝ) * ν.real Wᶜ
  linarith only [w]

end Toth.Tally
