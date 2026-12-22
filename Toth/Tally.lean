module

public import Toth.Channel
public import Toth.WitnessMass

/-! Move a comparison for individual pairs to the mean number of crossings. No independence is used. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Tally

variable {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def size (X : Ω → Finset α) (ω : Ω) := ((X ω).card : ℝ)

def avg (μ : Measure Ω) (X : Ω → Finset α) := ∫ ω, size X ω ∂μ

structure Regular (μ : Measure Ω) (X : Ω → Finset α) : Prop where
  visible : ∀ i, MeasurableSet {ω | i ∈ X ω}
  focus : Concentrated μ (size X)

def pair (X : Ω → Finset α) (Y : Ω → Finset β) (p : α × β) :=
  {ω | p.1 ∈ X ω ∧ p.2 ∈ Y ω}

variable {X S : Ω → Finset α} {Y T : Ω → Finset β} {U : Set Ω}

theorem upper [Countable α] [Countable β] (a : Regular μ X) (b : Regular μ Y) :
    (∑' i, μ (pair X Y i)) ≤ ENNReal.ofReal ((avg μ X + 8) * (avg μ Y + 8)) := by
  have h : Integrable (fun ω => size X ω * size Y ω) μ :=
    a.focus.lp.integrable_mul b.focus.lp
  have g (ω : Ω) : 0 ≤ size X ω * size Y ω :=
    mul_nonneg (a.focus.nonneg _) (b.focus.nonneg _)
  simp only [Many.sum_eq μ (show ∀ i, MeasurableSet (pair X Y i) from
    fun _ => (a.visible _).inter (b.visible _))]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (a.focus.upper_product b.focus))
  rw [ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ g)]
  apply lintegral_mono
  intro ω
  let F := (X ω ×ˢ Y ω)
  refine le_trans (Many.upper (n := F.card) ⟨F,le_rfl,fun i h => Finset.mem_product.mpr h⟩) ?_
  simp [F,size,Finset.card_product]

theorem bottom (a : Regular μ X) (x : 512 ≤ avg μ X) :
    μ.real {ω | size X ω ≤ avg μ X/4} ≤ 1/8 := by
  refine (a.focus.lower (r := avg μ X) le_rfl).trans ?_
  rw [neg_div,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (avg μ X/64)])

theorem lower [Countable α] [Countable β] (a : Regular μ X) (b : Regular μ Y)
    (x : 512 ≤ avg μ X) (y : 512 ≤ avg μ Y) (u : μ.real Uᶜ ≤ 1/4) :
    ENNReal.ofReal (avg μ X * avg μ Y / 32) ≤ ∑' i, μ (U ∩ pair X Y i) := by
  let W := Uᶜ ∪ ({ω | size X ω ≤ avg μ X/4} ∪ {ω | size Y ω ≤ avg μ Y/4})
  have h : μ.real W ≤ 1/2 :=
    (measureReal_union_le _ _).trans ((add_le_add u ((measureReal_union_le _ _).trans
      (add_le_add (bottom a x) (bottom b y)))).trans (by norm_num))
  have t : 1/2 ≤ μ.real Wᶜ := by
    have g := measureReal_union_le (μ := μ) W Wᶜ
    rw [union_compl_self,probReal_univ] at g
    linarith
  let n := ⌈avg μ X * avg μ Y / 16⌉₊
  have j : ↑n * μ Wᶜ ≤ ∑' i, μ (U ∩ pair X Y i) := by
    apply Many.charge
    intro ω h
    have m : ω ∈ U ∧ avg μ X/4 < size X ω ∧ avg μ Y/4 < size Y ω := by simpa [W] using h
    refine ⟨(X ω ×ˢ Y ω),?_,fun _ k => ⟨m.1,Finset.mem_product.mp k⟩⟩
    rw [Finset.card_product]
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul]
    have v := mul_le_mul m.2.1.le m.2.2.le (by linarith : 0 ≤ avg μ Y / 4) (a.focus.nonneg _)
    unfold size at v
    linarith
  refine le_trans ?_ j
  have t' : 0 ≤ avg μ X * avg μ Y / 16 :=
    div_nonneg (mul_nonneg a.focus.mean_nonneg b.focus.mean_nonneg) (by norm_num)
  rw [ENNReal.ofReal_le_iff_le_toReal (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_natCast]
  have e : avg μ X * avg μ Y / 16 ≤ n := Nat.le_ceil _
  have w := mul_le_mul e t (by norm_num) (t'.trans e)
  change _ ≤ (n:ℝ) * μ.real Wᶜ
  linarith only [w]


theorem compare [Countable α] [Countable β]
    (a : Regular μ X) (b : Regular μ Y) (c : Regular μ S) (d : Regular μ T)
    (x : 512 ≤ avg μ X) (y : 512 ≤ avg μ Y) (u : μ.real Uᶜ ≤ 1/4)
    {k : ℝ} (v : 0 ≤ k)
    (h : ∀ i, μ (U ∩ pair X Y i) ≤
      ENNReal.ofReal (1/256) * μ (pair X Y i) + ENNReal.ofReal k * μ (pair S T i)) :
    avg μ X * avg μ Y / 64 ≤ k * ((avg μ S + 8) * (avg μ T + 8)) := by
  have j := (lower a b x y u).trans (tsum_le_tsum h)
  rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left] at j
  have l := j.trans (add_le_add (mul_le_mul_of_nonneg_left (upper a b) bot_le)
    (mul_le_mul_of_nonneg_left (upper c d) bot_le))
  have xs := c.focus.mean_nonneg
  have ys := d.focus.mean_nonneg
  change 0 ≤ avg μ S at xs
  change 0 ≤ avg μ T at ys
  have xp : 0 ≤ avg μ X := by linarith
  have yp : 0 ≤ avg μ Y := by linarith
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul v,
    ← ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_le_ofReal_iff
      (by positivity)] at l
  have jx : avg μ X + 8 ≤ 2 * avg μ X := by linarith
  have jy : avg μ Y + 8 ≤ 2 * avg μ Y := by linarith
  linarith only [l,mul_le_mul jx jy (by positivity) (by positivity)]

theorem pass {k a b z d x y p q : ℝ} (ak : 0 < k) (aa : 0 < a) (ab : 0 < b)
    (dd : 0 ≤ d) (zz : 1 ≤ z) (eq : 1024 * k * (d+8) ≤ a*b*z)
    (xa : a*z ≤ x) (yb : b*z ≤ y) (qd : q ≤ d*z) (pp : 0 ≤ p)
    (e : x*y/64 ≤ k*((p+8)*(q+8))) :
    a*b / (128*k*(d+8)) * z ≤ p := by
  have zp : 0 < z := one_pos.trans_le zz
  have t : q+8 ≤ (d+8)*z := by linarith
  have h := e.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left t (by positivity)) ak.le)
  have j := mul_le_mul xa yb (by positivity) ((mul_pos aa zp).le.trans xa)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ zp
  linarith only [h,j,mul_le_mul_of_nonneg_right eq zp.le]


end Tally
end Toth
