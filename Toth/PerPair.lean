module

public import Toth.Requests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! Reduction of the whole occupation argument to two inequalities for a fixed ordered pair. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


/-- An integrable upper bound on the contribution of one ordered pair.
The pointwise requirement may quantify over witnesses chosen after seeing the sample. -/
def Pays {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → Prop) (X Y : Ω → ℝ) (C e : ℝ) : Prop :=
  ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∀ᵐ ω ∂μ, 0 ≤ Z ω ∧ (R ω → X ω ≤ Z ω)) ∧
    (∫ ω, Z ω ∂μ) ≤ C*(e + ∫ ω, Y ω ∂μ)

def RankPair (s C : ℝ) (m i H : ℕ) (g : ℝ) : Prop :=
  ∀ (η d : ℝ) (b b' stop k : ℕ), 1 ≤ b → b + H*2^(2*(m+i)) ≤ b' →
    b' ≤ stop → 1 ≤ k → k < 64 → Inputs s η d g (m+i) stop →
    ∀ x y, Pays (law s) (RankRequest s m i b k x y) (rankShare s (m+i) b k)
      (rankResult s η (m+i) b' stop k x y) C (d^3)

def ArcPair (s C : ℝ) (m i H : ℕ) (g : ℝ) : Prop :=
  ∀ (t η d : ℝ) (b b' : ℕ), 2 ≤ t → 4 ≤ b → b + H*2^(2*(m+i)) ≤ b' →
    Inputs s η d g (m+i) b' → vol (m+i)/t ≤ η → 2*t/b ≤ η →
    ∀ x y, Pays (joint s t) (ArcRequest s m i x y) (percentage s (cell (m+i)) x)
      (arcResult s η (m+i) b' x y) C (d^2)

variable {s C η d g : ℝ} {m i b r L H : ℕ}

def combine (i : ℕ) (C : ℝ) := 2*vol i + mult i*C

theorem combine_pos (i : ℕ) (hc : 0 < C) : 0 < combine i C := by
  have := vol_pos i
  have := mult_pos i
  unfold combine
  positivity

theorem combine_bound {x y z d u : ℝ} (hc : 0 < C) (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (h : x ≤ 2*vol i*y+mult i*u) (k : u ≤ C*(d+z)) :
    x ≤ combine i C * (y+d+z) := by
  have t := mul_le_mul_of_nonneg_left k (mult_pos i).le
  unfold combine
  linarith only [h,t,mul_nonneg (vol_pos i).le (add_nonneg hd hz),
    mul_nonneg (mul_pos (mult_pos i) hc).le hy]

theorem RankPair.apply (p : RankPair s C m i H g) (hs : 0 < s) (hc : 0 < C) (hi : 2 ≤ i)
    (η d : ℝ) (b b' stop k : ℕ) (hb : 1 ≤ b) (hd : b + H*2^(2*(m+i)) ≤ b')
    (hl : b' ≤ stop) (hk : 1 ≤ k) (h64 : k < 64) (a : Inputs s η d g (m+i) stop) :
    rank3 s (m+i) b k ≤ combine i C * (S s m b-S s (m+i) b+d^3+
      ∫ ω, mixed s η (m+i) b' stop (k+1) ω ∂law s) := by
  have e := p η d b b' stop k hb hd hl hk h64 a
  unfold Pays at e
  choose Z hZ hpay hu using e
  let I := cell (m+i)
  have kZ (x) (_ : x ∈ I) (y) (_ : y ∈ I) := hZ x y
  have hj := agg_int kZ
  have haz := agg_le (cell_ne (m+i)) kZ (Y := rankResult s η (m+i) b' stop k)
    (fun x _ y _ => rankResult_int ..) (fun x _ y _ => hu x y)
  rw [rankResult_sum] at haz
  refine combine_bound hc (sub_nonneg.mpr (S_anti hs (by omega) _))
    (integral_nonneg fun _ => mixed_nn ..) (pow_nonneg a.pos.le _) ?_ haz
  have h₁ := (gainS_int s m i b).const_mul (2*vol i)
  have h₂ := hj.const_mul (mult i)
  have v := integral_mono_ae (rank3_int s (m+i) b k) (h₁.add h₂) (by
    filter_upwards [ae_all_iff.mpr (fun x => ae_all_iff.mpr (hpay x))] with ω hω
    exact rank_pay hi hk (fun x y => Z x y ω) hω)
  simp only [Pi.add_apply,integral_add h₁ h₂,integral_const_mul,gainS_mean hs] at v
  exact v

theorem ArcPair.apply (p : ArcPair s C m i H g) (hs : 0 < s) (hc : 0 < C) (hi : 2 ≤ i)
    (t η d : ℝ) (b b' : ℕ) (ht : 2 ≤ t) (hb : 4 ≤ b) (hd : b + H*2^(2*(m+i)) ≤ b')
    (a : Inputs s η d g (m+i) b') (hp : vol (m+i)/t ≤ η) (hq : 2*t/b ≤ η) :
    T s t (m+i) ≤ combine i C * (T s t m-T s t (m+i)+d^2+
      ∫ w, jointTerm s η (m+i) b' w ∂joint s t) := by
  have e := p t η d b b' ht hb hd a hp hq
  unfold Pays at e
  choose Z hZ hpay hu using e
  have kZ (x) (_ : x ∈ cell (m+i)) (y) (_ : y ∈ cell (m+i)) := hZ x y
  have hj := agg_int kZ
  have haz := agg_le (cell_ne (m+i)) kZ (Y := arcResult s η (m+i) b')
    (fun _ _ _ _ => arcResult_int ..) (fun x _ y _ => hu x y)
  rw [arcResult_sum] at haz
  refine combine_bound hc (sub_nonneg.mpr (T_anti hs (by omega) _))
    (integral_nonneg fun _ => jointTerm_nn ..) (sq_nonneg _) ?_ haz
  have h₁ := (gainT_int s t m i).const_mul (2*vol i)
  have h₂ := hj.const_mul (mult i)
  have v := integral_mono_ae (cube_int s t (cell (m+i))) (h₁.add h₂) (by
    filter_upwards [ae_all_iff.mpr (fun x => ae_all_iff.mpr (hpay x)),proper hs t] with w hw k
    exact arc_pay hi k (fun x y => Z x y w) hw)
  simp only [Pi.add_apply,integral_add h₁ h₂,integral_const_mul,gainT_mean hs] at v
  exact v

def PairComparisons (s : ℝ) : Prop :=
  ∃ (C : ℝ) (u w L H M : ℕ) (g : ℕ → ℝ), 0 < C ∧ 1 ≤ L ∧ 4 ≤ M ∧
    (∀ n, 0 ≤ g n) ∧ Summable g ∧ Access s u w M g ∧
    ∀ᶠ r in atTop, Dyadic.good s u w r →
      RankPair s C (r-1) (L+1) H (g r) ∧ ArcPair s C (r-1) (L+1) H (g r)

theorem PairComparisons.split (p : PairComparisons s) (hs : 0 < s) : LocalSplitting s := by
  obtain ⟨C,u,w,L,H,M,g,hc,hl,hm,hn,hg,ha,k⟩ := p
  refine ⟨combine (L+1) C,u,w,L,H,M,g,
    ⟨combine_pos _ hc,hn,hg,?_⟩,hm,ha⟩
  filter_upwards [k,eventually_ge_atTop 1] with r hr h
  intro good
  obtain ⟨a,b⟩ := hr good
  have u := a.apply hs hc (by omega)
  have v := b.apply hs hc (by omega)
  rw [show r-1+(L+1) = r+L by omega] at u v
  exact ⟨u,v⟩

end Bands
end Marks
end Toth
