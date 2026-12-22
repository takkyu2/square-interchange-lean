module

public import Toth.Spread
public import Toth.OpenMix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Averages over all ordered pairs and the exact two endpoint tests after an exchange. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Bands

open Real Finset Transit


variable {m i n b : ℕ} {J I : Finset Site} {a : Site → ℕ} {s t η K : ℝ}
  {x y : Site}

def pairAvg (I : Finset Site) (f : Site → Site → ℝ) :=
  I.expect fun x => I.expect (f x)

theorem pair_le {f g : Site → Site → ℝ} (h : ∀ x ∈ I, ∀ y ∈ I, f x y ≤ g x y) :
    pairAvg I f ≤ pairAvg I g :=
  expect_le_expect fun _ hx => expect_le_expect (h _ hx)

theorem pair_const (h : I.Nonempty) (u : ℝ) : pairAvg I (fun _ _ => u) = u := by
  simp only [pairAvg,expect_const h]

theorem pair_nonneg {f : Site → Site → ℝ} (h : ∀ x ∈ I, ∀ y ∈ I, 0 ≤ f x y) :
    0 ≤ pairAvg I f := expect_nonneg fun _ hx => expect_nonneg (h _ hx)

def offer (m i : ℕ) (J : Finset Site) (a : Site → ℕ) (x y : Site) :=
  if splitAt J m i a x y then J.card/vol (m+i) else 0

theorem offer_nn (m i : ℕ) (J : Finset Site) (a : Site → ℕ) (x y : Site) :
    0 ≤ offer m i J a x y := by
  have := vol_pos (m+i)
  unfold offer; split <;> positivity

theorem pair_cube (h : Spread m i J) (hi : 2 ≤ i) (ha : InjOn a J) :
    (J.card/vol (m+i))^3 ≤ mult i * pairAvg (cell (m+i)) (offer m i J a) := by
  have pos := vol_pos (m+i)
  have p := mult_pos i
  let f := fun x y => if splitAt J m i a x y then (1:ℝ) else 0
  have nn (x y) : 0 ≤ f x y := by unfold f; split <;> simp
  have e : (J.card:ℝ)^2 ≤ mult i * ∑ x ∈ cell (m+i), ∑ y ∈ cell (m+i), f x y := by
    refine (split_count h.lower h.member hi ha).trans (mul_le_mul_of_nonneg_left ?_ p.le)
    exact le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg
      h.member (f := f x) (fun y _ _ => nn _ _))
      (Finset.sum_le_sum_of_subset_of_nonneg h.member fun x _ _ =>
        Finset.sum_nonneg fun y _ => nn _ _)
  have eq (x y) : offer m i J a x y = J.card/vol (m+i)*f x y := by
    unfold offer f
    split <;> simp
  simp only [pairAvg,eq,expect_eq_sum_div_card,cell_vol,← Finset.mul_sum,← Finset.sum_div]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg J.card)]

def aggregate {Ω : Type*} (I : Finset Site) (X : Site → Site → Ω → ℝ) (ω : Ω) :=
  pairAvg I (fun x y => X x y ω)

section Aggregate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Site → Site → Ω → ℝ}

theorem agg_int (h : ∀ x ∈ I, ∀ y ∈ I, Integrable (X x y) μ) :
    Integrable (aggregate I X) μ :=
  avg_integrable (u := fun x => avg I (X x)) fun _ hx => avg_integrable (h _ hx)

theorem agg_mean (h : ∀ x ∈ I, ∀ y ∈ I, Integrable (X x y) μ) :
    (∫ ω, aggregate I X ω ∂μ) = pairAvg I (fun x y => ∫ ω, X x y ω ∂μ) := by
  rw [show aggregate I X = avg I (fun x => avg I (X x)) from rfl,avg_integral
    (fun x hx => avg_integrable (h _ hx))]
  exact Finset.expect_congr rfl fun x hx => avg_integral (h x hx)

theorem agg_le {d : ℝ} (hI : I.Nonempty)
    (h : ∀ x ∈ I, ∀ y ∈ I, Integrable (X x y) μ)
    (k : ∀ x ∈ I, ∀ y ∈ I, Integrable (Y x y) μ)
    (e : ∀ x ∈ I, ∀ y ∈ I, (∫ ω, X x y ω ∂μ) ≤ K*(d + ∫ ω, Y x y ω ∂μ)) :
    (∫ ω, aggregate I X ω ∂μ) ≤ K*(d + ∫ ω, aggregate I Y ω ∂μ) := by
  rw [agg_mean h,agg_mean k]
  apply (pair_le e).trans
  simp only [pairAvg,← mul_expect,expect_add_distrib,expect_const hI,le_refl]

end Aggregate

def accepted (s η : ℝ) (n b : ℕ) (x : Site) :=
  {ω | minimalPeriod (plane s ω) x ∈ Cycles.band (η^2*vol n) b}

def bit (s η : ℝ) (n b : ℕ) (x : Site) := (accepted s η n b x).indicator (1 : Sample → ℝ)

theorem bit_avg (s η : ℝ) (n b : ℕ) (ω : Sample) :
    (cell n).expect (fun x => bit s η n b x ω) = bandShare s η n b ω := by
  rw [Finset.expect_eq_sum_div_card,cell_vol,bandShare,Cycles.raw_large]
  rfl

def rankResult (s η : ℝ) (n b stop k : ℕ) (x y : Site) (ω : Sample) :=
  bit s η n stop x ω * bit s η n stop y ω * rankShare s n b (k+1) ω

def arcResult (s η : ℝ) (n b : ℕ) (x y : Site) (w : World) :=
  percentage s (cell n) x w * bit s η n b y w.1

theorem rankResult_int (s η : ℝ) (n b stop k : ℕ) (x y : Site) :
    Integrable (rankResult s η n b stop k x y) (law s) := by
  let A := accepted s η n stop x ∩ accepted s η n stop y
  have ha : MeasurableSet A := (Cycles.length_meas ..).inter (Cycles.length_meas ..)
  have e : rankResult s η n b stop k x y = A.indicator (rankShare s n b (k+1)) := by
    funext ω
    simp only [rankResult,A,bit,indicator,Pi.one_apply,Set.mem_inter_iff]
    split_ifs <;> simp_all
  rw [e]
  exact (((Cycles.ranked_pow s (cell n) b Set.univ (k+1) 1).congr
    (ae_of_all _ fun _ => pow_one _)).div_const _).indicator ha

theorem arcResult_int (s t η : ℝ) (n b : ℕ) (x y : Site) :
    Integrable (arcResult s η n b x y) (joint s t) := by
  have h := mem_sq_mono (percentage_meas s (cell n) x) (portion_integrable s t (cell n) x)
    (fun w => (percentage_sq ..).le)
  have e : arcResult s η n b x y =
      (Prod.fst ⁻¹' accepted s η n b y).indicator (percentage s (cell n) x) := by
    funext w
    simp [arcResult,bit,indicator]
  rw [e]
  exact (h.integrable (by norm_num)).indicator ((Cycles.length_meas ..).preimage measurable_fst)

theorem rankResult_sum (s η : ℝ) (n b stop k : ℕ) :
    aggregate (cell n) (rankResult s η n b stop k) = mixed s η n b stop (k+1) := by
  funext ω
  simp only [aggregate,pairAvg,rankResult,← expect_mul,← mul_expect,bit_avg,mixed,pow_two]

theorem arcResult_sum (s η : ℝ) (n b : ℕ) :
    aggregate (cell n) (arcResult s η n b) = jointTerm s η n b := by
  funext w
  simp only [aggregate,pairAvg,arcResult,← mul_expect,bit_avg,← expect_mul]
  rw [mul_comm]
  rfl

end Bands
end Marks
end Toth
