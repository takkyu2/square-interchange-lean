module

public import Toth.Matched
public import Toth.Bias

/-! From a local coupling to uniform bounds on averages of translated score changes. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

abbrev Pair := World × World

variable {s t B : ℝ} {r : ℕ} {g : World → ℝ} {μ : Measure Pair}

/-- The input is sampled from the actual law. The output may be biased by g. -/
structure Transfer (s t : ℝ) (μ : Measure Pair) (g : World → ℝ) : Prop where
  input : MeasurePreserving Prod.fst μ (joint s t)
  output : QuasiMeasurePreserving Prod.snd μ (joint s t)
  density : ∀ f : World → ℝ, MemLp f 2 (joint s t) →
    Integrable (fun z => f z.2 - f z.1) μ ∧
    ∫ z, f z.2 - f z.1 ∂μ = ∫ w, f w * g w ∂joint s t

def region (n : ℕ) (v : Site) := (square (2*n)).image fun a => a-v

theorem region_covers (a : Site) :
    ∀ᶠ n in atTop, ∀ v ∈ square n, a ∈ region n v := by
  filter_upwards [eventually_ge_atTop (span 0 a)] with n hn
  intro v hv
  apply Finset.mem_image.mpr
  refine ⟨a+v,?_,add_sub_cancel_right ..⟩
  have ha := within_square hn
  simp only [square,Finset.mem_product,Finset.mem_Icc,Prod.fst_add,Prod.snd_add] at ha hv ⊢
  omega

theorem total_translate (hs : 0 < s) (t : ℝ) (n : ℕ) (v : Site) :
    ∀ᵐ w ∂joint s t, total s (region n v) (translate v w) = total s (square (2*n)) w := by
  filter_upwards [ae_all_iff.mpr (length_translate hs t v)] with w he
  unfold total region
  rw [Finset.sum_image (fun _ _ _ _ h => sub_left_inj.mp h)]
  exact Finset.sum_congr rfl fun a _ => by simpa using (he (a-v)).symm

def change (s : ℝ) (n : ℕ) (v : Site) (z : Pair) :=
  total s (region n v) z.2 - total s (region n v) z.1

def pooled (s : ℝ) (n : ℕ) := avg (square n) (change s n)

theorem Transfer.change_mean (a : Transfer s t μ g) (h : Local s t g r B)
    (hs : 0 < s) (ht : 1 ≤ t) (n : ℕ) (v : Site) :
    Integrable (change s n v) μ ∧
    ∫ z, change s n v z ∂μ =
      ∫ w, total s (square (2*n)) w * near g v w ∂joint s t := by
  obtain ⟨m,k⟩ := a.density _ (total_mem hs ht (region n v))
  have i : Integrable (fun w => total s (region n v) w * g w) (joint s t) :=
    (total_mem hs ht _).integrable_mul h.mem
  refine ⟨m,k.trans ((integral_translate s t v i).symm.trans (integral_congr_ae ?_))⟩
  filter_upwards [total_translate hs t n v] with w e
  exact congrArg (· * near g v w) e

theorem Transfer.pooled_bound (a : Transfer s t μ g) (h : Local s t g r B)
    (hs : 0 < s) (ht : 1 ≤ t) (n : ℕ) :
    Integrable (pooled s n) μ ∧ |∫ z, pooled s n z ∂μ| ≤
      8 * (2*r+1 : ℝ) * B * Real.sqrt t⁻¹ * scale4 s t := by
  let F := square n
  let G := fun v w => total s (square (2*n)) w * near g v w
  have i (v : Site) (_ : v ∈ F) := (a.change_mean h hs ht n v).1
  have j (v : Site) (_ : v ∈ F) : Integrable (G v) (joint s t) :=
    (total_mem hs ht _).integrable_mul (h.near_mem _)
  have e : (fun w => total s (square (2*n)) w * avg F (near g) w) = avg F G := by
    ext
    rw [avg,Finset.mul_expect]
    rfl
  refine ⟨avg_integrable i,?_⟩
  have u := h.correlation hs ht n
  rw [e,avg_integral j] at u
  rw [pooled,avg_integral i]
  simp only [(a.change_mean h hs ht n _).2]
  exact u

variable {x y : Site} {D : Set Pair}

structure Operation (s : ℝ) (x y : Site) (μ : Measure Pair) (D : Set Pair) : Prop where
  measurable : MeasurableSet D
  success : ∀ᵐ z ∂μ, (z ∈ D → z.1 = z.2) ∧ (z ∉ D → Matches s x y z.1 z.2)

theorem Matches.pooled (z : Pair) (h : Matches s x y z.1 z.2) (m : Complete s z.1)
    (k : Complete s z.2) :
    (∀ n, |pooled s n z| ≤ |single s x y z.1| + |single s y x z.1|) ∧
    ∀ᶠ n in atTop, pooled s n z = 2 * delta s x y z.1 := by
  have e (n : ℕ) (v : Site) :
      change s n v z =
        (if previous s false x z.1 ∈ region n v then single s x y z.1 else 0) +
        (if previous s false y z.1 ∈ region n v then single s y x z.1 else 0) :=
    h.total m k _
  constructor
  · intro n
    apply (abs_expect (square n) (fun v => change s n v z)).trans
    apply Finset.expect_le (square_ne n)
    intro v _
    rw [e]
    apply (abs_add_le ..).trans
    apply add_le_add <;> split <;> simp
  filter_upwards [region_covers (previous s false x z.1),
    region_covers (previous s false y z.1)] with n hx hy
  have a : (square n).expect (fun v => change s n v z) =
      (square n).expect (fun _ => 2 * delta s x y z.1) := by
    exact Finset.expect_congr rfl fun v hv => by
      rw [e,ite_eq_left (hx v hv),ite_eq_left (hy v hv),single_pair]
  exact a.trans (Finset.expect_const (square_ne n) _)

theorem pool_none (s : ℝ) (z : Pair) (h : z.1 = z.2) (n : ℕ) : pooled s n z = 0 := by
  simp [pooled,avg,change,h]

def accepted (s : ℝ) (x y : Site) (D : Set Pair) (z : Pair) :=
  if z ∈ D then 0 else 2 * delta s x y z.1

theorem Transfer.pooled_limit (a : Transfer s t μ g) (h : Local s t g r B)
    (hs : 0 < s) (ht : 1 ≤ t) (hx : sqDist 0 x ≤ t) (hy : sqDist 0 y ≤ t)
    (o : Operation s x y μ D) :
    |∫ z, accepted s x y D z ∂μ| ≤ 8 * (2*r+1 : ℝ) * B * Real.sqrt t⁻¹ * scale4 s t := by
  let Z := fun z : Pair => |single s x y z.1| + |single s y x z.1|
  have i : Integrable Z μ := a.input.integrable_comp_of_integrable
    ((single_integrable hs ht x y hx hy).abs.add (single_integrable hs ht y x hy hx).abs)
  have f : ∀ᵐ z ∂μ, (∀ n, |pooled s n z| ≤ Z z) ∧
      ∀ᶠ n in atTop, pooled s n z = accepted s x y D z := by
    filter_upwards [o.success,a.input.quasiMeasurePreserving.ae (complete hs ht),
      a.output.ae (complete hs ht)] with z q m k
    by_cases e : z ∈ D
    · simp only [pool_none s z (q.1 e),abs_zero,accepted,e,↓reduceIte,
        eventually_true,and_true]
      intro _
      unfold Z
      positivity
    rw [show accepted s x y D z = _ from ite_eq_right e]
    exact Matches.pooled z (q.2 e) m k
  have lim : Tendsto (fun n => ∫ z, pooled s n z ∂μ) atTop
      (𝓝 (∫ z, accepted s x y D z ∂μ)) :=
    tendsto_integral_of_dominated_convergence Z
      (fun n => (a.pooled_bound h hs ht n).1.1) i
      (fun n => f.mono fun z hz => by rw [Real.norm_eq_abs]; exact hz.1 n)
      (f.mono fun _ hz => tendsto_const_nhds.congr' (hz.2.mono fun _ he => he.symm))
  exact le_of_tendsto lim.abs (Eventually.of_forall fun n => (a.pooled_bound h hs ht n).2)

end Marks
end Toth
