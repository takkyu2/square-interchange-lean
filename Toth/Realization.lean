module

public import Toth.Packing
public import Toth.EndpointMoment
public import Toth.Budget

/-! Local realization of the virtual transposition implies the exchange test in every window. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {s t B e : ℝ} {r : ℕ} {g : World → ℝ} {μ : Measure Pair}
  {x y : Site} {D : Set Pair} {F : Finset Site}

/-- The failure probability and the density cost can be controlled separately. -/
def Realizes (s t : ℝ) (x y : Site) (e : ℝ) : Prop :=
  ∃ (μ : Measure Pair) (g : World → ℝ) (D : Set Pair) (r : ℕ) (B : ℝ),
    Transfer s t μ g ∧ Local s t g r B ∧ Operation s x y μ D ∧
    μ.real D ≤ e^2 ∧ (2*r+1 : ℝ)*B*Real.sqrt t⁻¹ ≤ e

theorem Transfer.mean (a : Transfer s t μ g) {f : World → ℝ} (h : Integrable f (joint s t)) :
    ∫ z, f z.1 ∂μ = ∫ w, f w ∂joint s t := by
  conv_rhs =>
    rw [← a.input.map_eq, integral_map a.input.measurable.aemeasurable
      (by rw [a.input.map_eq]; exact h.1)]

theorem Transfer.failed (a : Transfer s t μ g) (hs : 0 < s) (ht : 1 ≤ t)
    (hx : sqDist 0 x ≤ t) (hy : sqDist 0 y ≤ t) (o : Operation s x y μ D)
    (he : 0 ≤ e) (hd : μ.real D ≤ e^2) :
    |(∫ w, delta s x y w ∂joint s t) * 2 - ∫ z, accepted s x y D z ∂μ| ≤
       2 * e * (16 * scale4 s t) := by
  let f := fun z : Pair => delta s x y z.1
  let k := D.indicator (1 : Pair → ℝ)
  obtain ⟨m,l⟩ := delta_bound hs ht x y hx hy
  have mf : MemLp f 2 μ := m.comp_measurePreserving a.input
  have mi : Integrable f μ := a.input.integrable_comp_of_integrable (m.integrable (by norm_num))
  have sq : ∫ z, f z ^ 2 ∂μ ≤ (16 * scale4 s t)^2 := (a.mean m.integrable_sq).le.trans l
  have hi : Integrable k μ :=
    (a.input.integrable_comp_of_integrable (integrable_const (1 : ℝ))).indicator o.measurable
  have eq : (fun z => k z ^ 2) = k := by
    ext z
    by_cases u : z ∈ D <;> simp [k,u]
  have mk : MemLp k 2 μ :=
    (memLp_two_iff_integrable_sq hi.1).mpr (by rw [eq];exact hi)
  have sm : ∫ z, k z ^ 2 ∂μ ≤ e^2 := by
    rw [eq,integral_indicator_one o.measurable]
    exact hd
  have prod : Integrable (fun z => k z * f z) μ := mk.integrable_mul mf
  have bound := cs_le mk mf he (mul_nonneg (by norm_num : (0:ℝ) ≤ 16)
    (scale4_pos s ht).le) sm sq
  have m' : ∫ z, f z ∂μ = ∫ w, delta s x y w ∂joint s t :=
    a.mean (m.integrable (by norm_num))
  have u : accepted s x y D = fun z => 2 * (f z - k z * f z) := by
    ext z
    by_cases e : z ∈ D <;> simp [k,f,accepted,e]
  rw [u,integral_const_mul,integral_sub mi prod,m',show ∀ a b : ℝ, a*2-2*(a-b) = 2*b by
      intro _ _; ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (by norm_num)

theorem Realizes.estimate (a : Realizes s t x y e) (hs : 0 < s) (ht : 1 ≤ t)
    (hx : sqDist 0 x ≤ t) (hy : sqDist 0 y ≤ t) (he : 0 ≤ e) :
    |∫ w, delta s x y w ∂joint s t| ≤ 20 * e * scale4 s t := by
  obtain ⟨μ,g,D,r,B,b,h,o,hd,hb⟩ := a
  obtain ⟨f,k⟩ := abs_le.mp (b.failed hs ht hx hy o he hd)
  obtain ⟨u,v⟩ := abs_le.mp (b.pooled_limit h hs ht hx hy o)
  have l := mul_le_mul_of_nonneg_right hb (scale4_pos s ht).le
  rw [abs_le]
  constructor <;> linarith only [l,f,k,u,v]

theorem Occupation.exchange (a : Occupation s t F e) (hs : 0 < s) (ht : 1 ≤ t)
    (op : ∀ x ∈ F, ∀ y ∈ F, Realizes s t x y e) :
    |∫ w, deltaMean s F w ∂joint s t| ≤ 20 * e * scale4 s t := by
  have i (x : Site) (hx : x ∈ F) (y : Site) (hy : y ∈ F) :
      Integrable (delta s x y) (joint s t) :=
    (delta_bound hs ht x y (a.inside x hx) (a.inside y hy)).1.integrable (by norm_num)
  have f : deltaMean s F = avg F (fun x => avg F (delta s x)) := rfl
  rw [f,avg_integral fun x hx => avg_integrable (i x hx)]
  apply (abs_expect F _).trans
  apply Finset.expect_le a.points
  intro x hx
  rw [avg_integral (i x hx)]
  apply (abs_expect F _).trans
  exact Finset.expect_le a.points fun y hy =>
    (op x hx y hy).estimate hs ht (a.inside x hx) (a.inside y hy) a.pos.le

/-- Remaining marked-window inputs. Neither an estimate on a derivative nor a limiting
probability is assumed. The widths can be chosen independently in each band. -/
def Tests (s : ℝ) (K : ℕ → ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Budget K e ∧ ∀ᶠ j : ℕ in atTop,
    ∀ t ∈ Icc (2^(j+1) : ℝ) (2^(j+2)), ∃ F : Finset Site,
      Occupation s t F (e j) ∧ ∀ x ∈ F, ∀ y ∈ F, Realizes s t x y (e j)

theorem Tests.windows {K : ℕ → ℝ} (u : Tests s K) (hs : 0 < s) : Windows s K := by
  obtain ⟨e,k,v⟩ := u
  refine ⟨_,k.mul (by norm_num : (0 : ℝ) < 145),?_⟩
  filter_upwards [v] with j hj
  intro t ht
  have ht' : 1 ≤ t := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans ht.1
  obtain ⟨F,a,b⟩ := hj t ht
  exact ⟨F,a.window hs ht' le_rfl ((a.exchange hs ht' b).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) a.pos.le)
      (scale4_pos s ht').le))⟩

end Marks
end Toth
