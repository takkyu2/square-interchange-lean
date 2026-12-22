module

public import Toth.ClockPlan
public import Toth.Comparison

/-! Realizing a dominated transition table on countably many records, including zero-probability rows. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Function Set

namespace Toth
namespace Records

open scoped ENNReal

variable {D : Type*} [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → D}

theorem rows (μ : Measure Ω) (hf : Measurable f) (L : D → ℝ≥0∞) :
    ∫⁻ w, L (f w) ∂μ = ∑' i, L i * weight μ f i := by
  rw [← lintegral_map (measurable_of_countable L) hf,lintegral_countable']
  exact tsum_congr fun i => by rw [Measure.map_apply hf (measurableSet_singleton _),weight]

def factor (p : D → ℝ≥0∞) (a : D → D → ℝ≥0∞) (i j : D) :=
  a i j / (p i * p j)

variable {p : D → ℝ≥0∞} {a : D → D → ℝ≥0∞} {B : ℝ≥0∞}

structure Table (p : D → ℝ≥0∞) (a : D → D → ℝ≥0∞) (B : ℝ≥0∞) : Prop where
  input : ∀ i, ∑' j, a i j ≤ p i
  output : ∀ j, ∑' i, a i j ≤ B * p j

namespace Table

variable (h : Table p a B)

include h

omit [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D] in
theorem zero_left (i j : D) (hi : p i = 0) : a i j = 0 := by
  have u := (le_tsum (a i) j).trans (h.input i)
  rwa [hi,nonpos_iff_eq_zero] at u

omit [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D] in
theorem zero_right (i j : D) (hj : p j = 0) : a i j = 0 := by
  have u := (le_tsum (fun i => a i j) i).trans (h.output j)
  rwa [hj,mul_zero,nonpos_iff_eq_zero] at u

omit [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D] in
theorem mass (hp : ∀ i, p i ≠ ∞) (i j : D) :
    factor p a i j * p j * p i = a i j := by
  by_cases e : p i = 0
  · simp [e,h.zero_left i j e]
  by_cases k : p j = 0
  · simp [k,h.zero_right i j k]
  rw [factor,mul_assoc,mul_comm (p j),ENNReal.div_mul_cancel (mul_ne_zero e k)
    (ENNReal.mul_ne_top (hp _) (hp _))]

omit [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D] in
theorem row (hp : ∀ i, p i ≠ ∞) (i : D) :
    ∑' j, factor p a i j * p j ≤ 1 := by
  by_cases e : p i = 0
  · simp [factor,h.zero_left i _ e]
  rw [← ENNReal.mul_le_mul_iff_left e (hp _),one_mul,← ENNReal.tsum_mul_right]
  simp only [h.mass hp]
  exact h.input _

omit [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D] in
theorem column (hp : ∀ i, p i ≠ ∞) (j : D) :
    ∑' i, factor p a i j * p i ≤ B := by
  by_cases e : p j = 0
  · simp [factor,h.zero_right _ j e]
  rw [← ENNReal.mul_le_mul_iff_left e (hp _),← ENNReal.tsum_mul_right]
  have u (i : D) : factor p a i j * p i * p j = a i j := by
    rw [mul_right_comm,h.mass hp]
  simp only [u]
  exact h.output _

end Table

def density (μ : Measure Ω) (f : Ω → D) (a : D → D → ℝ≥0∞) (z : Ω × Ω) :=
  factor (weight μ f) a (f z.1) (f z.2)

theorem density_meas (μ : Measure Ω) (hf : Measurable f) (a : D → D → ℝ≥0∞) :
    Measurable (density μ f a) := by
  have m := (measurable_of_countable (uncurry (factor (weight μ f) a))).comp
    ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd))
  exact m

variable [IsProbabilityMeasure μ]

theorem density_total (hf : Measurable f) (h : Table (weight μ f) a B) :
    ∫⁻ z, density μ f a z ∂μ.prod μ = ∑' i, ∑' j, a i j := by
  rw [lintegral_prod _ (density_meas μ hf a).aemeasurable]
  let p := weight μ f
  let l := fun i => ∑' j, factor p a i j * p j
  have e (w : Ω) : (∫⁻ u, density μ f a (w,u) ∂μ) = l (f w) :=
    rows μ hf (factor p a (f w))
  simp_rw [e]
  rw [rows μ hf l]
  apply tsum_congr
  intro i
  unfold l
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun j => h.mass (fun _ => measure_ne_top _ _) _ _

variable {s t C δ e : ℝ} {x y : Site} {r : Sample → D} {J : Finset Edge} {W : Finset Site}

def Correct (s : ℝ) (x y : Site) (J : Finset Edge) (W : Finset Site)
    (r : Sample → D) (a : D → D → ℝ≥0∞) : Prop :=
  ∀ᵐ z ∂pairLaw s, a (r z.1) (r z.2) ≠ 0 → ∀ ξ ∈ Marks.dark W, ∀ d,
    Marks.point (plane s (replace J z.1 z.2)) ξ d true =
    Marks.point (Marks.switched (plane s z.1) x y) ξ d true

theorem Table.plan (h : Table (weight (law s) r) a (ENNReal.ofReal C))
    (m : Measurable r) (l : OnEdges J r) (b : 1 ≤ C) (xy : x ∈ W ∧ y ∈ W)
    (k : Correct s x y J W r a) :
    Marks.Plan s x y J W (density (law s) r a) C := by
  let p := weight (law s) r
  have hp (i : D) : p i ≠ ∞ := measure_ne_top _ _
  refine ⟨⟨?_,?_⟩,density_meas _ m _,?_,b,?_,xy,?_⟩
  · intro ζ ω ω' e
    simp only [density,l ω ω' e]
  · intro ω ζ ζ' e
    simp only [density,l ζ ζ' e]
  · intro ω
    exact (rows (law s) m (factor p a (r ω))).le.trans (h.row hp (r ω))
  · intro ζ
    exact (rows (law s) m (fun i => factor p a i (r ζ))).le.trans (h.column hp (r ζ))
  filter_upwards [k] with z hz
  intro u
  exact hz (fun e => u (by simp [density,factor,e]))

theorem Table.realize (h : Table (weight (law s) r) a (ENNReal.ofReal C))
    (m : Measurable r) (l : OnEdges J r) (b : 1 ≤ C) (xy : x ∈ W ∧ y ∈ W)
    (k : Correct s x y J W r a) (ht : 1 ≤ t)
    {R : ℕ} (loc : ∀ i ∈ J, i.1 ∈ square R)
    (p : 0 ≤ δ) (mass : 1 ≤ (∑' i, ∑' j, a i j) + ENNReal.ofReal δ)
    (err : W.card * t⁻¹ + δ ≤ e^2)
    (cost : (2*(2*R:ℕ)+1 : ℝ)*C*Real.sqrt t⁻¹ ≤ e) :
    Marks.Realizes s t x y e :=
  (h.plan m l b xy k).realize ht loc p (by rw [pairLaw,density_total m h];exact mass) err cost

omit [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D] in
theorem of_recoverable {I T : Type*} (code : D → T) (out : D → Finset I)
    (m : D → I → D → ℝ≥0∞) (p : D → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ i, ∑' j, ∑' k, m j k i ≤ p i)
    {N : ℕ} (n : ∀ j, (out j).card ≤ N)
    (support : ∀ i j k, m j k i ≠ 0 → k ∈ out j ∧ code i = code j)
    (price : ∀ i j k, m j k i ≠ 0 → m j k i ≤ B * p j)
    (recover : ∀ i i' j k, code i = code i' → m j k i ≠ 0 → m j k i' ≠ 0 → i = i') :
    Table p (fun i j => ∑' k, m j k i) (N * B) := by
  refine ⟨h,fun j => ?_⟩
  rw [tsum_comm]
  have c (k : I) : ∑' i, m j k i ≤ B * p j := by
    by_cases z : ∀ i, m j k i = 0
    · simp [z]
    push Not at z
    obtain ⟨i,hi⟩ := z
    rw [tsum_eq_single i]
    · exact price _ _ _ hi
    intro i' hne
    by_contra hi'
    exact hne (recover i' i j k ((support _ _ _ hi').2.trans
      (support _ _ _ hi).2.symm) hi' hi)
  rw [tsum_eq_sum (s := out j),mul_assoc]
  · apply (Finset.sum_le_sum fun k (_ : k ∈ out j) => c k).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.mpr (n _)) _
  intro k hk
  have e (i : D) : m j k i = 0 := by_contra fun h => hk (support _ _ _ h).1
  simp only [e,tsum_zero]

omit [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D] in
theorem three_table {I U O T : Type*} {cell : I → U} {keep : I → Bool}
    {x y : I ⊕ O} {w : D → I → I ⊕ O} {p : D → ℝ≥0∞} {C H : ℝ≥0∞}
    (code : D → T) (hw : Injective fun d => (code d,w d))
    (m : D → (I ⊕ O) → D → ℝ≥0∞)
    (input : ∀ i, ∑' j, ∑' k, m j k i ≤ p i)
    (hm : ∀ j k i, m j k i ≤ H * p i)
    (hs : ∀ i j k, m j k i ≠ 0 → Wiring.Paid cell keep x y k w p C i j)
    (out : D → Finset (I ⊕ O))
    (support : ∀ i j k, m j k i ≠ 0 → k ∈ out j ∧ code i = code j)
    {N : ℕ} (n : ∀ j, (out j).card ≤ N) :
    Table p (fun i j => ∑' k, m j k i) (N * (H * C^3)) := by
  apply of_recoverable code out m p _ input n support
  · intro i j k h
    rw [mul_assoc]
    exact (hm j k i).trans (mul_le_mul_right (hs i j k h).cost _)
  intro i i' j k h a b
  exact hw (Prod.ext h ((hs _ _ _ a).three.recover (hs _ _ _ b).three))

end Records
end Toth
