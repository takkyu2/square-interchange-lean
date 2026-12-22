module

public import Toth.Series
public import Toth.Reversal
public import Mathlib.Probability.Distributions.Bernoulli

/-! Independent Bernoulli marks, read only before the first return to the root. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

abbrev Mask := Site → Bool
abbrev World := Sample × Mask

def parameter (t : ℝ) : unitInterval := ⟨max 0 (min 1 t⁻¹),le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem param {t : ℝ} (ht : 1 ≤ t) : (parameter t : ℝ) = t⁻¹ :=
  (max_eq_right (le_min zero_le_one (inv_nonneg.mpr (zero_le_one.trans ht)))).trans
    (min_eq_right (inv_le_one_of_one_le₀ ht))

def coin (t : ℝ) := bernoulliMeasure true false (parameter t)
def fieldLaw (t : ℝ) := Measure.infinitePi fun _ : Site => coin t
def joint (s t : ℝ) := (law s).prod (fieldLaw t)

instance (t : ℝ) : IsProbabilityMeasure (coin t) := by unfold coin; infer_instance
instance (t : ℝ) : IsProbabilityMeasure (fieldLaw t) := by unfold fieldLaw; infer_instance
instance (s t : ℝ) : IsProbabilityMeasure (joint s t) := by unfold joint; infer_instance

def prob (t : ℝ) (b : Bool) := if b then t⁻¹ else 1-t⁻¹

theorem prob_nonneg {t : ℝ} (ht : 1 ≤ t) (b : Bool) : 0 ≤ prob t b := by
  unfold prob
  split
  · exact inv_nonneg.mpr (zero_le_one.trans ht)
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)

theorem coin_prob {t : ℝ} (ht : 1 ≤ t) (b : Bool) : (coin t).real {b} = prob t b := by
  rw [coin,bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  cases b <;> simp [prob,param ht]

theorem field_pattern {t : ℝ} (ht : 1 ≤ t) (F : Finset ℕ) (a : ℕ → Site)
    (ha : InjOn a F) (b : ℕ → Bool) :
    (fieldLaw t).real {ξ | ∀ j ∈ F, ξ (a j) = b j} = ∏ j ∈ F, prob t (b j) := by
  let v := fun x => b (invFunOn a F x)
  have h (i : ℕ) (hi : i ∈ F) : v (a i) = b i :=
    congrArg b (ha.leftInvOn_invFunOn hi)
  have eq : {ξ : Mask | ∀ j ∈ F, ξ (a j) = b j} =
      (↑(F.image a) : Set Site).pi (fun x => {v x}) := by
    ext ξ
    simp only [Set.mem_pi,Finset.mem_coe,Finset.mem_image,mem_ofPred_eq,mem_singleton_iff]
    exact ⟨fun r _ ⟨j,hj,e⟩ => e ▸ (r j hj).trans (h j hj).symm,fun r j hj =>
      (r _ ⟨j,hj,rfl⟩).trans (h j hj)⟩
  rw [eq,measureReal_def,fieldLaw,Measure.infinitePi_pi _ (fun x _ => measurableSet_singleton _),
    ENNReal.toReal_prod,Finset.prod_image ha]
  exact Finset.prod_congr rfl fun i hi => by rw [h i hi,← measureReal_def,coin_prob ht]

variable {π ρ : Site → Site} {ξ : Mask} {x y : Site} {n m : ℕ} {b : Bool}

theorem long_distinct (hf : Injective π) (hl : Long π x n) :
    InjOn (fun i => π^[i] x) (↑(Finset.range (n+1)) : Set ℕ) := by
  have l {i j : ℕ} (hj : j < n+1) (h : i < j) (e : π^[i] x = π^[j] x) : False := by
    have he : j = i + (j-i-1+1) := by omega
    conv_rhs at e => rw [he,iterate_add_apply]
    exact hl (j-i-1) (by omega) ((hf.iterate i) e.symm)
  intro i hi j hj e
  rcases lt_trichotomy i j with h|h|h
  · exact (l (Finset.mem_range.mp hj) h e).elim
  · exact h
  exact (l (Finset.mem_range.mp hi) h e.symm).elim

def First (π : Site → Site) (ξ : Mask) (x : Site) (b : Bool) (n : ℕ) : Prop :=
  Long π x (n+1) ∧ ξ x = b ∧ (∀ i < n, ξ (π^[i+1] x) = false) ∧ ξ (π^[n+1] x) = true

theorem First.unique (h : First π ξ x b n) (k : First π ξ x b m) : n = m := by
  rcases lt_trichotomy n m with e|e|e
  · exact (Bool.false_ne_true ((k.2.2.1 _ e).symm.trans h.2.2.2)).elim
  · exact e
  exact (Bool.false_ne_true ((h.2.2.1 _ e).symm.trans k.2.2.2)).elim

theorem first_prob {t : ℝ} (ht : 1 ≤ t) (hf : Injective π) (hl : Long π x (n+1))
    (b : Bool) : (fieldLaw t).real {ξ | First π ξ x b n} =
      prob t b * (1-t⁻¹)^n * t⁻¹ := by
  let v := fun j : ℕ => if j = n+1 then true else if j = 0 then b else false
  have eq : {ξ | First π ξ x b n} =
      {ξ : Mask | ∀ i ∈ Finset.range (n+1+1), ξ (π^[i] x) = v i} := by
    ext ξ
    simp only [First,hl,true_and,mem_ofPred_eq,Finset.mem_range]
    constructor
    · rintro ⟨h,q,d⟩ (_|i) l
      · simp [v,h]
      by_cases hi : i = n
      · simpa [v,hi] using d
      simpa [v,hi] using q i (by omega)
    intro h
    refine ⟨by simpa [v] using h 0 (by omega),fun i hi => ?_,by simpa [v] using h (n+1) (by omega)⟩
    simpa [v,hi.ne] using h (i+1) (by omega)
  rw [eq,field_pattern ht _ _ (long_distinct hf hl),Finset.prod_range_succ,Finset.prod_range_succ']
  have h (i : ℕ) (hi : i ∈ Finset.range n) : prob t (v (i+1)) = 1-t⁻¹ := by
    simp [v,(Finset.mem_range.mp hi).ne,prob]
  rw [Finset.prod_congr rfl h,Finset.prod_const,Finset.card_range]
  simp [v,prob,mul_comm]

def point (π : Site → Site) (ξ : Mask) (x : Site) (b : Bool) :=
  if h : ∃ n, First π ξ x b n then π^[h.choose+1] x else x

theorem First.point_eq (h : First π ξ x b n) : point π ξ x b = π^[n+1] x := by
  let w : ∃ i, First π ξ x b i := ⟨n,h⟩
  rw [point,dite_eq_left w,w.choose_spec.unique h]

theorem First.moved (h : First π ξ x b n) : point π ξ x b ≠ x := by
  rw [h.point_eq]
  exact h.1 n (by omega)

theorem moved_iff : point π ξ x b ≠ x ↔ ∃ n, First π ξ x b n := by
  constructor
  · contrapose!
    exact fun h => dite_eq_right (not_exists.mpr h)
  exact fun ⟨_,h⟩ => h.moved


variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Site → Site} {α : Ω → Mask}

theorem measurable_bit (ma : Measurable α) {v : Ω → Site} (mv : Measurable v) :
    Measurable (fun w => α w (v w)) :=
  (measurable_from_prod_countable_left (f := fun z : Mask × Site => z.1 z.2)
    fun x => measurable_pi_apply x).comp (ma.prodMk mv)

theorem first_meas (mf : ∀ x, Measurable fun ω => f ω x) (ma : Measurable α)
    (x : Site) (b : Bool) (n : ℕ) : Measurable (fun ω => First (f ω) (α ω) x b n) :=
  (measurableSet_setOfPred.mp (measurable_long mf x (n+1))).and
    ((ma.eval.eq_const b).and ((Measurable.forall fun i => measurable_const.imp
      ((measurable_bit ma (measurable_iterate mf x (i+1))).eq_const false)).and
        ((measurable_bit ma (measurable_iterate mf x (n+1))).eq_const true)))

theorem point_meas (mf : ∀ x, Measurable fun ω => f ω x) (ma : Measurable α)
    (x : Site) (b : Bool) : Measurable fun ω => point (f ω) (α ω) x b := by
  apply measurable_to_countable'
  intro y
  have eq (w : Ω) : point (f w) (α w) x b = y ↔
      ((¬ ∃ i, First (f w) (α w) x b i) ∧ x = y) ∨
        ∃ i, First (f w) (α w) x b i ∧ (f w)^[i+1] x = y := by
    constructor
    · intro h
      by_cases e : ∃ i, First (f w) (α w) x b i
      · obtain ⟨i,hi⟩ := e
        exact .inr ⟨i,hi,hi.point_eq.symm.trans h⟩
      exact .inl ⟨e,by simpa [point,e] using h⟩
    rintro (⟨he,rfl⟩ | ⟨i,h,k⟩)
    · exact dite_eq_right he
    exact h.point_eq.trans k
  change MeasurableSet {w | point (f w) (α w) x b = y}
  simp_rw [eq]
  exact (((Measurable.exists (first_meas mf ma x b)).not.and measurable_const).or
    (Measurable.exists fun i => (first_meas mf ma x b i).and
      ((measurable_iterate mf x _).eq_const y))).setOf

def forward (s : ℝ) (b : Bool) (x : Site) (w : World) :=
  point (plane s w.1) w.2 x b

def flip (s : ℝ) (w : World) : World := (Reversal.backward s w.1,w.2)

def previous (s : ℝ) (b : Bool) (x : Site) := forward s b x ∘ flip s

theorem measure_flip (s t : ℝ) : MeasurePreserving (flip s) (joint s t) (joint s t) :=
  (Reversal.measure_backward s).prod (MeasurePreserving.id _)

@[fun_prop] theorem measurable_forward (s : ℝ) (b : Bool) (x : Site) :
    Measurable (forward s b x) :=
  point_meas (fun y => (measurable_plane s y).comp measurable_fst) measurable_snd x b

@[fun_prop] theorem measurable_previous (s : ℝ) (b : Bool) (x : Site) :
    Measurable (previous s b x) :=
  (measurable_forward s b x).comp (measure_flip s 1).measurable

end Marks
end Toth
