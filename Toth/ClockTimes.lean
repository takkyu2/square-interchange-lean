module

public import Toth.PoissonInputs
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Function.Floor

/-! No ties, and eventual order separation on every fixed finite set of ticks. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Slots

theorem clock_times (s : ℝ) : MeasurePreserving (fun c : Clock => c.2)
    (clockLaw s) (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)) :=
  ⟨measurable_snd,by simp [clockLaw,Measure.map_snd_prod]⟩

theorem clock_stamp (s : ℝ) (i : ℕ) :
    MeasurePreserving (fun c : Clock => c.2 i) (clockLaw s) volume :=
  (measurePreserving_eval_infinitePi _ i).comp (clock_times s)

theorem eval_pair {A Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {a b : A} (h : a ≠ b) :
    MeasurePreserving (fun x : A → Ω => (x a,x b))
      (Measure.infinitePi fun _ : A => P) (P.prod P) :=
  ⟨by fun_prop,Measure.infinitePi_map_eval_prod h⟩

theorem no_collision {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → unitInterval} (hf : Measurable f) (hg : MeasurePreserving g P volume) :
    ∀ᵐ z ∂P.prod P, f z.1 ≠ g z.2 := by
  have hm : MeasurableSet {z : Ω × Ω | ¬ f z.1 ≠ g z.2} := by
    simp only [not_not]
    exact ((hf.comp measurable_fst).eq (hg.measurable.comp measurable_snd)).setOf
  rw [ae_iff,Measure.prod_apply hm]
  have he (x : Ω) : P (Prod.mk x ⁻¹' {z : Ω × Ω | ¬ f z.1 ≠ g z.2}) = 0 := by
    have eq : Prod.mk x ⁻¹' {z : Ω × Ω | ¬ f z.1 ≠ g z.2} = g ⁻¹' {f x} := by
      ext y
      simp [eq_comm]
    rw [eq,← Measure.map_apply hg.measurable (measurableSet_singleton _),
      hg.map_eq, measure_singleton]
  simp_rw [he]
  simp

def time (c : Layer) (t : Tick) : unitInterval := (c t.1).2 t.2

theorem distinct_time (s : ℝ) (t u : Tick) (h : t ≠ u) :
    ∀ᵐ c ∂layerLaw s, time c t ≠ time c u := by
  obtain ⟨e,i⟩ := t
  obtain ⟨a,j⟩ := u
  by_cases he : e = a
  · subst a
    have hij : i ≠ j := fun e' => h (by rw [e'])
    have hu : ∀ᵐ z ∂(volume : Measure unitInterval).prod volume, z.1 ≠ z.2 :=
      no_collision measurable_id (MeasurePreserving.id _)
    have h₁ := (eval_pair volume hij).quasiMeasurePreserving.ae hu
    have h₂ := (clock_times s).quasiMeasurePreserving.ae h₁
    exact (measurePreserving_eval_infinitePi (fun _ : Edge => clockLaw s) e).quasiMeasurePreserving.ae h₂
  exact (eval_pair (clockLaw s) he).quasiMeasurePreserving.ae
    (no_collision (clock_stamp s i).measurable (clock_stamp s j))

theorem no_ties (s : ℝ) : ∀ᵐ c ∂layerLaw s, Function.Injective (time c) := by
  have h : ∀ᵐ c ∂layerLaw s, ∀ t u, t ≠ u → time c t ≠ time c u := by
    refine ae_all_iff.mpr fun t => ae_all_iff.mpr fun u => ?_
    by_cases ht : t = u
    · simp [ht]
    exact (distinct_time s t u ht).mono fun _ he _ => he
  exact h.mono fun c he t u e => by_contra fun ht => he t u ht e

/-- n ordinary slots plus the right endpoint, also for n = 0. -/
def bin (n : ℕ) (t : unitInterval) : Fin (n+1) :=
  ⟨⌊(n : ℝ) * (t : ℝ)⌋₊,Nat.lt_succ_of_le (by
    have h := (Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) t.property.1)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) t.property.2)
    exact_mod_cast h)⟩

theorem measurable_bin (n : ℕ) : Measurable (bin n) := by
  have hm : Measurable (fun t : unitInterval => ⌊(n:ℝ) * (t:ℝ)⌋₊) :=
    (measurable_const.mul measurable_subtype_coe).nat_floor
  exact measurable_to_countable' fun i =>
    ((measurableSet_singleton i.val).preimage hm).congr (by ext t; simp [bin,Fin.ext_iff])

theorem bin_separates {t u : unitInterval} (h : t < u) :
    ∀ᶠ n in atTop, bin n t < bin n u := by
  have htu : 0 < (u:ℝ) - (t:ℝ) := sub_pos.mpr h
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ((u:ℝ) - (t:ℝ)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have he := (div_lt_iff₀ htu).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hh : ((bin n t).val : ℝ) < ((bin n u).val : ℝ) := by
    dsimp [bin]
    linarith only [he,Nat.lt_floor_add_one ((n:ℝ)*u),
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) t.property.1)]
  exact Nat.cast_lt.mp hh

theorem separate (c : Layer) (F : Finset Edge) :
    ∀ᶠ n in atTop, ∀ t ∈ ticks F c, ∀ u ∈ ticks F c, time c t < time c u →
      bin n (time c t) < bin n (time c u) := by
  refine (eventually_all_finset _).mpr fun t _ => (eventually_all_finset _).mpr fun u _ => ?_
  by_cases h : time c t < time c u
  · exact (bin_separates h).mono fun _ h' _ => h'
  simp [h]

end Slots
end Toth
