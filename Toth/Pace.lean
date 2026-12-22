module

public import Toth.FirstExcess

/-! Control of the number of jumps for all starts and all distinct prefixes in one event. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Trace
namespace Pace

open Real Function

theorem mean_ordinal (r : ℝ≥0) (i : ℕ) (e : Edge) :
    ∑' k : ℕ, tilted r {ω | k < (ω i e).1} = ENNReal.ofReal (r:ℝ) := by
  let E (k : ℕ) := {ω : Sample | k < (ω i e).1}
  have m (k : ℕ) : MeasurableSet (E k) :=
    measurableSet_lt measurable_const ((measurable_pi_apply e).comp (measurable_pi_apply i)).fst
  have hp : MeasurePreserving (fun c : Clock => c.1)
      ((poissonMeasure r).prod uniforms) (poissonMeasure r) :=
    ⟨measurable_fst,by simp [Measure.map_fst_prod]⟩
  have mp : MeasurePreserving (fun ω : Sample => (ω i e).1) (tilted r) (poissonMeasure r) :=
    (hp.comp (measurePreserving_eval_infinitePi
      (fun _ : Edge => (poissonMeasure r).prod uniforms) e)).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ =>
        Measure.infinitePi fun _ : Edge => (poissonMeasure r).prod uniforms) i)
  have t (ω : Sample) : (∑' k : ℕ, (E k).indicator (1 : Sample → ℝ≥0∞) ω) = ↑(ω i e).1 := by
    rw [tsum_eq_sum (s := Finset.range (ω i e).1)
      (fun k h => Set.indicator_of_notMem (fun v => h (Finset.mem_range.mpr v)) _)]
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞))
      (fun k hk => Set.indicator_of_mem (s := E k) (a := ω) (Finset.mem_range.mp hk) (1 : Sample → ℝ≥0∞))]
    simp
  have hs := count_sum_poisson r
  have hi : Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa using hs.summable
  have he : (∫ n, (n:ℝ) ∂poissonMeasure r) = (r:ℝ) := by
    rw [integral_poissonMeasure]
    simpa only [smul_eq_mul] using hs.tsum_eq
  have k := lintegral_tsum (μ := tilted r) (f := fun j => (E j).indicator (1 : Sample → ℝ≥0∞))
    (fun j => (measurable_one.indicator (m j)).aemeasurable)
  simp_rw [t,lintegral_indicator_one (m _)] at k
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Nat.cast_nonneg _)]
  simp only [ENNReal.ofReal_natCast]
  exact k.symm.trans (mp.lintegral_comp (f := fun n => (n:ℝ≥0∞)) (by fun_prop))

variable {s a : ℝ} {i : ℕ}

theorem one_edge (h : 0 < a) (hi : i < pieces s) (x : Site) (e : Edge) (B : ℝ) :
    law s (⋃ k, exceeds s a B (x,i,some (e,k))) ≤
      ENNReal.ofReal (exp (-B)) * ENNReal.ofReal (boost (rate s) a:ℝ) := by
  apply (measure_iUnion_le _).trans
  rw [← mean_ordinal _ i e,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => (short_read (p := (x,i,some (e,k))) h hi B).trans ?_
  exact mul_le_mul_right (measure_mono (fun _ hv => (hv (e,k) rfl).2)) _

def atSite (s a B : ℝ) (x : Site) (i : ℕ) : Set Sample :=
  {ω | ∃ v, ω ∈ exceeds s a B (x,i,v)}

theorem site_bound (h : 0 < a) (hi : i < pieces s) (x : Site) (B : ℝ) :
    law s (atSite s a B x i) ≤ ENNReal.ofReal (exp (-B)) *
      (1 + 4 * ENNReal.ofReal (boost (rate s) a:ℝ)) := by
  let E (d : Dir) := ⋃ k, exceeds s a B (x,i,some (leg x d,k))
  have e : atSite s a B x i ⊆ exceeds s a B (x,i,none) ∪ ⋃ d, E d := by
    rintro ω ⟨_|⟨e,k⟩,g⟩
    · exact .inl g
    have z : adjacent x e := by
      obtain ⟨_,w,_⟩ := g
      exact (w.1 (e,k) rfl).1
    obtain ⟨d,_,q⟩ := Finset.mem_image.mp (near_mem (p := (x,i,some (e,k))) z)
    have t : leg x d = e := (Prod.mk.inj q).2
    exact .inr (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨k,by rwa [t]⟩⟩)
  refine (measure_mono e).trans ((measure_union_le _ _).trans ?_)
  rw [mul_add]
  apply add_le_add
  · exact (short_read h hi B).trans (mul_le_mul_right prob_le_one _)
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum (fun d _ => one_edge h hi x (leg x d) B)).trans
  simp [Dir,mul_left_comm]

def exceptional (s a B : ℝ) (S : Finset Site) : Set Sample :=
  {ω | ∃ p : Point, p.1 ∈ S ∧ p.2.1 < pieces s ∧ ω ∈ exceeds s a B p}

theorem over_all (h : 0 < a) (B : ℝ) (S : Finset Site) :
    (law s).real (exceptional s a B S) ≤
      S.card * pieces s * (1 + 4 * (boost (rate s) a:ℝ)) * exp (-B) := by
  have sb : exceptional s a B S ⊆
      ⋃ x ∈ S, ⋃ i ∈ Finset.range (pieces s), atSite s a B x i := by
    rintro ω ⟨p,hx,hi,k⟩
    exact mem_biUnion hx (mem_biUnion (Finset.mem_range.mpr hi) ⟨p.2.2,k⟩)
  have le := (measure_mono (μ := law s) sb).trans ((measure_biUnion_finset_le ..).trans
    (Finset.sum_le_sum fun x _ => (measure_biUnion_finset_le ..).trans
      (Finset.sum_le_sum fun i hi => site_bound h (Finset.mem_range.mp hi) x B)))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at le
  apply (ENNReal.toReal_mono (by finiteness) le).trans
  have e : (4:ℝ≥0∞) * ENNReal.ofReal (boost (rate s) a:ℝ) ≠ ∞ := by finiteness
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_add ENNReal.one_ne_top e,
    ENNReal.toReal_ofReal (NNReal.coe_nonneg _),ENNReal.toReal_one,ENNReal.toReal_ofNat]
  exact le_of_eq (by ring)


def Temperate (s C B : ℝ) (S : Finset Site) (ω : Sample) : Prop :=
  ∀ p : Point, p.1 ∈ S → p.2.1 < pieces s → ∀ l : List Point,
    Valid ω p → (p::l).IsChain (Hop s ω) → l.Nodup →
      (l.length:ℝ) ≤ C * (laps l + 1 + B)

theorem simultaneous (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℝ, 0 ≤ B → ∀ S : Finset Site,
      (law s).real {ω | ¬Temperate s C B S ω} ≤ C * S.card * exp (-B) := by
  obtain ⟨a,ha,hm⟩ := margin_pos s hs
  let d := (pieces s : ℝ) * (1 + 4 * (boost (rate s) a:ℝ))
  let C := max (max 1 d) ((1 + a * pieces s)/margin s a)
  refine ⟨C,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro B hB S
  have sub : {ω | ¬Temperate s C B S ω} ⊆ exceptional s a B S := by
    intro ω h
    by_contra no
    apply h
    intro p m i l v t k
    have g : margin s a * (l.length + 1) < B + a * pieces s * (laps l + 1) :=
      lt_of_not_ge (fun w => no ⟨p,m,i,l,⟨v,t⟩,k,w⟩)
    have e : (1 + a * pieces s) / margin s a ≤ C := le_max_right _ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e (by positivity))
    rw [div_mul_eq_mul_div,le_div_iff₀ hm]
    linarith [mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg (pieces s))) hB,
      Nat.cast_nonneg (α := ℝ) (laps l)]
  apply ((measureReal_mono sub).trans (over_all ha B S)).trans
  have cd : d ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  rw [mul_assoc (S.card:ℝ),mul_comm (S.card:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cd (by positivity)) (exp_pos _).le


end Pace
end Trace
end Toth
