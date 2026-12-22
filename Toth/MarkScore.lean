module

public import Toth.MarkGap
public import Toth.MarkedOrbits

/-! The marked-interval identity for the spatial derivative score, directly in infinite volume. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

variable {s t : ℝ}

theorem active_meas (s : ℝ) (x : Site) : MeasurableSet {w | active s x w} :=
  (((measurable_previous s false x).eq_const x).not.and
    ((measurable_forward s false x).eq_const x).not).setOf

def z (s : ℝ) (x : Site) (w : World) : ℝ := if active s x w then 1 else 0
def density (s t : ℝ) := (joint s t).real {w | active s 0 w}

theorem measurable_z (s : ℝ) (x : Site) : Measurable (z s x) :=
  Measurable.ite (active_meas s x) measurable_const measurable_const

theorem density_eq (s t : ℝ) : ∫ w, z s 0 w ∂joint s t = density s t := by
  have eq : z s 0 = {w | active s 0 w}.indicator (1 : World → ℝ) := by
    ext w; simp [z,indicator]
  rw [eq,integral_indicator_one (active_meas s 0),density]

theorem density_le (s t : ℝ) : density s t ≤ 1 := measureReal_le_one

theorem infinite_sees (hs : 0 < s) (ht : 1 ≤ t) :
    ∀ᵐ w ∂joint s t, InfiniteAt (plane s w.1) 0 → Seen (plane s w.1) w.2 0 := by
  have hm : Measurable fun w : World => Seen (plane s w.1) w.2 0 :=
    Measurable.exists fun i => (measurable_bit measurable_snd
      ((measurable_pos s i).comp measurable_fst)).eq_const true
  have hi : Measurable fun w : World => InfiniteAt (plane s w.1) 0 :=
    measurableSet_setOfPred.mp ((measurable_infinite _ _).preimage measurable_fst)
  refine (Measure.ae_prod_iff_ae_ae (hi.imp hm).setOf).mpr ?_
  filter_upwards [(construction s hs).2.2] with ω hw
  by_cases e : InfiniteAt (plane s ω) 0
  · exact (seen_infinite ht hw.1.1 e).mono fun ξ m _ => m
  exact ae_of_all _ fun ξ n => (e n).elim

theorem density_lower (hs : 0 < s) (ht : 1 ≤ t) :
    theta s * (1-t⁻¹) ≤ density s t := by
  let D := {ω | InfiniteAt (plane s ω) 0} ×ˢ {ξ : Mask | ξ 0 = false}
  have me : (fieldLaw t).real {ξ | ξ 0 = false} = 1-t⁻¹ := by
    have mp := measurePreserving_eval_infinitePi (fun _ : Site => coin t) (0 : Site)
    exact (mp.measureReal_preimage (measurableSet_singleton false).nullMeasurableSet).trans
      (coin_prob ht false)
  have eq : (joint s t).real D = theta s * (1-t⁻¹) := by
    rw [joint,measureReal_prod_prod,me,theta]
  have e : D ≤ᵐ[joint s t] {w | active s 0 w} := by
    filter_upwards [infinite_sees hs ht,live_both hs ht 0] with w hi h
    intro a
    have hm : forward s false 0 w ≠ 0 := opened_iff.mpr ⟨a.2,hi a.1⟩
    exact ⟨h.mp hm,hm⟩
  rw [← eq,density,measureReal_def,measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae e)

def inner (x a b : Site) : ℝ :=
  ((a.1:ℝ)-x.1) * ((b.1:ℝ)-x.1) + ((a.2:ℝ)-x.2) * ((b.2:ℝ)-x.2)

theorem inner_eq (x a b : Site) :
    inner x a b = (sqDist x a + sqDist x b - sqDist a b)/2 := by
  unfold inner sqDist
  ring

def score (s : ℝ) (x : Site) (w : World) : ℝ :=
  inner x (previous s false x w) (forward s false x w)

theorem score_eq (hs : 0 < s) (ht : 1 ≤ t) :
    ∀ᵐ w ∂joint s t, score s 0 w =
      (sqDist 0 (previous s false 0 w) + sqDist 0 (forward s false 0 w) - width s w) / 2 := by
  filter_upwards [live_both hs ht 0] with w h
  unfold score
  rw [inner_eq,width]
  by_cases e : active s 0 w
  · simp [e]
  have h₁ : forward s false 0 w = 0 := by_contra fun v => e ⟨h.mp v,v⟩
  have h₂ : previous s false 0 w = 0 := by_contra fun v => e ⟨v,h.mpr v⟩
  simp [e,h₁,h₂,sqDist]

/-- Formula (AR2), with the density parameter eliminated in favor of the mean span. -/
theorem score_deriv (hs : 0 < s) (ht : 1 ≤ t) :
    Integrable (score s 0) (joint s t) ∧
    ∫ w, score s 0 w ∂joint s t = -(1-t⁻¹)*t^2*deriv (diffusion s) t / 2 := by
  have f := point_moment hs ht false (k := 1) le_rfl
  have g := past_moment hs ht false (k := 1) le_rfl
  simp only [pow_one] at f g
  obtain ⟨hh,he⟩ := width_integral hs ht
  have eq := score_eq hs ht
  have ha : Integrable (fun w => sqDist 0 (previous s false 0 w) +
      sqDist 0 (forward s false 0 w)) (joint s t) := g.1.add f.1
  refine ⟨((ha.sub hh).div_const (2:ℝ)).congr (eq.mono fun _ h => h.symm),?_⟩
  rw [integral_congr_ae eq,integral_div,integral_sub ha hh,integral_add g.1 f.1,
    f.2,g.2,he,(diffusion_slope s hs ht).deriv,moment_as_series]
  simp only [prob,Bool.false_eq_true,↓reduceIte]
  have h := zero_lt_one.trans_le ht
  field_simp
  ring

end Marks
end Toth
