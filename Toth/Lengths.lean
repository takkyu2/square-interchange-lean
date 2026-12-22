module

public import Toth.RankTail

/-! From a finite loop in a window to the period at the origin, with both length cutoffs retained. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Cycles


def band (a : ℝ) (b : ℕ) : Set ℕ := {n | 0 < n ∧ a ≤ n ∧ n ≤ b}

def lengths (s : ℝ) (D : Set ℕ) :=
  (law s).real {ω | minimalPeriod (plane s ω) 0 ∈ D}

def large (a : ℝ) : Set Loop := {C | a ≤ C.card}

variable {s a : ℝ} {I : Finset Site} {b : ℕ} {D : Set ℕ}

theorem period_shift {v : Site} {ω : Sample} (h : ∀ i, Regular (shift v ω i)) (x : Site) :
    minimalPeriod (plane s (shift v ω)) x = minimalPeriod (plane s ω) (x+v) := by
  have e (n : ℕ) : (plane s (shift v ω))^[n] x = x ↔
      (plane s ω)^[n] (x+v) = x+v := by
    rw [← translated_iterate h,add_left_inj]
  have he (n : ℕ) : minimalPeriod (plane s (shift v ω)) x = n+1 ↔
      minimalPeriod (plane s ω) (x+v) = n+1 := by
    simp only [period_iff,Long,ne_eq,e]
  cases ha : minimalPeriod (plane s (shift v ω)) x with
  | succ n => exact ((he n).mp ha).symm
  | zero =>
    cases hb : minimalPeriod (plane s ω) (x+v) with
    | zero => rfl
    | succ n => exact (Nat.zero_ne_add_one _ (ha.symm.trans ((he n).mpr hb))).elim

theorem length_meas (s : ℝ) (D : Set ℕ) (x : Site) :
    MeasurableSet {ω | minimalPeriod (plane s ω) x ∈ D} :=
  (period_meas s x) (Set.to_countable D).measurableSet

theorem length_prob (hs : 0 < s) (D : Set ℕ) (x : Site) :
    (law s).real {ω | minimalPeriod (plane s ω) x ∈ D} = lengths s D := by
  rw [lengths,← (measure_shift s x).measureReal_preimage (length_meas s D 0).nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [(measure_shift s x).quasiMeasurePreserving.ae (ae_regular s hs)] with ω h
  change minimalPeriod (plane s ω) x ∈ D ↔ minimalPeriod (plane s (shift x ω)) 0 ∈ D
  rw [period_shift h,zero_add]

theorem large_present {x : Site} (hx : x ∈ I) (π : Site → Site) :
    loop π x ∈ loops π I b (large a) ↔ minimalPeriod π x ∈ band a b := by
  rw [present hx]
  simp [large,band,and_comm]

theorem raw_large (s a : ℝ) (I : Finset Site) (b : ℕ) (ω : Sample) :
    raw s I b (large a) ω =
      ∑ x ∈ I, {ω | minimalPeriod (plane s ω) x ∈ band a b}.indicator (1 : Sample → ℝ) ω := by
  rw [raw,total_eq]
  exact Finset.sum_congr rfl fun x hx => by simp [large_present hx,indicator]

theorem large_mean (hs : 0 < s) (a : ℝ) (I : Finset Site) (b : ℕ) :
    mean s I b (large a) = I.card * lengths s (band a b) := by
  have hi (x : Site) : Integrable
      ({ω | minimalPeriod (plane s ω) x ∈ band a b}.indicator (1 : Sample → ℝ)) (law s) :=
    (integrable_const _).indicator (length_meas ..)
  rw [mean,funext (raw_large s a I b),integral_finsetSum _ fun x _ => hi x]
  simp only [integral_indicator_one (length_meas ..),length_prob hs,
    Finset.sum_const,nsmul_eq_mul]

theorem length_mono {a' : ℝ} {b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') :
    lengths s (band a b) ≤ lengths s (band a' b') :=
  measureReal_mono (fun _ ⟨u,v,w⟩ => ⟨u,ha.trans v,w.trans hb⟩) (measure_ne_top _ _)

theorem lengths_le (s : ℝ) (D : Set ℕ) : lengths s D ≤ 1 := measureReal_le_one
theorem lengths_nn (s : ℝ) (D : Set ℕ) : 0 ≤ lengths s D := measureReal_nonneg

theorem mass_le {v : ℝ} (h : lengths s (band a b) ≤ v) (hs : 0 < s) (I : Finset Site) :
    mean s I b (large a) ≤ I.card * v := by
  rw [large_mean hs]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
end Cycles
end Marks
end Toth
