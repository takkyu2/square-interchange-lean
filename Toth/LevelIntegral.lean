module

public import Toth.FeeIntegral
import Mathlib.MeasureTheory.Integral.Layercake

/-! Integrate upper-level estimates over (0,1] using the layer-cake formula. -/

@[expose] public section
noncomputable section

open Classical Function Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Toth
namespace Marks
namespace Bands
namespace Cover

open Cycles Trace Trace.Room Excursion Transit
open Trace.Room.Account Trace.Room.Account.Tube.Passage

variable {s : ℝ} {ω ξ : Sample} {D W I J : Finset Site} {A B U V : Set Site}
  {p q z : Point} {x y v a b u w : Site} {m i n j k r h d l N H : ℕ}
  {P Q R : List Point} {f g σ : Site → Site} {φ : Point → Point}
  {F G : Point → Point → Prop} {Y : ℕ → Set Sample} {η : Mask} {α β δ : ℝ}

variable {T : Finset Loop} {C : Loop} {b₀ b₁ stop : ℕ}

variable {c ε t t₀ : ℝ} {e : ℝ≥0∞} {E : Set Sample}

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
  {X Z : Ω → ℝ} {S : Ω → Prop}

theorem top_mass (S : Ω → Prop) (X : Ω → ℝ) (μ : Measure Ω)
    (h : Measurable S) (k : Integrable X μ) (n : ∀ w, 0 ≤ X w) (u : ∀ w, X w ≤ 1) :
    ENNReal.ofReal (∫ w, ({x | S x} : Set Ω).indicator X w ∂μ) =
      ∫⁻ t in Ioc (0:ℝ) 1, μ (upper S X t) := by
  let f := ({x | S x} : Set Ω).indicator X
  have g : Integrable f μ := k.indicator h.setOf
  have b : 0 ≤ᵐ[μ] f := ae_of_all _ fun w => by
    simp only [f,Pi.zero_apply,indicator]
    split
    · exact n _
    exact le_rfl
  rw [ofReal_integral_eq_lintegral_ofReal g b,
    lintegral_eq_lintegral_meas_le μ b g.aemeasurable]
  let T := fun t : ℝ => μ {x | t ≤ f x}
  have e : (∫⁻ t in Ioi (0:ℝ), T t) = ∫⁻ t in Ioi (0:ℝ), (Ioc (0:ℝ) 1).indicator
      (fun t => μ (upper S X t)) t := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have a : 0 < t := ht
    have j : {x | t ≤ f x} = upper S X t := by
      ext w
      by_cases l : S w
      · simp [upper,f,l]
      simp [upper,f,l,a.not_ge]
    unfold T
    rw [j]
    by_cases q : t ≤ 1
    · rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨a,q⟩)]
    rw [indicator_of_notMem (show t ∉ Ioc (0:ℝ) 1 from fun k => q k.2)]
    have w : upper S X t = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ r => q (r.2.trans (u _)))
    rw [w,measure_empty]
  rw [e,setLIntegral_indicator measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Ioi_self]

theorem high_meas (μ : Measure Ω) (i : ℕ) (ε : ℝ) (Z : Ω → ℝ) (d : ℕ) :
    Measurable fun t => μ (highValue i ε Z t d) := by
  apply Antitone.measurable
  exact fun _ _ e => measure_mono fun _ h => e.trans h

theorem high_mass [IsProbabilityMeasure μ] (k : Integrable Z μ) (h : ∀ w, 0 ≤ Z w)
    (i : ℕ) (ε : ℝ) (d : ℕ) :
    (∫⁻ t in Ioc (0:ℝ) 1, μ (highValue i ε Z t d)) ≤
      ENNReal.ofReal (penalty i * (d * (ε^2 + ∫ w, Z w ∂μ))) := by
  let f (w : Ω) := penalty i * (d * (ε^2 + Z w))
  have g : Integrable f μ :=
    (((integrable_const _).add k).const_mul _).const_mul _
  have b : 0 ≤ᵐ[μ] f := ae_of_all _ fun w =>
    mul_nonneg (penalty_pos _).le (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (sq_nonneg _) (h _)))
  have e : (∫ w, f w ∂μ) = penalty i * (d * (ε^2 + ∫ w, Z w ∂μ)) := by
    simp only [f,integral_const_mul,integral_add (integrable_const _) k,integral_const,
      probReal_univ,one_smul]
  rw [← e,ofReal_integral_eq_lintegral_ofReal g b,
    lintegral_eq_lintegral_meas_le μ b g.aemeasurable]
  exact lintegral_mono_set Ioc_subset_Ioi_self

theorem integrated_fees [IsProbabilityMeasure μ] (k : Integrable Z μ) (h : ∀ w, 0 ≤ Z w)
    (i n : ℕ) (c ε : ℝ) (e : ℝ≥0∞) :
    (∫⁻ t in Ioc (0:ℝ) 1, iterFee n 3
      (fun j => ENNReal.ofReal (multiplier c) * (e + μ (highValue i ε Z t j))) 1) ≤
      iterFee n 3 (fun j => ENNReal.ofReal (multiplier c) *
        (e + ENNReal.ofReal (penalty i * (j * (ε^2 + ∫ w, Z w ∂μ))))) 1 := by
  let L (t : ℝ) j := ENNReal.ofReal (multiplier c) * (e + μ (highValue i ε Z t j))
  have m (j) : Measurable fun t => L t j :=
    measurable_const.mul (measurable_const.add (high_meas ..))
  rw [integral_iter (L := L) m]
  refine iterFee_mono _ _ (fun j => ?_) _
  have p : Measurable (fun t => e + μ (highValue i ε Z t j)) :=
    measurable_const.add (high_meas ..)
  unfold L
  rw [lintegral_const_mul _ p,lintegral_add_left measurable_const,setLIntegral_const,
    Real.volume_Ioc,sub_zero,ENNReal.ofReal_one,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (high_mass k h i ε j)) bot_le

end Cover
end Bands
end Marks
end Toth
