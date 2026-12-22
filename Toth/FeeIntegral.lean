module

public import Toth.RequestEvents

/-! Exchange the nonnegative fee sums with integration over a parameter. -/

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

variable {L : Ω → ℕ → ℝ≥0∞}

theorem fees_meas (h : ∀ j, Measurable fun w => L w j) (a d : ℕ) :
    Measurable fun w => Tube.Passage.fees a (L w) d :=
  (measurable_const.mul (h d)).add (Measurable.tsum fun _ => measurable_const.mul (h _))

theorem iter_meas (h : ∀ j, Measurable fun w => L w j) (a n d : ℕ) :
    Measurable fun w => iterFee a n (L w) d := by
  induction n generalizing d with
  | zero => exact h _
  | succ n ih => exact fees_meas (L := fun w => iterFee a n (L w)) ih a d

theorem integral_fees (h : ∀ j, Measurable fun w => L w j) (a d : ℕ) :
    (∫⁻ w, Tube.Passage.fees a (L w) d ∂μ) = Tube.Passage.fees a (fun i => ∫⁻ w, L w i ∂μ) d := by
  simp only [Tube.Passage.fees]
  have b : Measurable (fun w => price a * L w d) := measurable_const.mul (h d)
  rw [lintegral_add_left b,lintegral_const_mul _ (h d),
    lintegral_tsum (f := fun j w => Tube.Passage.tariff j * L w (d*lossFactor (j+1))) (fun j => (measurable_const.mul (h (d*lossFactor (j+1)))).aemeasurable)]
  simp only [lintegral_const_mul _ (h _)]

theorem integral_iter (h : ∀ j, Measurable fun w => L w j) (a n d : ℕ) :
    (∫⁻ w, iterFee a n (L w) d ∂μ) = iterFee a n (fun i => ∫⁻ w, L w i ∂μ) d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [iterFee]
    rw [integral_fees (L := fun w => iterFee a n (L w)) (iter_meas h a n),funext ih]

theorem combine_fibers {E : Set World} {V : ℕ → Set World}
    (h : MeasurableSet E) (f : ∀ i, MeasurableSet (V i)) (t : ℝ)
    (w : ∀ η, law s (fiberAt η E) ≤ iterFee n 3
      (fun j => ENNReal.ofReal (multiplier c) * (e + law s (fiberAt η (V j)))) 1) :
    joint s t E ≤ iterFee n 3
      (fun j => ENNReal.ofReal (multiplier c) * (e + joint s t (V j))) 1 := by
  let L (η : Mask) (j : ℕ) := ENNReal.ofReal (multiplier c) * (e + law s (fiberAt η (V j)))
  have z (j) : Measurable fun η => law s (fiberAt η (V j)) :=
    measurable_measure_prodMk_right (f j)
  have r (j) : Measurable fun η => L η j := measurable_const.mul (measurable_const.add (z _))
  rw [joint,Measure.prod_apply_symm h]
  refine (lintegral_mono (μ := fieldLaw t) w).trans (le_of_eq ?_)
  rw [integral_iter (L := L) r]
  have u (j) : ∫⁻ η, L η j ∂fieldLaw t = ENNReal.ofReal (multiplier c) * (e + joint s t (V j)) := by
    unfold L
    have q : Measurable (fun η => e + law s (fiberAt η (V j))) := measurable_const.add (z j)
    rw [lintegral_const_mul _ q,
      lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,joint,
      Measure.prod_apply_symm (f j)]
    rfl
  rw [funext u];rfl

theorem arc_joint (hs : 0 < s) (kW : covered m i (slide v D)) (hx : x-v ∈ D) (hy : y-v ∈ D)
    (w : b₀ + (slide v D).card ≤ b₁) (ε t t₀ : ℝ)
    (h : PathBound s D (x-v) (y-v) c n e) :
    joint s t₀ (armInput s m i x y (slide v D) b₀ t) ≤
      iterFee n 3 (fun j => ENNReal.ofReal (multiplier c) * (e +
        joint s t₀ (highValue i ε (arcResult s ε (m+i) b₁ x y) t j))) 1 :=
  combine_fibers (V := highValue i ε (arcResult s ε (m+i) b₁ x y) t)
    (armInput_meas ..) (fun _ => highValue_meas (Cover.arc_meas ..) _ _ _ _) t₀
      (fun η => arc_slice hs kW hx hy w ε t η h)

end Cover
end Bands
end Marks
end Toth
