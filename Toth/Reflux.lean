module

public import Toth.Retraces

/-! A loss in the strip intensity on every scale supporting returns. This proves AJ1 with fourteen dyadic steps. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

namespace Account

open Slots Slots.Cuts MeasureTheory Wiring Records Records.Given
open scoped ENNReal

namespace Tube

open Planar Grid

namespace Course

namespace Bars

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}


open Real

theorem lost_mean (s : ℝ) (k : n ≤ h) (d : Dir) :
    intensity s d n - intensity s d h ≤ 4*(flux s n - flux s h) := by
  have e (j : Dir) (_ : j ∈ Finset.univ) : 0 ≤ intensity s j n - intensity s j h :=
    sub_nonneg.mpr (integral_mono (integrable_count ..) (integrable_count ..)
      (fun w => count_anti _ _ _ w k))
  refine (Finset.single_le_sum e (Finset.mem_univ d)).trans ?_
  rw [Finset.sum_sub_distrib,flux,flux]
  exact le_of_eq (by ring)

theorem curling_loss (s : ℝ) (h : 0 < n) :
    support s n ∅ ≤ 131076 * n * (flux s n - flux s (16384*n)) := by
  let f (a : ℤ) := Trace.count s (0,a) routeDir n
  let g (a : ℤ) := Trace.count s (0,a) routeDir (16384*n)
  have i (a : ℤ) : Integrable (f a) (law s) := integrable_count ..
  have j (a : ℤ) : Integrable (g a) (law s) := integrable_count ..
  have t : support s n ∅ ≤ ∫ ω, ∑ a ∈ midway n, (f a ω - g a ω) ∂law s :=
    integral_mono (abundance_concentrated ..).finite
      (integrable_finsetSum _ (fun a _ => (i a).sub (j a))) (curls_le s h)
  refine t.trans ?_
  rw [integral_finsetSum (midway n) (f := fun a ω => f a ω - g a ω) fun a _ => (i a).sub (j a)]
  apply le_trans (b := ∑ _a ∈ midway n, 4 * (flux s n - flux s (16384*n)))
  · refine Finset.sum_le_sum fun a _ => ?_
    rw [integral_sub (i a) (j a)]
    simp only [f,g,Trace.mean_count]
    exact lost_mean s (by omega) _
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  have u : (midway n).card = 32768*n+1 := by rw [midway,Int.card_Icc];omega
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (flux_antitone s (by omega)))
  rw [u]
  push_cast
  linarith [show (1:ℝ) ≤ n by exact_mod_cast h]

theorem ReturnsMany.fold (h : ReturnsMany s u₀ v₀) (g : Growing s) : Fold s u₀ v₀ := by
  obtain ⟨a,p,t⟩ := h
  refine ⟨14,a/131076,by positivity,?_⟩
  filter_upwards [t] with i v
  intro d
  let n := 2^i
  have m : 0 < n := by unfold n;positivity
  have r : a * conductance s n ≤ 131076 * n * (flux s n - flux s (16384*n)) :=
    (v d ∅ (empty_subset _)).trans (curling_loss s m)
  have f : a * flux s n ≤ 131076 * (flux s n - flux s (16384*n)) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
    rw [conductance] at r
    linarith
  have e : flux s (16384*n) / flux s n ≤ 1 - a/131076 := by
    rw [div_le_iff₀ (g.pos _)]
    linarith
  have k := Real.log_le_sub_one_of_pos (div_pos (g.pos (16384*n)) (g.pos n))
  rw [Real.log_div (g.pos _).ne' (g.pos _).ne'] at k
  rw [loss,loss,pow_add,Nat.mul_comm]
  change -log (flux s n) + a/131076 ≤ -log (flux s (16384*n))
  linarith

theorem Prices.fold {b : ℕ} (h : Prices s u₀ b) (l : b+6 ≤ v₀) (g : Growing s) :
    Fold s u₀ v₀ := (h.many l g).fold g

end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
