module

public import Toth.LevelIntegral

/-! A finite linear bound on the expected score after three stages of repair. -/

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

def quotePair (c : ℝ) (a i H : ℕ) :=
  (H+1:ℝ) + multiplier c * (260 + penalty i) * (factorCost a).toReal ^ 3

theorem quote_pos (c₀ : 1 ≤ multiplier c) (a i H : ℕ) : 0 < quotePair c a i H := by
  have p := penalty_pos i
  have m := zero_lt_one.trans_le c₀
  unfold quotePair
  positivity

theorem linear_fee (c₀ : 1 ≤ multiplier c) (z₀ : 0 ≤ β) (u : 0 ≤ δ)
    (m : ε^2 ≤ δ) (j : e ≤ ENNReal.ofReal (260*δ)) (a i H : ℕ) :
    ENNReal.ofReal ((H+1:ℝ)*δ) + iterFee a 3 (fun d => ENNReal.ofReal (multiplier c) *
      (e + ENNReal.ofReal (penalty i * (d * (ε^2 + β))))) 1 ≤
      ENNReal.ofReal (quotePair c a i H * (δ+β)) := by
  have l : 0 < multiplier c := zero_lt_one.trans_le c₀
  have v := penalty_pos i
  let B := multiplier c * (260+penalty i) * (δ+β)
  have p : 0 ≤ B := by unfold B;positivity
  have k (d : ℕ) (hd : 0 < d) :
      ENNReal.ofReal (multiplier c) * (e + ENNReal.ofReal (penalty i * (d * (ε^2 + β)))) ≤
      ENNReal.ofReal B * d := by
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    refine (mul_le_mul_of_nonneg_left (add_le_add j le_rfl) bot_le).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul l.le,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul p]
    apply ENNReal.ofReal_le_ofReal
    unfold B
    calc
      _ ≤ multiplier c * (260 * ((δ+β)*d) + penalty i * (d*(δ+β))) := by
        have t : δ ≤ (δ+β)*d :=
          (le_add_of_nonneg_right z₀).trans (le_mul_of_one_le_right (by positivity) hd')
        gcongr
      _ = _ := by ring
  refine (add_le_add le_rfl (iterFee_linear a 3 1 _ k (by decide))).trans ?_
  rw [Nat.cast_one,mul_one,← ENNReal.ofReal_toReal (factor_finite a),
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,← ENNReal.ofReal_mul p,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold B quotePair
  linarith only [mul_nonneg (show (0:ℝ) ≤ H+1 by positivity) z₀]

theorem total_fee [IsProbabilityMeasure μ]
    (h : Measurable S) (k : Integrable X μ) (k₀ : ∀ w, 0 ≤ X w) (k₁ : ∀ w, X w ≤ 1)
    (l : Integrable Z μ) (l₀ : ∀ w, 0 ≤ Z w)
    (c₀ : 1 ≤ multiplier c) (u : 0 ≤ δ) (m : ε^2 ≤ δ)
    (j : e ≤ ENNReal.ofReal (260*δ))
    (w : ∀ t, μ (upper S X t) ≤ ENNReal.ofReal ((H+1:ℝ)*δ) + iterFee n 3
      (fun d => ENNReal.ofReal (multiplier c) * (e + μ (highValue i ε Z t d))) 1) :
    Pays μ S X Z (quotePair c n i H) δ := by
  let U := {x | S x}
  refine ⟨U.indicator X,k.indicator h.setOf,ae_of_all _ ?_,?_⟩
  · intro z
    by_cases v : S z
    · simp [U,v,k₀]
    simp [U,v]
  have z₀ : 0 ≤ ∫ w, Z w ∂μ := integral_nonneg l₀
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (quote_pos c₀ ..).le (add_nonneg u z₀))).mp
  rw [top_mass S X μ h k k₀ k₁]
  refine (lintegral_mono w).trans ?_
  rw [lintegral_add_left measurable_const,setLIntegral_const,
    Real.volume_Ioc,sub_zero,ENNReal.ofReal_one,mul_one]
  exact (add_le_add le_rfl (integrated_fees l l₀ i n c ε e)).trans (linear_fee c₀ z₀ u m j n i H)

end Cover
end Bands
end Marks
end Toth
