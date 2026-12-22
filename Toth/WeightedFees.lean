module

public import Toth.CarryPaths

/-! Sum over all repair costs with the corresponding multiplicative losses. -/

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

namespace Passage

open Ear Pace Renewal Renewal.Layout Renewal.KeyEdit Real Filter Course.Bars
variable {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {C A W : Set Site}
  {lab : Site → Site} {p q z : Point} {x y w : Site} {l m n j k i r h d a N M : ℕ}
  {P Q F G R : Route} {H U V : Finset Site} {u t b e : List Point}
  {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {z₀ : Point × Point} {R₀ R₁ : Event} {τ : Survey L}
  {E Y S : Set Sample} {ρ : Measure Sample}


open Billing
variable {Z : Finset Point} {φ : Point → Point} {j₀ : Phase}
  {E₀ E₁ E₂ : Point → Set Sample} {Y₀ : ℕ → Set Sample} {Y₁ : ℕ → Point → Set Sample}
  {β δ c : ℝ} {r₀ : ℝ≥0∞}
  {f₀ f₁ : ℕ → ℝ≥0∞} {I : Type}

def tariff (j : ℕ) := 514 * expFee (-2*(j:ℝ))

def fees (a : ℕ) (f : ℕ → ℝ≥0∞) (d : ℕ) : ℝ≥0∞ :=
  price a * f d + ∑' j, tariff j * f (d*lossFactor (j+1))

def iterFee (a : ℕ) : ℕ → (ℕ → ℝ≥0∞) → ℕ → ℝ≥0∞
  | 0, f => f
  | n+1, f => fees a (iterFee a n f)

theorem fees_mono (a : ℕ) (e : ∀ i, f₀ i ≤ f₁ i) (d : ℕ) : fees a f₀ d ≤ fees a f₁ d :=
  add_le_add (mul_le_mul_of_nonneg_left (e d) bot_le)
    (tsum_le_tsum fun _ => mul_le_mul_of_nonneg_left (e _) bot_le)

theorem iterFee_mono (a n : ℕ) (e : ∀ i, f₀ i ≤ f₁ i) (d : ℕ) :
    iterFee a n f₀ d ≤ iterFee a n f₁ d := by
  induction n generalizing d with
  | zero => exact e d
  | succ n ih => exact fees_mono a ih d

theorem iterFee_ge (a n : ℕ) (f : ℕ → ℝ≥0∞) (d : ℕ) : f d ≤ iterFee a n f d := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (ih.trans (le_mul_of_one_le_left' (price_one a))).trans le_self_add

theorem fees_add (a : ℕ) (f g : ℕ → ℝ≥0∞) (d : ℕ) :
    fees a (fun i => f i + g i) d = fees a f d + fees a g d := by
  simp only [fees,mul_add,tsum_add]
  exact add_add_add_comm ..

theorem iterFee_add (a n : ℕ) (f g : ℕ → ℝ≥0∞) (d : ℕ) :
    iterFee a n (fun i => f i + g i) d = iterFee a n f d + iterFee a n g d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => rw [iterFee,funext ih,fees_add];rfl

theorem fees_mul (a : ℕ) (r : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (d : ℕ) :
    fees a (fun i => r * f i) d = r * fees a f d := by
  rw [fees,fees,mul_add,← ENNReal.tsum_mul_left,mul_left_comm (price a)]
  exact congrArg (_ + ·) (tsum_congr (fun _ => mul_left_comm ..))

theorem iterFee_mul (a n : ℕ) (r : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (d : ℕ) :
    iterFee a n (fun i => r * f i) d = r * iterFee a n f d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => rw [iterFee,funext ih,fees_mul];rfl

theorem fees_sum (a : ℕ) (f : I → ℕ → ℝ≥0∞) (d : ℕ) :
    ∑' i, fees a (f i) d = fees a (fun j => ∑' i, f i j) d := by
  rw [fees]
  simp only [fees,tsum_add,ENNReal.tsum_mul_left]
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left]

theorem iterFee_sum (a n : ℕ) (f : I → ℕ → ℝ≥0∞) (d : ℕ) :
    ∑' i, iterFee a n (f i) d = iterFee a n (fun j => ∑' i, f i j) d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [iterFee]
    rw [fees_sum,funext ih]

def factorCost (a : ℕ) := price a + 514 * (3 * expFee 1)

theorem factor_finite (a : ℕ) : factorCost a ≠ ∞ := by
  unfold factorCost price expFee
  finiteness

theorem weighted_tariff (j : ℕ) : tariff j * lossFactor (j+1) ≤
    514 * (3 * expFee (0-j)) := by
  have h : ((lossFactor (j+1)):ℝ) ≤ 3 * exp j := by
    simp only [lossFactor];push_cast
    linarith [add_one_le_exp (j:ℝ),Nat.cast_nonneg (α := ℝ) j]
  have q : expFee (-2*(j:ℝ)) * (lossFactor (j+1):ℝ≥0∞) ≤ 3 * expFee (0-j) := by
    rw [expFee,expFee,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_ofNat (n := 3),← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_)
    rw [mul_left_comm,← exp_add,show -2*(j:ℝ)+j = 0-j by ring]
  rw [tariff,mul_assoc]
  exact mul_le_mul_of_nonneg_left q bot_le

theorem fees_linear (a d : ℕ) : fees a (fun i => i) d ≤ factorCost a * d := by
  have z : ∑' j, tariff j * lossFactor (j+1) ≤ 514 * (3 * expFee 1) := by
    refine (tsum_le_tsum weighted_tariff).trans ?_
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by simpa using series_drop 0) bot_le) bot_le
  rw [fees,factorCost,add_mul]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_right z bot_le))
  rw [← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun j => by rw [Nat.cast_mul];exact le_of_eq (by ring)

theorem iterFee_linear (a n d : ℕ) (r : ℝ≥0∞)
    (h : ∀ i, 0 < i → f₀ i ≤ r * i) (z : 0 < d) :
    iterFee a n f₀ d ≤ r * factorCost a ^ n * d := by
  induction n generalizing d with
  | zero => simpa [iterFee] using h d z
  | succ n ih =>
    rw [iterFee]
    refine le_trans (b := fees a (fun i => r * factorCost a ^ n * i) d) ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (ih _ z) bot_le)
        (tsum_le_tsum fun j => mul_le_mul_of_nonneg_left (ih _ (Nat.mul_pos z (loss_pos _))) bot_le)
    rw [fees_mul a (r * factorCost a ^ n) (fun i => ↑i),pow_succ]
    refine (mul_le_mul_of_nonneg_left (fees_linear a d) (show 0 ≤ r * factorCost a ^ n from bot_le)).trans ?_
    exact le_of_eq (by ring)

end Passage
end Tube
end Account
end Room
end Trace
end Toth
