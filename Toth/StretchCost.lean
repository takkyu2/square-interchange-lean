module

public import Toth.Fringe

/-! Charging a one-sided time stretch to the number of moving ticks on its outer fringe. -/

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

namespace Renewal

open Real Filter

variable {s : ℝ} {D A B : Finset Site} {ω ζ ξ η : Sample} {X : Finset Edge}
  {C : Set Site} {H W : Group} {p v : Score} {k : ℝ≥0∞} {d b : ℕ}

open Toth.Change Shell

variable {i j h N m n b d : ℕ} {I J : Set U} {q a a' : ℝ} {E : Finset Edge}
  {R B₀ U₀ X₀ : ℝ} {G : Group} {c : Layer} {S : Set Sample}


theorem expFee_two (n : ℕ) : expFee (n*log 2) = 2^n := by
  rw [expFee,exp_nat_mul,exp_log (by norm_num),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

theorem gain_budget (g : (n:ℝ) ≤ exp R) (w : W.card+1 ≤ n)
    (l : 0 ≤ R) (z : ∀ A ∈ H, 89*d*A.card ≤ m)
    (u : (m+1:ℝ)*R+X₀ ≤ b*log 2/2) (v : b*H.card < h)
    (k : B₀+log 2 ≤ h*log 2/2) :
    expFee B₀ * ((∏ A ∈ H, batchFee n d A)*size W^H.card *
      expFee (H.card*X₀)) ≤ 2^(h-1) := by
  have e : size W ≤ expFee R := by
    rw [size,expFee,← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr w).trans g)
  have a : (∏ A ∈ H, batchFee n d A) ≤ expFee (m*R)^H.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod fun A t => ?_
    unfold batchFee
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) g _)).trans ?_
    rw [← exp_nat_mul]
    exact expFee_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (z _ t)) l)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul' a (pow_le_pow_left₀ bot_le e _)) bot_le) bot_le).trans ?_
  rw [expFee_pow,expFee_pow,← expFee_add,← expFee_add,← expFee_add,← expFee_two]
  apply expFee_mono
  rw [Nat.cast_sub (by omega),Nat.cast_one]
  have p : (b:ℝ)*H.card ≤ h := by exact_mod_cast v.le
  linarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg H.card),
    mul_le_mul_of_nonneg_right p (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

structure Subsidy (W : Group) (b d n m : ℕ) (R X : ℝ) : Prop where
  places : W.card+1 ≤ n
  base : 0 ≤ R
  fee : (n:ℝ) ≤ exp R
  bound : ∀ A ∈ W, 89*d*A.card ≤ m
  balance : (m+1:ℝ)*R+X ≤ b*log 2/2

structure Stretches (s : ℝ) (W H : Group) (C : Set Site) (i N n d : ℕ)
    (I J : Set U) (q a a' X : ℝ) (z : Stretch I J q) (v : Score) (ω : Sample) : Prop where
  count : 4*q*(ticks (footprint H) (ω i)).card ≤ 1
  price : ∀ A ∈ fringe W H J (ω i), DoorCost s C A ω d n
  pairs : (questions ((fringe W H J (ω i)).image walls) (ω i)).card < N
  wide : ∀ A ∈ fringe W H J (ω i), Separated s A ω a
  change : ∀ j : Fin N, let ξ := Change.move i (footprint H) (z.f (notch j)) ω
    let Y := fringe W H J (ω i)
    (∀ A ∈ Y, Separated s A ξ a') → ∀ ζ,
    let η := replace (Y.biUnion core) ξ ζ
    (∀ A ∈ W, book s η A C = book s ω A C) → v ω ≤ expFee (Y.card*X) * v η

theorem Stretches.run {z : Stretch I J q} (u : Stretches s W H C i N n d I J q a a' X₀ z v ω)
    (w : Subsidy W b d n m R X₀) (e : b*(fringe W H J (ω i)).card < volumeIn I H (ω i))
    (g : B₀+log 2 ≤ volumeIn I H (ω i)*log 2/2) (l : p ω = v ω) :
    Congested s W C (footprint H) i N n d z a a' p v (expFee B₀) ω := by
  refine ⟨u.count,fringe W H J (ω i),fringe_sub,fun _ y => elsewhere y,u.price,
    u.pairs,u.wide,volumeIn I H (ω i)-1,_,?_,
    gain_budget w.fee w.places w.base (fun _ o => w.bound _ (fringe_sub o)) w.balance e g,?_⟩
  · change _ ≤ volumeIn I H (ω i)
    omega
  rw [l]
  exact u.change

end Renewal
end Account
end Room
end Trace
end Toth
