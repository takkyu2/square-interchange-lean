module

public import Toth.RepriceField
public import Toth.EnergyLaw

/-! Pay for the selected radii on the erased patch from its rim and the newly required edges. -/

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
namespace Layout

open Budgeting Billing

variable {k i j l m r : ℕ} {s : ℝ} {u v w a b : ℤ} {D A B : Finset Site}
  {x y z p q : Site} {C : Set Site} {ω ξ : Sample}

variable {L : Lattice k D} {σ τ : Site → Fin (k+1)}

open Real
variable {e : Edge} {a₀ a₁ : Fin (k+1)}

variable {h : ℕ} {t : ℝ} {F J : Finset Edge}
open Pace

variable {W H Y G Z : Group} {X : Set Sample} {d : ℕ} {a' : ℝ} {I : Type*} {f : Site → I}


variable {g : Garden.Gauge} {U V I₀ B₀ : Finset Site} {R N : ℕ}

open Garden


variable {S T : Finset Site} {P n : ℕ}

def KeepSmall (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ)
    (S : Finset Site) (J : Finset Edge) (P : ℕ) (ξ : Sample) :=
  ∀ p ∈ S, ticksOn s (selected L σ p) ξ ≤ bill J (selected L σ p) P

theorem charge_sum (a : Raise s (eraser L σ S) J P ω ξ) (b : KeepSmall L σ s S J P ξ)
    (d : repair g L.labels (information L σ g s ω) z S B)
    (r : Garden.Regular g) (e : energy L σ s g S ω ≤ n) :
    ∑ p ∈ cover L S, charge s g.h (selected L σ p) ξ ≤ n / g.l + J.card*(4*P) := by
  let ρ := rateAt g (information L σ g s ω)
  have t : mass ρ (cover L S \ S) ≤ n / g.l := by
    apply (Nat.le_div_iff_mul_le r.step).mpr
    rw [Nat.mul_comm]
    refine (Nat.mul_le_mul_left _ (mass_le _ ?_)).trans ((Garden.Complete.rim d).trans e)
    exact Finset.sdiff_subset_sdiff (grow_in (Finset.Subset.refl _) (by decide))
      (Finset.Subset.refl _)
  have v : (∑ p ∈ cover L S, if p ∉ S then ρ p else 0) ≤ n / g.l := by
    rw [← Finset.sum_filter,show (cover L S).filter (fun p => p ∉ S) = cover L S \ S by
      ext; simp]
    exact t
  refine le_trans ?_ (Nat.add_le_add v (bill_total (L := L) (σ := σ) (T := cover L S)
    grow_le J P))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases j : p ∈ S
  · simp only [j,not_true,ite_false,zero_add]
    exact (min_le_left ..).trans (b p j)
  simp only [j,not_false_eq_true,ite_true]
  have m := a.load (selected L σ p)
  unfold charge
  change min _ _ ≤ min (ticksOn s (selected L σ p) ω) g.h + _ + _
  omega

theorem local_lower (a : Raise s (eraser L σ S) J P ω ξ) (b : KeepSmall L σ s S J P ξ)
    (d : repair g L.labels (information L σ g s ω) z S B)
    (r : Garden.Regular g) (e : energy L σ s g S ω ≤ n) :
    1 ≤ expFee (k*(25*S.card + (n / g.l:ℕ) + J.card*(4*P:ℕ):ℝ)) *
      ENNReal.ofReal (contribution L σ s g (cover L S) ξ) := by
  unfold expFee
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have v := Finset.prod_le_prod₀ (s := cover L S) (f := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) (fun p _ => lowPrice (L := L) (σ := σ) (s := s) (h := g.h)
      (ω := ξ) (p := p) (a₀ := σ p) (Nat.cast_nonneg k))
  rw [Finset.prod_const_one,Finset.prod_mul_distrib,← Real.exp_sum,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,← Nat.cast_sum] at v
  refine v.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) contrib_pos.le)
  rw [mul_comm _ (k:ℝ),← mul_add,add_assoc (25 * _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.add_le_add (cover_size L S) (charge_sum a b d r e)

def fieldPrice (k P i j n l : ℕ) : ℝ :=
  k * (25*i + (n/l:ℕ) + j*(8*P:ℕ):ℝ)

theorem reprice (a : Raise s (eraser L σ S) J P ω ξ) (b : KeepSmall L σ s S J P ξ)
    (d : repair g L.labels (information L σ g s ω) z S B)
    (r : Garden.Regular g) (e : energy L σ s g S ω ≤ n) :
    remainder L σ s g S ω ≤ expFee (fieldPrice k P S.card J.card n g.l) * selection L σ s g ξ := by
  have v := mul_le_mul' (a.exterior g) (local_lower a b d r e)
  rw [mul_one,mul_mul_mul_comm,← expFee_add] at v
  rw [selection,split_weight L σ s g S]
  refine v.trans (mul_le_mul_of_nonneg_right (expFee_mono ?_) bot_le)
  unfold fieldPrice
  push_cast
  ring_nf
  exact le_rfl

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
