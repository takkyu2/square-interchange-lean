module

public import Toth.SameWall

/-! No capacity assumption for a realizable report when the named boundary order is unchanged. -/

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


variable {r B₀ : ℝ} {L : ℕ}

theorem prescribed {F : Finset Edge} (z : 1 ≤ B₀) (d : (L:ℝ) ≤ B₀)
    (k : 1 ≤ B₀*r) {w : List F} (l : w.length ≤ L) :
    1 ≤ ENNReal.ofReal (B₀^(2*L)) * price r w := by
  have h : 0 < r := pos_of_mul_pos_right (zero_lt_one.trans_le k) (zero_le_one.trans z)
  have u := prepend_price (w := []) (N := 0) h le_rfl l
  rw [List.append_nil,show price r ([] : List F) = 1 by simp [price,atom]] at u
  refine u.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
  rw [pow_mul]
  apply pow_le_pow_left₀ (le_trans zero_le_one (le_max_left ..))
  apply max_le (one_le_pow₀ z)
  rw [Nat.zero_add,div_le_iff₀ h,pow_two,mul_assoc]
  exact d.trans (le_mul_of_one_le_right (zero_le_one.trans z) k)

def preservation (s : ℝ) (A : Finset Site) (B₀ : ℝ) (L m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (B₀^(pieces s * (core A).card + m * (2*L)))

theorem const_part (hs : 0 < s) (z : exp 1 ≤ B₀) (A : Finset Site) :
    1 ≤ ENNReal.ofReal (B₀^(pieces s*(core A).card))*constant s (core A) := by
  have h : 0 ≤ B₀ := (exp_pos _).le.trans z
  have e : 1 ≤ B₀ * exp (-(rate s:ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right z (exp_pos _).le)
    rw [← exp_add,one_le_exp_iff]
    linarith [rate_small s hs]
  rw [constant,Finset.prod_const,Finset.card_univ,Fintype.card_coe,Finset.card_range,
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    Nat.mul_comm,pow_mul,← mul_pow,← mul_pow]
  exact ENNReal.one_le_ofReal.mpr (one_le_pow₀ (one_le_pow₀ e))

theorem SameWall.ready {a : ℝ} (h : SameWall s A ω ξ) (hs : 0 < s)
    (z : exp 1 ≤ B₀) (d₁ : 2*d*Fintype.card (Board s A ξ C) ≤ L)
    (d₂ : (L:ℝ) ≤ B₀) (k : 1 ≤ B₀*((rate s:ℝ)*a)) (t : a ≤ 1)
    (g : Separated s A ξ a) (v : Distinct ω) (e : Fair s ξ A) (u : Short A d) :
    1 ≤ preservation s A B₀ L (Fintype.card (Row s A ξ)) *
      law s (matchesAt s C A ω ξ) := by
  obtain ⟨w,l,f⟩ := h.finite v e u C
  have r : 1 ≤ B₀ := le_trans (one_le_exp_iff.mpr zero_le_one) z
  have y : 0 ≤ B₀ := zero_le_one.trans r
  have b : 0 < a := pos_of_mul_pos_right
    (pos_of_mul_pos_right (zero_lt_one.trans_le k) y) (by positivity)
  have m (j : Row s A ξ) : 1 ≤ B₀*rates (windows s A ξ) j := by
    refine k.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) y)
    exact (g _ (Finset.mem_range.mp j.1.property)).width b t j.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f bot_le)
  rw [preservation,pow_add,ENNReal.ofReal_mul (by positivity),(divisions s A ξ).mass w,
    mul_mul_mul_comm]
  apply one_le_mul_of_one_le_of_one_le (const_part hs z A)
  have p := Finset.prod_le_prod (s := Finset.univ) (fun j _ =>
    prescribed r d₂ (m j) ((l j).trans d₁))
  rw [Finset.prod_const,one_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    ← ENNReal.ofReal_pow (by positivity),← pow_mul,Nat.mul_comm (2*L)] at p
  exact p
end Renewal
end Account
end Room
end Trace
end Toth
