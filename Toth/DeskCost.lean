module

public import Toth.Fill
public import Toth.GapWidth

/-! Uniform costs for full tables and single switches in terms of the smallest available gap. -/

@[expose] public section
noncomputable section

open Classical Function Set

namespace Toth
namespace Trace

namespace Room

open Panel Dial

open Slots Slots.Cuts MeasureTheory
open scoped ENNReal

variable {s : ℝ} {ω ζ ξ : Sample} {A : Finset Site} {C : Set Site}
  {P : Finset Point} {d : ℕ} {K : ℝ≥0∞} {f g : Point → Point}


open Real

variable {r R : ℝ} {b L N : ℕ}

theorem fee_le (hb : 8 ≤ R) (n : (N:ℝ) ≤ R^6) (h : 1 ≤ d)
    (d₀ : (d:ℝ) ≤ R) (k : L ≤ 4*d) (z : 1 ≤ R*r) :
    fee r N L ≤ ENNReal.ofReal (R^(44*d)) := by
  have h₁ : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  have hr : 0 < r := pos_of_mul_pos_right (zero_lt_one.trans_le z) hp.le
  have l : (L:ℝ) ≤ 4*R :=
    (show (L:ℝ) ≤ 4*d by exact_mod_cast k).trans (by gcongr)
  have x : 4*R ≤ R^2 := by nlinarith
  have w : 4*R ≤ R^6 := x.trans (pow_le_pow_right₀ h₁ (by decide))
  have v : max 1 (((N+L:ℕ):ℝ)/r) ≤ R^8 := by
    apply max_le (one_le_pow₀ h₁)
    rw [div_le_iff₀ hr,show R^8 = R^7 * R by ring,mul_assoc,Nat.cast_add]
    refine le_trans (b := 2*R^6) (by linarith) ?_
    refine le_trans (b := R^7) ?_ (le_mul_of_one_le_right (by positivity) z)
    rw [pow_succ' _ 6]
    gcongr;linarith
  have l₀ : ((L+1 : ℕ):ℝ) ≤ R^3 := by
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    nlinarith [show 1 ≤ R^2 from one_le_pow₀ h₁]
  have q : (2:ℝ) * (max 1 (((N+L:ℕ):ℝ)/r)^L * ((L+1:ℕ):ℝ)) ≤ R^(44*d) := by
    calc
      _ ≤ R * ((R^8)^L * R^3) := by gcongr;linarith
      _ = R^(1 + (8*L+3)) := by rw [pow_add,pow_one,pow_add,pow_mul]
      _ ≤ _ := pow_le_pow_right₀ h₁ (by omega)
  have z₀ := ENNReal.ofReal_le_ofReal q
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat] at z₀
  exact z₀

theorem adequate_of_count {m j : ℕ} (hb : 8 ≤ (b:ℝ)) (he : exp 1 ≤ b)
    (k : j ≤ 2*b*b) (v : m ≤ b) (h : r ≤ 1) :
    Adequate m j r (b^6) := by
  have b₁ : 1 ≤ b := by exact_mod_cast (show 1 ≤ (b:ℝ) by linarith)
  have c : (j:ℝ)^2 ≤ 4*(b:ℝ)^4 := by
    have w : (j:ℝ) ≤ 2*b*b := by exact_mod_cast k
    calc
      _ ≤ (2*(b:ℝ)*b)^2 := by gcongr
      _ = _ := by ring
  have e : ((m:ℝ)*exp 1) ≤ (b:ℝ)^4 := by
    have a : (m:ℝ) ≤ b := by exact_mod_cast v
    exact (mul_le_mul a he (exp_pos _).le (by positivity)).trans
      ((sq _).ge.trans (pow_le_pow_right₀ (by exact_mod_cast b₁) (by decide)))
  refine ⟨k.trans ?_,?_⟩
  · have w : 2 ≤ b := by exact_mod_cast (show 2 ≤ (b:ℝ) by linarith)
    exact le_trans (show 2*b*b ≤ b^3 by rw [pow_succ _ 2,pow_two];gcongr)
      (Nat.pow_le_pow_right b₁ (by decide))
  rw [max_eq_right h,one_mul,Nat.cast_pow,pow_succ _ 5]
  apply le_trans (b := 5*(b:ℝ)^4) (by linarith)
  rw [mul_comm _ ((b:ℝ)^4)]
  gcongr
  all_goals first | exact_mod_cast b₁ | linarith

def scaleFee (b d : ℕ) := ENNReal.ofReal ((b:ℝ)^(44*d))

theorem within_of_count {E S : Type*} [Fintype E] [Fintype S]
    (hb : 8 ≤ (b:ℝ)) (he : exp 1 ≤ b) (hd : 1 ≤ d) (db : d ≤ b)
    (c : Fintype.card E ≤ b) (m : Fintype.card S ≤ b) (h : r ≤ 1)
    (k : 1 ≤ (b:ℝ)*r) : Within E S r d (scaleFee b d) := by
  have z : 0 < r := pos_of_mul_pos_right (zero_lt_one.trans_le k) (by positivity)
  have e (l) (i : l ≤ 4*d) := fee_le hb
    (show ((b^6:ℕ):ℝ) ≤ b^6 by simp) hd (by exact_mod_cast db) i k
  exact ⟨z,b^6,adequate_of_count hb he (by gcongr) c h,e _ le_rfl,e _ (by omega)⟩



def Separated (s : ℝ) (A : Finset Site) (ω : Sample) (a : ℝ) :=
  ∀ i < pieces s, Gapped (walls A) a (ω i)

theorem priced_of_gaps {a : ℝ} (hs : 0 < s) (hb : 8 ≤ (b:ℝ)) (he : exp 1 ≤ b)
    (hd : 1 ≤ d) (db : d ≤ b) (ec : (core A).card ≤ b)
    (ac : 2*A.card ≤ b) (short : Short A d)
    (cap : (gates s ω A C).card + 1 < A.card)
    (small : a ≤ 1) (k : 1 ≤ (b:ℝ)*((rate s:ℝ)*a))
    (w : Separated s A ω a) : Priced s A ω C d (scaleFee b d) := by
  have ap : 0 < a := pos_of_mul_pos_right
    (pos_of_mul_pos_right (zero_lt_one.trans_le k) (by positivity)) (by positivity)
  refine ⟨short,cap,?_,fun j => ?_⟩
  · exact ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by linarith))
  apply within_of_count hb he hd db (by simpa using ec)
  · simp only [Board,Deck,Fintype.card_sum,Fintype.card_coe]
    omega
  · unfold rates mass
    refine (mul_le_of_le_one_right (by positivity) ?_).trans
      ((rate_small s hs).trans (by norm_num))
    exact (measureReal_mono (subset_univ _)).trans (by simp)
  exact k.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((w j.1.val (Finset.mem_range.mp j.1.property)).width
      ap small j.2) (by positivity)) (by positivity))


theorem feeAll_le (hb : 1 ≤ (b:ℝ)) (h : 1 ≤ d) (p : P.card ≤ b) :
    feeAll P (scaleFee b d) ≤ ENNReal.ofReal ((b:ℝ)^(89*d*P.card)) := by
  rw [feeAll,scaleFee,← ENNReal.ofReal_natCast P.card]
  simp only [← ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ P.card),
    ← ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ (b:ℝ)^(44*d)),
    ← ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ ((b:ℝ)^(44*d))^2)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (b:ℝ)^P.card * (((b:ℝ)^(44*d))^2)^P.card := by gcongr
    _ = (b:ℝ)^((1+44*d*2)*P.card) := by rw [Nat.add_mul,one_mul,pow_add,← pow_mul,← pow_mul,Nat.mul_assoc (44*d)]
    _ ≤ _ := pow_le_pow_right₀ hb (Nat.mul_le_mul_right _ (by omega))

end Room
end Trace
end Toth
