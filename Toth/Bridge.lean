module

public import Toth.Choosing
public import Toth.Fourth
import Mathlib.Tactic.FieldSimp

/-! One-step estimates in the rapid crossing induction. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth


namespace Dyadic

open Real Transit

/-- Relative factor and absolute error after comparing a crossing against
many internal arcs. Time is counted in whole periods. -/
def Bridge (s : ℝ) (u w : ℕ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∃ d T : ℕ, 1 ≤ d ∧ 1 ≤ T ∧ ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ᶠ i in atTop, ∀ m l : ℕ, i ≤ 2*m → m+d ≤ i → good s u w m →
      (2:ℝ)^i ≤ (l:ℝ)^2 → (l:ℝ) ≤ Transit.time s m →
      F i l ≤ C * (flux s (2^(i-d)) / flux s (2^m)) * F (i-d) (T*l) +
        C * record s i * (exp ((i:ℝ)-m - c * scale s m) + exp (-16 * i))

def pressure (s : ℝ) (i l : ℕ) := log (Transit.time s i / l)

variable {s : ℝ} {u w i m n q l d T : ℕ} {C c D : ℝ}

theorem pressure_bound (s : ℝ) (i : ℕ) (hl : 1 ≤ l) :
    pressure s i l ≤ 2*i := by
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 < (l:ℝ) := by linarith
  apply (log_le_log (div_pos (time_pos s i) hp)
    ((div_le_self (time_pos s i).le hl').trans (time_upper s i))).trans
  rw [log_pow]
  push_cast
  nlinarith [log_two_le,show 0 ≤ (i:ℝ) by positivity]

theorem time_four (s : ℝ) (m k : ℕ) : Transit.time s (m+k) ≤ 4^k * Transit.time s m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (time_succ s (m+k)).2.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem compare_time (s : ℝ) (hi : i ≤ m+2*q)
    (hl : 1 ≤ l) (hp : 8*(q:ℝ) ≤ pressure s i l) : (l:ℝ) ≤ Transit.time s m := by
  have ha : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l from hl)
  have he := log_le_log (time_pos s i)
    ((time_inc s hi).trans (time_four s m (2*q)))
  rw [log_mul (by positivity) (time_pos ..).ne',log_pow,
    show log 4 = 2*log 2 from by rw [show (4:ℝ) = 2^(2:ℕ) by norm_num,log_pow];norm_num] at he
  push_cast at he
  rw [pressure,log_div (time_pos ..).ne' ha.ne'] at hp
  rw [← log_le_log_iff ha (time_pos ..)]
  nlinarith [log_two_le,show (0:ℝ) ≤ q by positivity]

theorem saving (s : ℝ) (i : ℕ) (hl : 1 ≤ l) : exp (-4 * pressure s i l) =
    ((l:ℝ)/Transit.time s i)^4 := by
  have hp := time_pos s i
  have ha : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l from hl)
  rw [← exp_log (by positivity : (0:ℝ) < ((l:ℝ)/Transit.time s i)^4),log_pow,
    log_div ha.ne' hp.ne',pressure,log_div hp.ne' ha.ne']
  push_cast
  congr 1
  ring

theorem error_bound (s : ℝ) (hc : 1 ≤ C) (hc' : 0 < c)
    (hQ : log (4*C) + 32 ≤ 32*(q:ℝ)) (hi : 4*q ≤ i) (hm : i ≤ m+2*q)
    (hz : (66/c)*(q:ℝ) ≤ scale s m) (hl : 1 ≤ l)
    (hp : pressure s i l < 8*((q:ℝ)+1)) :
    C * record s i * (exp ((i:ℝ)-m - c*scale s m) + exp (-16*i)) ≤
      (1/2)*record s i * ((l:ℝ)/Transit.time s i)^4 := by
  have hc0 : 0 < C := by linarith
  have hr := record_pos s i
  rw [div_mul_eq_mul_div,div_le_iff₀ hc'] at hz
  have h1 : (i:ℝ)-m-c*scale s m ≤ -64*q := by
    linarith [show (i:ℝ) ≤ m+2*(q:ℝ) by exact_mod_cast hm]
  have h2 : -16*(i:ℝ) ≤ -64*q := by
    linarith [show 4*(q:ℝ) ≤ i by exact_mod_cast hi]
  have he : 4*C * exp (-64*q) ≤ ((l:ℝ)/Transit.time s i)^4 := by
    rw [← saving s i hl,← exp_log (by positivity : 0 < 4*C),← exp_add,exp_le_exp]
    linarith
  have hh := add_le_add (exp_le_exp.mpr h1) (exp_le_exp.mpr h2)
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C * record s i)).trans
    (by linarith [mul_le_mul_of_nonneg_right he hr.le])

theorem enlarge_time (s : ℝ) (hi : d ≤ i) (T l : ℕ) :
    ((T*l:ℕ):ℝ) / Transit.time s (i-d) ≤
      (T * (4:ℝ)^d) * ((l:ℝ) / Transit.time s i) := by
  have ht := time_four s (i-d) d
  rw [Nat.sub_add_cancel hi] at ht
  push_cast
  rw [← mul_div_assoc,div_le_div_iff₀ (time_pos ..) (time_pos ..)]
  linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (T:ℝ)*l)]

theorem earlier {A : ℝ} (h : Growing s) (hc : 1 ≤ C) (hT : 1 ≤ T) (hd : d ≤ i) (hD : 1 ≤ D)
    (hr : flux s (2^(i-d)) / flux s (2^m) ≤ 1/(2*C*((T:ℝ)*4^d)^4))
    (e : A ≤ D * record s (i-d) * (((T*l:ℕ):ℝ)/Transit.time s (i-d))^4) :
    C * (flux s (2^(i-d)) / flux s (2^m)) * A ≤
      (1/2) * D * record s i * ((l:ℝ)/Transit.time s i)^4 := by
  have hc0 : 0 < C := by linarith
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T from hT)
  have hd0 : 0 < D := by linarith
  have hq := record_pos s i
  have hm := record_pos s (i-d)
  have hp := time_pos s (i-d)
  have hi := time_pos s i
  have f := div_pos (h.pos (2^(i-d))) (h.pos (2^m))
  apply (mul_le_mul_of_nonneg_left e (mul_nonneg hc0.le f.le)).trans
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hr hc0.le)
    (mul_le_mul (mul_le_mul_of_nonneg_left (record_inc s (Nat.sub_le i d)) hd0.le)
      (pow_le_pow_left₀ (by positivity) (enlarge_time s hd T l) 4)
      (by positivity) (by positivity)) (by positivity) (by positivity))
  apply le_of_eq
  field_simp


theorem Bridge.rapid {F : ℕ → ℕ → ℝ} (b : Bridge s u w F) (h : Growing s)
    (res : Resistance (scale s)) (f : Fold s u w) (le : ∀ i l, F i l ≤ scale s i) :
    Rapid s F := by
  obtain ⟨d,T,hd,hT,C,c,hc,hc',H⟩ := b
  have hc0 : 0 < C := by linarith
  have hT0 : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T from hT)
  obtain ⟨L,M,hM⟩ := f.small h (by positivity : 0 < 1/(2*C*((T:ℝ)*4^d)^4))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (many_large h res u w (by positivity : 0 < 66/c))
  obtain ⟨I,hI⟩ := eventually_atTop.mp H
  obtain ⟨J,hJ⟩ := exists_nat_gt (log (4*C) + 32)
  let Q := L+M+N+I+J+d+1
  let D := exp (32*(Q:ℝ))
  have hD : 1 ≤ D := one_le_exp_iff.mpr (by positivity)
  have hd' : 0 < D := by linarith
  refine ⟨D,hD,Eventually.of_forall ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro l hl
    have hl' : 1 ≤ l := by
      by_contra! he
      rw [show l = 0 by omega] at hl
      simp at hl
      exact hl.not_gt (by positivity)
    have a := record_pos s i
    have hp := pressure_bound s i hl'
    rcases le_or_gt (pressure s i l) (8*Q) with sm|big
    · apply ((le i l).trans (le_record s i)).trans
      rw [← saving s i hl',mul_right_comm]
      change record s i ≤ exp _ * exp _ * record s i
      rw [← exp_add]
      exact le_mul_of_one_le_left a.le (one_le_exp_iff.mpr (by linarith))
    let q := ⌊pressure s i l / 8⌋₊
    have lo : (Q:ℝ) < pressure s i l / 8 := by linarith
    have hq : Q ≤ q := Nat.le_floor lo.le
    have lower : 8*(q:ℝ) ≤ pressure s i l := by
      have he : (q:ℝ) ≤ pressure s i l / 8 := Nat.floor_le
        ((show (0:ℝ) ≤ Q by positivity).trans lo.le)
      linarith
    have upper : pressure s i l < 8*((q:ℝ)+1) := by
      have he : pressure s i l / 8 < (q:ℝ)+1 := Nat.lt_floor_add_one _
      linarith
    have hi : 4*q ≤ i := by exact_mod_cast (show 4*(q:ℝ) ≤ i by linarith)
    have key : record s i * exp (-32*((q:ℝ)+1)) ≤
        record s i * ((l:ℝ)/Transit.time s i)^4 := by
      rw [← saving s i hl']
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) a.le
    rcases le_or_gt (scale s i) (record s i * exp (-32*((q:ℝ)+1))) with small|large
    · apply (((le i l).trans small).trans key).trans
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by have := time_pos s i; positivity) hD
    unfold Q at hq
    obtain ⟨m,hm,hm',hg,hz⟩ := hN q (by omega) i hi
      (loss_four h (by omega) hi large.le)
    have hcut := compare_time s hm hl' lower
    have hrec := hI i (by omega) m l (by omega) (by omega) hg hl hcut
    have sm := hM m (i-d) (by omega) (by omega)
    have hsmall : (2:ℝ)^(i-d) ≤ ((T*l:ℕ):ℝ)^2 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le i d)).trans
        (hl.trans (pow_le_pow_left₀ (by positivity) (by
          exact_mod_cast (Nat.le_mul_of_pos_left l hT)) 2))
    have hmain := earlier h hc hT (by omega : d ≤ i) hD sm
      (ih (i-d) (by omega) (T*l) hsmall)
    have hQ : log (4*C) + 32 ≤ 32*(q:ℝ) := by
      linarith [show (J:ℝ) ≤ q by exact_mod_cast (show J ≤ q by omega),
        show 0 ≤ (q:ℝ) by positivity]
    have herr := error_bound s hc hc' hQ hi hm hz hl' upper
    have nn := time_pos s i
    have aux := mul_le_mul_of_nonneg_right hD (show 0 ≤ record s i *
      ((l:ℝ)/Transit.time s i)^4 by positivity)
    linarith only [hrec,hmain,herr,aux]

end Dyadic
end Toth
