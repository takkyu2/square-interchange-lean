module

public import Toth.PolynomialLevel

/-! Choose logarithmic cutoffs for both neighborhoods with explicit slack. -/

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

namespace Budgeting

open Shell
variable {m n i j t ℓ : ℕ} {x y : ℝ}


def gridStep (m : ℕ) : ℝ := ((m:ℝ)^20000)⁻¹
def threshold (m : ℕ) : ℝ := (m:ℝ)^8
def extreme (m : ℕ) := width (gridStep m) (m^30000)
def outerStep (m : ℕ) := minimum (gridStep m) ((m:ℝ)^250)
def notchStep (m : ℕ) := minimum (gridStep m) ((m:ℝ)^255)

theorem Base.step_pos (z : Base s m d) : 0 < gridStep m := by
  have := z.mp;unfold gridStep;positivity

theorem Base.step_le (z : Base s m d) : gridStep m ≤ 1 := inv_le_one_of_one_le₀ (z.le _)

theorem Base.ref (z : Base s m d) (p : i ≤ 3000) (l : j ≤ 5000) :
    Reference s m d (m^i) (m^j) (gridStep m) m := by
  have e := z.M.exponential z (by decide)
  have u := z.mp
  refine ⟨z.step_pos,z.step_le,?_,(by linarith [z.low]),exp_le_exp.mpr z.one,e,
    (z.nPower i).exponential z (by omega),(z.work i).exponential z (by omega),?_,?_⟩
  · rw [gridStep,← mul_assoc,← div_eq_mul_inv,one_le_div (by positivity)]
    have h := (z.power 20000 |>.mul z.M).exponential z (by decide)
    exact le_trans (le_mul_of_one_le_right (by positivity) z.time)
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right h (by positivity))
  · rw [gridStep,← div_eq_mul_inv,div_le_one (by positivity)]
    simp only [Nat.cast_mul]
    exact (z.c4.mul (((z.nPower j).mul z.M).mul (z.nPower i))).up (by omega)
  rw [gridStep,show (pieces s:ℝ)*(((m:ℝ)*↑(m^i : ℕ))^2*(2*((m:ℝ)^20000)⁻¹))*exp 1 =
    ((pieces s:ℝ)*(((m:ℝ)*↑(m^i : ℕ))^2*2)*exp 1)*((m:ℝ)^20000)⁻¹ by ac_rfl,
    ← div_eq_mul_inv,div_le_one (by positivity)]
  exact ((z.P.mul (((z.M.mul (z.nPower i)).pow 2).mul z.c2)).mul z.E).up (by omega)

theorem Base.log_bound (z : Base s m d) : Level m 6 (log (↑(m^30000 : ℕ)+1)) := by
  have p := z.mp
  have e : (30000:ℝ) ≤ (m:ℝ)^3 := by
    linarith [pow_le_pow_left₀ (by norm_num) z.low 3]
  have h : Level m 3 30000 := ⟨z.two,by norm_num,e⟩
  have a : Level m 1 (log m) :=
    ⟨z.two,log_nonneg z.one,by rw [pow_one];linarith [log_le_sub_one_of_pos p]⟩
  rw [Nat.cast_pow]
  refine ⟨z.two,log_nonneg (by simp),le_trans (log_le_log (by positivity)
    (show (m:ℝ)^30000+1 ≤ (m:ℝ)^30000*2 by linarith [z.le 30000])) ?_⟩
  rw [log_mul (by positivity) (by norm_num),log_pow]
  norm_num only [Nat.cast_ofNat]
  have t : Level m 1 (log 2) := z.tiny (log_nonneg (by norm_num)) (by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
  exact ((h.mul a).add t).up (by decide)

theorem Base.pressure (z : Base s m d) (e : 2*i+j+30 ≤ ℓ) :
    Renewal.pressure s m d (m^i) (m^j) (m^30000) m (threshold m) (threshold m) ≤
      (m:ℝ)^ℓ := by
  have h := z.nPower i
  have w := z.nPower j
  have t := ((z.c2.mul h).add z.c1).mul (z.P.mul (w.mul z.M))
  have b := (t.mul z.M).add (w.mul (((z.cost i).mul (z.M.add z.c1)).add z.c1))
  have y := ((b.add (w.mul z.M)).add (w.mul (z.power 8))).add z.c1
  have v := z.M.mul (y.add ((w.mul z.log_bound).add (z.power 8)))
  unfold Renewal.pressure threshold
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact v.up (by omega)


theorem Base.ample (z : Base s m d) (e₀ : 20 ≤ t) (p : i ≤ 3000) (l : j ≤ 5000)
    (e : 2*i+j+30 ≤ ℓ) :
    Ample s m d (m^30000) (m^i) (m^j) (m^t) (gridStep m) m
      (threshold m) (threshold m) ((m:ℝ)^ℓ) := by
  have w : 1 ≤ (m:ℝ)*ceilingCost m d m := by
    refine one_le_mul_of_one_le_of_one_le z.one ?_
    have : 0 < m := Nat.zero_lt_of_lt z.nat
    have : 0 < d := z.size
    exact_mod_cast (show 0 < ceilingCost m d m by unfold ceilingCost;positivity)
  refine ⟨z.ref p l,w,z.pressure e,by positivity,?_⟩
  have h : Level m 14 (ceilingCost m d m) := by simpa using z.cost 1
  have u : 0 < (m:ℝ)*ceilingCost m d m := zero_lt_one.trans_le w
  apply lt_of_lt_of_le (((z.nPower j).mul (z.nPower 30000)).cap.trans_lt
    (z.enough _ (by omega)))
  apply exp_le_exp.mpr
  rw [le_div_iff₀ (by positivity),Nat.cast_pow]
  exact (z.M.mul (z.c4.mul (z.M.mul h))).up (by omega)

theorem Base.gap_extreme (z : Base s m d) (e : i ≤ 29996) :
    2*extreme m ≤ minimum (gridStep m) ((m:ℝ)^i) := by
  have p := z.step_pos
  unfold extreme minimum width
  rw [Nat.cast_pow,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ p.le
  have u := (((z.power i).add z.c1).add z.c1).up (j := 30000) (by omega)
  refine le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by
    linarith [add_one_le_exp 1]) (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp]
  linarith

theorem Base.reserves (z : Base s m d) :
    Reserves s m d (m^30000) (m^18000) (m^3000) (m^5000) (m^1600)
      (m^60) (m^80) (m^20) (gridStep m) m (threshold m) (threshold m)
      ((m:ℝ)^11500) ((m:ℝ)^250) (outerStep m) := by
  refine ⟨z.ample (by decide) (by decide) (by decide) (by decide),z.ample (by decide) (by decide)
    (by decide) (by decide),?_,pow_le_pow_right₀ z.nat.le (by decide),
    z.gap_extreme (by decide),le_rfl⟩
  have o : Level m 1 |Shell.extra s 1| := ⟨z.two,abs_nonneg _,by simpa using z.tilt⟩
  have k := ((z.cost 3000).mul (z.M.add ((z.power 11500).add z.c1))).add (z.power 8)
  have y := ((((z.P.mul z.M).mul o).add k).add (z.power 8)).up (j := 18000) (by decide)
  rw [Nat.cast_pow]
  unfold threshold
  linarith


end Budgeting
end Renewal
end Account
end Room
end Trace
end Toth
