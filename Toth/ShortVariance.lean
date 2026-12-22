module

public import Toth.ShortTest
public import Toth.CubicLoops
public import Toth.Squared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Short-cycle fluctuations from one auxiliary marking probability, without a sum over scales. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Marks

open Function

namespace Cycles


variable {s t u a c : ℝ} {I C : Finset Site} {b : ℕ} {E : Set Loop}

theorem chance_close (hu : 1 ≤ u) (h : count I C ≤ a) :
    |count I C-u*chance u I C| ≤ a/u * count I C := by
  have hp : 0 < u := zero_lt_one.trans_le hu
  have v := inv_le_one_of_one_le₀ hu
  let m := (C ∩ I).card-1
  have hma : (m:ℝ) ≤ a := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans h
  have hn := one_add_mul_le_pow (show -2 ≤ -u⁻¹ by linarith) m
  have lo : 1 - a/u ≤ (1-u⁻¹)^m := by
    rw [sub_eq_add_neg (1:ℝ) (u⁻¹),div_eq_mul_inv]
    linarith only [hn,mul_le_mul_of_nonneg_right hma (inv_nonneg.mpr hp.le)]
  have hi : (1-u⁻¹)^m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr v)
    (sub_le_self _ (inv_nonneg.mpr hp.le))
  have e : u*chance u I C = (1-u⁻¹)^m * count I C := by
    unfold chance m
    field_simp
  rw [e,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right lo (count_nn I C),
    mul_le_mul_of_nonneg_right hi (count_nn I C),
    mul_nonneg (div_nonneg ((count_nn ..).trans h) hp.le) (count_nn I C)]

theorem approximation (hu : 1 ≤ u) (ha : 0 ≤ a) (s : ℝ) (I : Finset Site) (b : ℕ)
    (ω : Sample) : |raw s I b (tiny a) ω-u*marks s u I b (tiny a) ω| ≤ a/u * I.card := by
  refine le_trans (b := a/u * raw s I b (tiny a) ω) ?_
    (mul_le_mul_of_nonneg_left (total_bound ..) (div_nonneg ha (zero_le_one.trans hu)))
  simp only [raw,total,marks,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun C hC =>
    chance_close hu ((count_le_card ..).trans (le_of_lt (mem_loops.mp hC).2.2.2)))

theorem raw_mem (s : ℝ) (I : Finset Site) (b : ℕ) (E : Set Loop) :
    MemLp (raw s I b E) 2 (law s) :=
  (memLp_two_iff_integrable_sq (raw_meas ..).aestronglyMeasurable).mpr (raw_pow ..)

theorem short_center (hs : 0 < s) (hu : 1 ≤ u) (ha : 0 ≤ a) (I : Finset Site) (b : ℕ) :
    Squared (law s) (fun ω => raw s I b (tiny a) ω - mean s I b (tiny a))
      (2 * (16*u*I.card+(a/u*I.card)^2)) := by
  let M := marks s u I b (tiny a)
  let m := ∫ ω, M ω ∂law s
  have h := marks_concentrated hs hu I b (tiny a)
  have hc : Squared (law s) (fun ω => M ω - m) (16*m) :=
    ⟨h.lp.sub (memLp_const _),h.centered⟩
  have hm : mean s I b (tiny a) ≤ I.card := by
    unfold mean
    simpa using integral_mono (raw_int s I b (tiny a)) (integrable_const (I.card:ℝ))
      (fun _ => total_bound ..)
  have hp : 0 < u := zero_lt_one.trans_le hu
  have hb : u^2*(16*m) ≤ 16*u*I.card := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mean_marks hs hu hm) (by norm_num : (0:ℝ) ≤ 16)) (sq_nonneg u)) ?_
    field_simp
    exact le_of_eq (by ring)
  have hx := (hc.mul u).relax hb
  refine Squared.center (d := u*m) ?_ (raw_mem ..)
  refine hx.dominate (Squared.const _ (a/u*I.card)) ((raw_mem ..).sub (memLp_const _))
    (ae_of_all _ fun ω => ?_)
  have eq : raw s I b (tiny a) ω-u*m = u*(M ω-m)+(raw s I b (tiny a) ω-u*M ω) := by ring
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add_right ((approximation hu ha s I b ω).trans
    (le_abs_self _)) _)


def price2 := 1 + (2/fraction)^3 + expense

theorem expense_pos : 0 < expense := by unfold expense; positivity
theorem price2_pos : 0 < price2 := by
  have := expense_pos
  have := fraction_pos
  unfold price2
  positivity

theorem middle_cube (hs : 0 < s) (hc : 0 < c) (hm : mean s I b E ≤ c)
    (hb : closed s I b ≤ c^3) :
    (∫ ω, raw s I b E ω ^ 3 ∂law s) ≤ ((2/fraction)^3 + expense)*c^3 := by
  rw [add_mul]
  exact (total_cube hs hc hm).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((mean_rank_le (by decide : 0 < 1) ..).trans hb)
    (by have := fraction_pos; positivity)) _)

theorem middle_sq (hs : 0 < s) (hc : 0 < c) (hm : mean s I b E ≤ c)
    (hb : closed s I b ≤ c^3) :
    Squared (law s) (raw s I b E) (price2 * c^2) := by
  refine ⟨raw_mem ..,?_⟩
  have h3 := middle_cube hs hc hm hb
  have h (x : ℝ) (hx : 0 ≤ x) : c*x^2 ≤ c^3+x^3 := by
    rcases le_total x c with g|g
    · rw [pow_succ c,mul_comm c]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hx g _) hc.le) (pow_nonneg hx _)
    rw [pow_succ x 2,mul_comm c]
    exact le_add_of_nonneg_of_le (pow_nonneg hc.le _) (mul_le_mul_of_nonneg_left g
      (sq_nonneg _))
  have a := integral_mono ((raw_pow s I b E 2).const_mul c)
    ((integrable_const (c^3)).add (raw_pow s I b E 3)) (fun ω => h _ (total_nn ..))
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _) (raw_pow ..),
    integral_const,probReal_univ,one_smul] at a
  apply (mul_le_mul_iff_right₀ hc).mp
  unfold price2
  linarith only [a,h3]

theorem sum_flag (hs : 0 < s) (ht : 1 ≤ t) (hI : I.Nonempty) (a : ℝ) (b : ℕ) :
    Squared (joint s t) (fun w => ∑ x ∈ I, flag s a b x w) ((I.card:ℝ)^2 * penalty t a b) := by
  have hx (x) (_ : x ∈ I) := flag_mem s t a b x
  have k : Squared (joint s t) (avg I (flag s a b)) (penalty t a b) :=
    ⟨avg_lp hx,avg_sq_integral hI hx fun x _ => flag_mean hs ht a b x⟩
  have hi : (I.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hI).ne'
  have e : (fun w => ∑ x ∈ I, flag s a b x w) = fun w => (I.card:ℝ) * avg I (flag s a b) w := by
    funext w
    rw [avg,Finset.expect_eq_sum_div_card,mul_div_cancel₀ _ hi]
  rw [e]
  exact k.mul _


def cost (t a u c v : ℝ) (b : ℕ) :=
  4 * (price2 * c^2 + v^2*penalty t a b + (16*u*v + (a/u*v)^2))

theorem raw_frequency (hs : 0 < s) (ht : 1 ≤ t) (hI : I.Nonempty)
    (hu : 1 ≤ u) (ha : 0 ≤ a) (hc : 0 < c)
    (hm : mean s I b (large a) ≤ c) (hb : closed s I b ≤ c^3) :
    Squared (joint s t) (fun w => (∑ x ∈ I, z s x w) - I.card*density s t)
      (cost t a u c I.card b) := by
  have h := (middle_sq hs hc hm hb).fst (ν := fieldLaw t)
  have k := (short_center hs hu ha I b).fst (ν := fieldLaw t)
  have m : MemLp (fun w => ∑ x ∈ I, z s x w) 2 (joint s t) :=
    memLp_finsetSum _ fun _ _ => z_mem ..
  have n : MemLp (fun w : World => raw s I b (tiny a) w.1) 2 (joint s t) :=
    (raw_mem ..).comp_measurePreserving measurePreserving_fst
  let Y := fun w : World => (∑ x ∈ I, z s x w) - I.card + raw s I b (tiny a) w.1
  have n' : MemLp Y 2 (joint s t) := (m.sub (memLp_const _)).add n
  have e := h.dominate (sum_flag hs ht hI a b) n' (by
    filter_upwards [sum_error hs ht I a b] with w hw
    have eq : Y w = -((I.card:ℝ)-(∑ x ∈ I, z s x w)-raw s I b (tiny a) w.1) := by
      unfold Y; ring
    rw [eq,abs_neg]
    exact hw.trans (add_le_add (le_abs_self _) (le_abs_self _)))
  have w := e.sub k
  let d := (I.card:ℝ)-mean s I b (tiny a)
  have eq : (fun w : World => Y w-(raw s I b (tiny a) w.1-mean s I b (tiny a))) =
      fun w => (∑ x ∈ I, z s x w)-d := by
    funext w
    unfold Y d
    ring
  rw [eq] at w
  have eqm : (∫ w, ∑ x ∈ I, z s x w ∂joint s t) = I.card*density s t := by
    rw [integral_finsetSum _ fun x _ => (z_mem ..).integrable (by norm_num)]
    simp only [z_mean hs,Finset.sum_const,nsmul_eq_mul]
  rw [← eqm]
  exact (w.center m).relax (by unfold cost; exact le_of_eq (by ring))

theorem frequency (hs : 0 < s) (ht : 1 ≤ t) (hI : I.Nonempty)
    (hu : 1 ≤ u) (ha : 0 ≤ a) (hc : 0 < c)
    (hm : mean s I b (large a) ≤ c) (hb : closed s I b ≤ c^3) :
    (∫ w, (avg I (z s) w - density s t)^2 ∂joint s t) ≤
      (I.card:ℝ)⁻¹^2 * cost t a u c I.card b := by
  have h := (raw_frequency hs ht hI hu ha hc hm hb).mul (I.card:ℝ)⁻¹
  have hi : (I.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hI).ne'
  have eq (w) : avg I (z s) w - density s t =
      (I.card:ℝ)⁻¹ * ((∑ x ∈ I, z s x w)-I.card*density s t) := by
    rw [avg,Finset.expect_eq_sum_div_card,mul_sub,inv_mul_cancel_left₀ hi,inv_mul_eq_div]
  simp_rw [eq]
  exact h.bound


def price := 4 * (price2 + 21)

theorem price_pos : 0 < price := by unfold price; have := price2_pos; positivity

theorem paid {η v d : ℝ} (hη : 0 < η) (h1 : η ≤ 1) (hv : 0 < v) (hu : 1 ≤ η*v)
    (ht : 1 ≤ t) (hp : v/t ≤ η) (hq : (1-t⁻¹)^b ≤ η) (hηd : η ≤ d^2) :
    v⁻¹^2 * cost t (η^2*v) (η*v) (v*d) v b ≤ price * d^2 := by
  have hv1 : 1 ≤ v := hu.trans (mul_le_of_le_one_left hv.le h1)
  have hc : (↑(⌈η^2*v⌉₊+1):ℝ) ≤ 3*v := by
    push_cast
    have hm : η^2*v ≤ v := mul_le_of_le_one_left hv.le (pow_le_one₀ hη.le h1)
    linarith [Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg η) hv.le)]
  have k : penalty t (η^2*v) b ≤ 4*η := by
    have hi := inv_nonneg.mpr (zero_le_one.trans ht)
    unfold penalty
    rw [div_eq_mul_inv] at hp
    linarith only [mul_le_mul_of_nonneg_right hc hi,hp,hq]
  unfold cost price
  rw [show η^2*v/(η*v) = η by field_simp,inv_pow,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  have l : η^2 ≤ η := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg v),
    mul_le_mul_of_nonneg_right l (sq_nonneg v),mul_le_mul_of_nonneg_right hηd (sq_nonneg v)]

theorem frequency_scale {η d : ℝ} (hs : 0 < s) (ht : 1 ≤ t) (hI : I.Nonempty)
    (hη : 0 < η) (h1 : η ≤ 1) (hu : 1 ≤ η*I.card) (hp : I.card/t ≤ η)
    (hq : (1-t⁻¹)^b ≤ η) (hd : 0 < d) (hηd : η ≤ d^2)
    (hm : lengths s (band (η^2*I.card) b) ≤ d) (hb : closed s I b ≤ (I.card*d)^3) :
    (∫ w, (avg I (z s) w - density s t)^2 ∂joint s t) ≤ price * d^2 := by
  have hv : 0 < (I.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  exact (frequency hs ht hI hu (by positivity) (mul_pos hv hd) (mass_le hm hs I) hb).trans
    (paid hη h1 hv hu ht hp hq hηd)

end Cycles
end Marks
end Toth
