module

public import Toth.CompleteChannels
public import Toth.RootedTail

/-! Uniform prices for road length, local instructions and the choice of endpoint labels. -/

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


variable {R T R' T' F₀ : Log} {a b c a₃ b₃ : Point}
  {n : ℕ} {t₀ : List Site} {l₀ : List (Point × Point)}
  {K : ℝ≥0∞} {ρ : Log → ℝ≥0∞} {mask : Finset Point → Point → Bool}
  {lab : Site → Site}

variable {u₁ : PanelRead L σ s} {X₁ Y₁ Z₁ : Set Sample}


variable {P : ℕ} {E : Finset Edge} {ζ η : Sample}

variable {α : Type} [Fintype α] {x₀ y₀ : α → Point} {S : Finset Site} {N₀ : Nodes α U}


variable {M₀ : Nodes α (Garden.region g L.labels S B)} {via : α → Site}

def gateCharge (m k : ℕ) := (12000000 * (56*k) : ℕ) * log m
def commandCharge (m k : ℕ) := 2*log m + gateCharge m k

theorem payment_eq (a : 1 ≤ m) (k : ℕ) : payment m k = expFee (gateCharge m k) := by
  have p : (0:ℝ) < m := by exact_mod_cast a
  rw [payment,Budgeting.bill,expFee,gateCharge,Real.exp_nat_mul,Real.exp_log p]

theorem commandFee_eq (a : 1 ≤ m) (k d : ℕ) :
    commandFee m k d = expFee (d * commandCharge m k) := by
  have p : (0:ℝ) < m := by exact_mod_cast a
  have e : ((m^2:ℕ):ℝ≥0∞) = expFee (2 * log m) := by
    rw [expFee,show (2:ℝ) = (2:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log p,
      ENNReal.ofReal_pow p.le,ENNReal.ofReal_natCast,Nat.cast_pow]
  rw [commandFee,payment_eq a,e,expFee_pow,expFee_pow,← expFee_add,commandCharge,mul_add]

theorem commandCharge_nn (a : 1 ≤ m) (k : ℕ) : 0 ≤ commandCharge m k := by
  have h : 0 ≤ log (m:ℝ) := log_nonneg (by exact_mod_cast a)
  unfold commandCharge gateCharge
  positivity

theorem regionFee_mono (a : i ≤ l) (b : j ≤ d) (r : Garden.Regular g) (s : ℝ) (k N P n : ℕ) :
    regionFee s g k N P i j n ≤ regionFee s g k N P l d n := by
  have p := Staging.edgeRate_nn (le_trans (by decide) r.level) s N
  have w : 0 ≤ overhead s k := zero_le_one.trans (overhead_ge ..)
  have t : 0 ≤ log 2 := log_nonneg (by norm_num)
  unfold regionFee setupFee fieldPrice inputPrice
  gcongr

theorem region_card (r : Garden.Regular g) (V S B : Finset Site) :
    (Garden.region g V S B).card ≤ extent g.w S B * (4*g.w+17)^2 := by
  have x : B.card ≤ g.w*B.card := Nat.le_mul_of_pos_left _ r.W
  rw [Garden.region,Garden.body,extent,add_mul]
  refine (Finset.card_union_le ..).trans (Nat.add_le_add ?_ ?_)
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun y _ => disk_size V y 8)).trans ?_)
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (fun y _ => disk_size V (corner g.w y) (2*g.w))).trans ?_)
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul x (Nat.pow_le_pow_left (by omega) _)

def labelFee (g : Gauge) (i : ℕ) := (1 + 2 * log (4*(g.w:ℝ)+17)) * i

theorem label_card (r : Garden.Regular g) (a : extent g.w S B ≤ i) (v : 1 ≤ i) (V : Finset Site) :
    ((Garden.region g V S B).card : ℝ≥0∞) ≤ expFee (labelFee g i) := by
  have e : (1:ℝ) ≤ i := by exact_mod_cast v
  have p := log_nonneg (show (1:ℝ) ≤ 4*g.w+17 by linarith [Nat.cast_nonneg (α := ℝ) g.w])
  have w : (Garden.region g V S B).card ≤ i * (4*g.w+17)^2 :=
    (region_card r ..).trans (Nat.mul_le_mul_right _ a)
  have y : (Garden.region g V S B).card ≤ (i:ℝ) * (4*g.w+17)^2 := by exact_mod_cast w
  have c : (i:ℝ) ≤ Real.exp i := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [expFee,← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  refine y.trans ((mul_le_mul_of_nonneg_right c (sq_nonneg _)).trans ?_)
  have f : (4*(g.w:ℝ)+17)^2 = Real.exp (2 * log (4*(g.w:ℝ)+17)) := by
    rw [show (2:ℝ) = (2:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)]
  rw [f,← Real.exp_add,exp_le_exp,labelFee,add_mul,one_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) e)

theorem node_total (r : Garden.Regular g) (a : extent g.w S B ≤ i) (v : 1 ≤ i)
    (V : Finset Site) (p : Fintype.card α * 2 ≤ P) :
    (Fintype.card (Nodes α (Garden.region g V S B)) : ℝ≥0∞) ≤ expFee ((3*P:ℕ)*labelFee g i) := by
  have q := label_card r a v V
  rw [← expFee_pow]
  simp only [Nodes,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,
    ← pow_add]
  have z : 1 ≤ expFee (labelFee g i) := by
    have h := log_nonneg (show (1:ℝ) ≤ 4*g.w+17 by linarith [Nat.cast_nonneg (α := ℝ) g.w])
    rw [expFee,ENNReal.one_le_ofReal,Real.one_le_exp_iff]
    unfold labelFee
    positivity
  exact (pow_le_pow_left' q _).trans (pow_le_pow_right₀ z (by omega))

def lineFee (s : ℝ) (g : Gauge) (k N P n : ℕ) :=
  regionFee s g k N P (allowance g n) (P*(33*allowance g n)) n +
    (P*(2*(33*allowance g n)+1):ℕ)*commandCharge g.m k

def workCost (s : ℝ) (g : Gauge) (k N P n : ℕ) :=
  (3*P:ℕ)*labelFee g (allowance g n) + lineFee s g k N P n

theorem line_bound (r : Garden.Regular g) (d : RepairAt L σ g s S B n N ω)
    (p : Fintype.card α*2 ≤ P) (f : Nodes α (Garden.region g L.labels S B)) :
    joiningFee L σ g s S B N P n f ≤ expFee (lineFee s g k N P n) := by
  obtain ⟨_,v⟩ := d.plan
  have a := v.extent_le r d.amount.le
  have t := linked_region L (Complete.toCandidate v).connected r
  have u : 1 ≤ g.m := le_trans (by decide) r.level
  have h := commandCharge_nn u k
  have j := (t.cost L σ f).trans (Nat.mul_le_mul p (Nat.mul_le_mul_left 33 a))
  have l : (schedule f).length ≤ P*(2*(33*allowance g n)+1) :=
    (schedule_length t f).trans (Nat.mul_le_mul (by omega)
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)) le_rfl))
  rw [joiningFee,commandFee_eq u,← expFee_add,lineFee]
  apply expFee_mono
  exact add_le_add (regionFee_mono ((Nat.le_add_right S.card _).trans a) j r ..)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) h)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
