module

public import Toth.Discounted
public import Toth.Replant

/-! Bound the change in all trial probabilities by the number of marks placed on the extra links. -/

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


variable {S T : Finset Site} {P : ℕ}

def tally (s : ℝ) (ω : Sample) (e : Edge) := ∑ i ∈ Finset.range (pieces s), (ω i e).1

theorem tally_sum (s : ℝ) (F : Finset Edge) (ω : Sample) :
    ticksOn s F ω = ∑ e ∈ F, tally s ω e := by
  rw [ticksOn,sumRings,Finset.sum_product,Finset.sum_comm]
  rfl

theorem tally_le (v : e ∈ F) : tally s ω e ≤ ticksOn s F ω := by
  rw [tally_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) v

theorem part_le (v : i < pieces s) : (ω i e).1 ≤ tally s ω e :=
  Finset.single_le_sum (f := fun i => (ω i e).1) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr v)

def bill (J F : Finset Edge) (P : ℕ) := ∑ e ∈ J, if e ∈ F then P else 0

theorem bill_size (J F : Finset Edge) (P : ℕ) : bill J F P ≤ F.card*P := by
  rw [bill,← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Finset.card_le_card fun _ v => (Finset.mem_filter.mp v).2)

theorem bill_add (J F : Finset Edge) (P : ℕ) :
    bill J F P = ∑ e ∈ F, if e ∈ J then P else 0 := by
  rw [bill,← Finset.sum_filter,← Finset.sum_filter]
  congr 1
  ext
  simp [and_comm]

theorem bill_total (a : T ⊆ L.labels) (J : Finset Edge) (P : ℕ) :
    ∑ p ∈ T, bill J (selected L σ p) P ≤ J.card*(4*P) := by
  unfold bill
  rw [Finset.sum_comm,← smul_eq_mul J.card,← Finset.sum_const]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  refine Nat.mul_le_mul_right _ ((Finset.card_le_card ?_).trans (fewChoices L σ e))
  intro p y
  obtain ⟨u,v⟩ := Finset.mem_filter.mp y
  exact Finset.mem_filter.mpr ⟨a u,σ p,v⟩

structure Raise (s : ℝ) (F J : Finset Edge) (P : ℕ) (ω ξ : Sample) : Prop where
  more : ∀ e ∉ F, tally s ω e ≤ tally s ξ e
  cost : ∀ e, tally s ξ e ≤ tally s ω e + if e ∈ J then P else 0

theorem Raise.load (u : Raise s F J P ω ξ) (E : Finset Edge) :
    ticksOn s E ξ ≤ ticksOn s E ω + bill J E P := by
  rw [tally_sum,tally_sum,bill_add,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => u.cost _

theorem Raise.compare (u : Raise s F J P ω ξ) (E : Finset Edge) :
    factor s k h E ω ≤ exp (k*(bill J E P:ℝ)) * factor s k h E ξ := by
  have l := u.load E
  have c : (charge s h E ξ:ℝ) ≤ charge s h E ω + (bill J E P:ℝ) := by
    exact_mod_cast (show charge s h E ξ ≤ charge s h E ω + bill J E P by unfold charge;omega)
  rw [factor,factor,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) k)]

theorem Raise.trial (u : Raise s F J P ω ξ) (a : p ∈ L.labels) (v : p ∉ involved L σ F) :
    choice L σ s k h p ω (σ p) ≤
      exp (k*(bill J (selected L σ p) P:ℝ)) * choice L σ s k h p ξ (σ p) := by
  have d : normalizer L σ s k h p ξ ≤ normalizer L σ s k h p ω := by
    refine Finset.sum_le_sum fun b _ => exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Nat.cast_le.mpr (min_le_min_right _ ?_)) (neg_nonpos.mpr (Nat.cast_nonneg _)))
    rw [tally_sum,tally_sum]
    exact Finset.sum_le_sum fun e t => u.more e (fun y => v (Finset.mem_biUnion.mpr
      ⟨e,y,Finset.mem_filter.mpr ⟨a,b,t⟩⟩))
  unfold choice
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_left (exp_pos _).le (normal_pos ..) d).trans
    (div_le_div_of_nonneg_right (u.compare _) (normal_pos ..).le)

theorem Raise.exterior (u : Raise s (eraser L σ S) J P ω ξ) (g : Gauge) :
    remainder L σ s g S ω ≤ expFee (k*(J.card*(4*P:ℕ):ℝ)) * remainder L σ s g S ξ := by
  unfold remainder expFee
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.prod_le_prod₀ (fun _ _ => choice_pos.le) (fun p t => u.trial
    (h := g.h) (σ := σ) (Finset.mem_sdiff.mp t).1
    (fun w => (Finset.mem_sdiff.mp t).2 (affected_near w)))).trans ?_
  rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,← Nat.cast_sum]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_
    (by positivity))) contrib_pos.le
  exact_mod_cast bill_total (σ := σ) (L := L) (T := L.labels \ cover L S)
    Finset.sdiff_subset J P

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
