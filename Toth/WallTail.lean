module

public import Toth.Towers
public import Toth.Boost

/-! Exact Poisson costs for a saturated boundary and for an overfull single edge. -/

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

namespace Shell

open Filter Real

variable {A M D : Finset Site} {F : Finset Edge} {ω ξ ζ : Sample} {i m n h d : ℕ}
  {s a b : ℝ} {C : Set Site} {L : Finset (Finset Site)}

open Pace

theorem sum_meas (E : Finset Key) : Measurable (sumRings E) :=
  Finset.measurable_fun_sum _ fun z _ =>
    ((measurable_pi_apply z.2).comp (measurable_pi_apply z.1)).fst

theorem count_upper (s : ℝ) (E : Finset Key) (a : ℝ) (ha : 0 ≤ a) (b : ℝ) :
    (law s).real {ω | b ≤ sumRings E ω} ≤
      exp (E.card * ((boost (rate s) a : ℝ)-rate s)-a*b) := by
  let t := E.card * ((boost (rate s) a : ℝ)-rate s)-a*b
  let A := {ω | b ≤ (sumRings E ω:ℝ)}
  have m : MeasurableSet A := measurableSet_le measurable_const (measurable_of_countable _ |>.comp (sum_meas E))
  have k : Local E A := by
    intro ω h ξ e
    have x : sumRings E ω = sumRings E ξ :=
      Finset.sum_congr rfl fun i l => by rw [e _ l]
    simpa only [A,mem_ofPred_eq,← x] using h
  have h := change_rate (rate s) a (-t) m k (fun ω j => by
    rw [neg_neg]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left j ha) _)
  rw [neg_neg] at h
  have q := h.trans (mul_le_of_le_one_right' prob_le_one)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top q).trans (ENNReal.toReal_ofReal
    (exp_pos _).le).le

def extra (s u : ℝ) := (boost (rate s) u:ℝ) - rate s

theorem bound_loss (s : ℝ) (F : Finset Edge) (m : ℕ) :
    (law s).real {ω | ¬ Bound s F m ω} ≤
      (pieces s:ℝ) * F.card * exp (extra s 1 - m) := by
  let L := Finset.range (pieces s) ×ˢ F
  let E (z : Key) := {ω | (m:ℝ) ≤ sumRings {z} ω}
  have t : {ω | ¬ Bound s F m ω} ⊆ ⋃ z ∈ L, E z := by
    intro ω k
    by_contra l
    apply k
    intro i h e a
    by_contra! g
    apply l
    exact mem_iUnion₂.mpr ⟨(i,e),Finset.mem_product.mpr ⟨Finset.mem_range.mpr h,a⟩,
      by simpa [E,sumRings] using g.le⟩
  refine (measureReal_mono t (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  apply le_trans (b := ∑ _z ∈ L, exp (extra s 1 - m))
  · exact Finset.sum_le_sum fun i _ => by
      simpa [extra,E] using count_upper s {i} 1 zero_le_one m
  simp [L]

def boundary (s : ℝ) (A : Finset Site) := Finset.range (pieces s) ×ˢ walls A

theorem ports_le (s : ℝ) (ω : Sample) (A : Finset Site) (C : Set Site) :
    (gates s ω A C).card ≤ (A.filter fun x => x ∈ C).card + sumRings (boundary s A) ω := by
  unfold gates boundary sumRings
  rw [Finset.sum_product]
  refine (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le
    (Finset.card_biUnion_le.trans ?_))
  refine Finset.sum_le_sum fun i _ => Finset.card_image_le.trans ?_
  have l : ((ticks (incident A) (ω i)).filter fun t => door A t.1) =
      ticks (walls A) (ω i) := by
    ext t; simp [mem_ticks,walls,and_comm,and_left_comm]
  rw [l]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ =>
    Finset.card_image_le.trans (Finset.card_range _).le)

def capLoss (s : ℝ) (C : Set Site) (A : Finset Site) (a : ℝ) :=
  exp ((pieces s : ℝ)*(walls A).card*extra s a -
    a * (A.card - ((A.filter fun x => x ∈ C).card:ℝ) - 1))

theorem cap_loss (s : ℝ) (A : Finset Site) (C : Set Site) (ha : 0 ≤ a) :
    (law s).real {ω | ¬ Capacity s C A ω} ≤ capLoss s C A a := by
  let l := (A.card:ℝ) - (A.filter fun x => x ∈ C).card - 1
  apply le_trans _ (show (law s).real {ω | l ≤ sumRings (boundary s A) ω} ≤ capLoss s C A a by
    simpa [l,capLoss,boundary,extra] using count_upper s (boundary s A) a ha l)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω q
  have h : A.card ≤ (A.filter fun x => x ∈ C).card + sumRings (boundary s A) ω + 1 :=
    (le_of_not_gt q).trans (Nat.add_le_add_right (ports_le s ω A C) _)
  change (A.card:ℝ) - (A.filter fun x => x ∈ C).card - 1 ≤ sumRings (boundary s A) ω
  have e : (A.card:ℝ) ≤ ((A.filter fun x => x ∈ C).card:ℝ) +
      sumRings (boundary s A) ω + 1 := by exact_mod_cast h
  linarith

end Shell
end Account
end Room
end Trace
end Toth
