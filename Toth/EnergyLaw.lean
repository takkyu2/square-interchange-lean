module

public import Toth.Discounted

/-! A fixed set of centres has an exponentially small energy tail after summing over all surveys. -/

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


variable {S T : Finset Site} {n : ℕ}

theorem cover_size (L : Lattice k D) (S : Finset Site) : (cover L S).card ≤ 25*S.card := by
  refine (Finset.card_biUnion_le ..).trans ((Finset.sum_le_sum (g := fun _ => 25)
    (fun _ _ => disk_size ..)).trans ?_)
  simp [mul_comm]

theorem remainder_sum (L : Lattice k D) (s : ℝ) (g : Gauge) (S : Finset Site) (ω : Sample) :
    ∑ σ : Survey L, remainder L (extend σ) s g S ω =
      ENNReal.ofReal (((k:ℝ)+1)^(cover L S).card) := by
  let A := L.labels \ cover L S
  let B := Finset.univ.filter fun p : ↥L.labels => p.val ∈ A
  have u : A ⊆ L.labels := Finset.sdiff_subset
  have j : B.card = A.card := by
    refine Finset.card_bij (fun p _ => p.val) (fun _ b => (Finset.mem_filter.mp b).2)
      (fun _ _ _ _ => Subtype.ext) ?_
    exact fun p l => ⟨⟨p,u l⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩,rfl⟩
  have e : (cover L S).card + B.card = L.labels.card := by
    rw [j,add_comm];exact Finset.card_sdiff_add_card_eq_card (show cover L S ⊆ L.labels from grow_le)
  have v := (sequential L s k g.h ω).sum B
  rw [Fintype.card_fin,Fintype.card_coe,Nat.cast_add,Nat.cast_one,← e,pow_add] at v
  have q := mul_right_cancel₀ (by positivity : ((k:ℝ)+1)^B.card ≠ 0) v
  unfold remainder
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => contrib_pos.le),← q]
  apply congrArg ENNReal.ofReal
  refine Finset.sum_congr (by ext;simp) fun σ _ => Eq.symm ?_
  refine Finset.prod_bij (fun p _ => p.val) (fun _ b => (Finset.mem_filter.mp b).2)
    (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · exact fun p l => ⟨⟨p,u l⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩,rfl⟩
  intro p _
  simp [lawOf]

theorem energy_eq (a : S ⊆ L.labels)
    (e : scan s (Scores L σ id) (extreme g.m) ω = scan s (Scores L σ id) (extreme g.m) ξ) :
    energy L σ s g S ω = energy L σ s g S ξ := by
  refine Finset.sum_congr rfl fun p i => ?_
  have u := identified injective_id e (a i)
  simp [rateAt,extra,u]

theorem energy_meas (a : S ⊆ L.labels) :
    MeasurableSet {ω | n ≤ energy L σ s g S ω} := by
  refine countable_event (scan_meas s (Scores L σ id) (extreme g.m)) ?_
  intro ω r ξ y
  exact le_trans r (energy_eq a y.symm).le

theorem rem_meas (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (g : Gauge) (S : Finset Site) :
    Measurable (remainder L σ s g S) := (contrib_meas ..).ennreal_ofReal

theorem one_energy (q : Normal s k k g.h g.m) (r : Garden.Regular g)
    (a : S ⊆ L.labels) (σ : Site → Fin (k+1)) (n : ℕ) :
    weighted s (selection L σ s g) {ω | n ≤ energy L σ s g S ω} ≤
      (∫⁻ ω, remainder L σ s g S ω ∂law s) * expFee (inputPrice s k S.card n) := by
  let X := {ω | n ≤ energy L σ s g S ω}
  have e : MeasurableSet X := energy_meas a
  have m : Measurable (selection L σ s g) := priceWeight_meas ..
  rw [weighted_eq _ _ e,Billing.total,restricted,← refresh_law (m.indicator e) s (eraser L σ S),
    ← lintegral_mul_const _ (rem_meas ..)]
  exact lintegral_mono (input_bound q r a (restricted_le _ X)
    (fun _ b => Set.mem_of_indicator_ne_zero b))

def tailPrice (s : ℝ) (k i n : ℕ) := 25*k*(i:ℝ) + inputPrice s k i n

theorem energy_tail (q : Normal s k k g.h g.m) (r : Garden.Regular g)
    (a : S ⊆ L.labels) (n : ℕ) :
    (∑ σ : Survey L, weighted s (selection L (extend σ) s g)
      {ω | n ≤ energy L (extend σ) s g S ω}) ≤ expFee (tailPrice s k S.card n) := by
  refine (Finset.sum_le_sum (fun σ _ => one_energy q r a (extend σ) n)).trans ?_
  rw [← Finset.sum_mul,← lintegral_finsetSum _ (fun _ _ => rem_meas ..)]
  simp only [remainder_sum,lintegral_const,measure_univ,mul_one,tailPrice,expFee_add]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp k) _).trans ?_
  rw [← Real.exp_nat_mul,exp_le_exp]
  have h : ((cover L S).card:ℝ) ≤ 25 * S.card := by exact_mod_cast cover_size L S
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k)]

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
