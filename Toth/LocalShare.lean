module

public import Toth.SeamDiscount

/-! Local part of the selection density, uniform on every fibre outside an erasure. -/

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


variable {S T U₁ : Finset Site} {n : ℕ}

def contribution (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (g : Gauge)
    (S : Finset Site) (ω : Sample) := ∏ p ∈ S, choice L σ s k g.h p ω (σ p)

theorem contrib_pos : 0 < contribution L σ s g S ω := Finset.prod_pos fun _ _ => choice_pos

theorem contrib_one : contribution L σ s g S ω ≤ 1 :=
  (Finset.prod_le_prod₀ (g := fun _ => 1) (fun _ _ => choice_pos.le)
    (fun _ _ => choice_le)).trans (by simp)

theorem contrib_split (r : S ⊆ T) :
    contribution L σ s g T ω =
      contribution L σ s g (T \ S) ω * contribution L σ s g S ω :=
  (Finset.prod_sdiff r).symm

theorem contrib_le (r : S ⊆ T) :
    contribution L σ s g T ω ≤ contribution L σ s g S ω := by
  rw [contrib_split r]
  exact mul_le_of_le_one_left contrib_pos.le contrib_one

theorem contrib_meas (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (g : Gauge)
    (S : Finset Site) : Measurable (contribution L σ s g S) :=
  Finset.measurable_fun_prod _ fun _ _ => (factor_meas ..).div
    (Finset.measurable_fun_sum _ fun _ _ => factor_meas ..)

def cover (L : Lattice k D) (S : Finset Site) := grow L.labels S 2

theorem outside_equal (a : EqualOff s (eraser L σ S) ω ξ) :
    contribution L σ s g (L.labels \ cover L S) ω =
      contribution L σ s g (L.labels \ cover L S) ξ := by
  refine Finset.prod_congr rfl fun p t => ?_
  obtain ⟨u,b⟩ := Finset.mem_sdiff.mp t
  rw [untouched a u (fun v => b (affected_near v))]

theorem split_weight (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (g : Gauge)
    (S : Finset Site) (ω : Sample) :
    priceWeight L σ s k g.h ω =
      ENNReal.ofReal (contribution L σ s g (L.labels \ cover L S) ω) *
      ENNReal.ofReal (contribution L σ s g (cover L S) ω) := by
  rw [← ENNReal.ofReal_mul contrib_pos.le,← contrib_split (show cover L S ⊆ L.labels from grow_le)]
  rfl

theorem alert_sum (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (g : Gauge)
    (S : Finset Site) (ω : Sample) :
    (∑ p ∈ S, if (information L σ g s ω).bad p then (intensity k g:ℝ) else 0) =
      (alerts L σ s g S ω).card * (intensity k g:ℝ) := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul];rfl

theorem collected (r : Garden.Regular g) (m : k ≤ g.m) (u : S ⊆ L.labels)
    (p : T ⊆ S) (j : (↑T : Set Site).PairwiseDisjoint (patch L σ)) :
    contribution L σ s g (cover L S) ω ≤
      exp (3 * ticksOn s (eraser L σ S) ω +
        (alerts L σ s g T ω).card * (intensity k g:ℝ) - k * (energy L σ s g T ω:ℝ)) := by
  refine (contrib_le (p.trans (centre u _))).trans ((Finset.prod_le_prod₀
    (fun _ _ => choice_pos.le) (fun i t => single_gain (σ := σ) (ω := ω) (s := s) r m (u (p t)))).trans ?_)
  rw [← Real.exp_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    alert_sum,← Finset.mul_sum,energy,Garden.mass,Nat.cast_sum,exp_le_exp]
  have c := disjoint_counts j (J := eraser L σ S) (fun _ l => patch_sub (p l)) s ω
  have q := Nat.cast_le (α := ℝ) |>.mpr c
  rw [Nat.cast_sum] at q
  linarith

def discount (k n : ℕ) : ℝ := k * (n:ℝ) / 256

def manyAlerts (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (g : Gauge)
    (S : Finset Site) (n : ℕ) := {ω | ∃ U ⊆ S, (↑U : Set Site).PairwiseDisjoint (patch L σ) ∧
      discount k n ≤ U.card * (intensity k g:ℝ) ∧ U ⊆ alerts L σ s g S ω}

theorem discount_cases (z : Garden.Regular g) (d : k ≤ g.m)
    (a : S ⊆ L.labels) (i : n ≤ energy L σ s g S ω) :
    contribution L σ s g (cover L S) ω ≤ exp (-discount k n) ∨
      discount k n ≤ ticksOn s (eraser L σ S) ω ∨
      ω ∈ manyAlerts L σ s g S n := by
  obtain ⟨T,b,o,q⟩ := spread_patch L σ S (rateAt g (information L σ g s ω))
  by_cases e : discount k n ≤ (alerts L σ s g T ω).card * (intensity k g:ℝ)
  · have f : alerts L σ s g T ω ⊆ T := Finset.filter_subset ..
    exact .inr (.inr ⟨_,f.trans b,Set.Pairwise.mono f o,e,Finset.filter_subset_filter _ b⟩)
  by_cases w : discount k n ≤ ticksOn s (eraser L σ S) ω
  · exact .inr (.inl w)
  refine .inl ((collected (s := s) (ω := ω) z d a b o).trans (exp_le_exp.mpr ?_))
  have y : (n:ℝ) ≤ 49 * (energy L σ s g T ω:ℝ) := by
    exact_mod_cast (show n ≤ 49 * energy L σ s g T ω from i.trans q)
  have h := mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α := ℝ) k)
  unfold discount at *
  linarith [show 0 ≤ (k:ℝ)*n by positivity]

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
