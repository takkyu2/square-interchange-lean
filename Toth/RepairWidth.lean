module

public import Toth.PerRoom

/-! A geometric diameter bound for every paid repair and a uniform bound on the number of possible roots. -/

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


open KeyEdit
variable {S : Finset Site} {n M a₀ : ℕ} {R₀ R₁ R₂ : Event} {μ : Measure Sample}

theorem labels_le (L : Lattice k D) : L.labels.card ≤ D.card := by
  apply Finset.card_le_card_of_injOn L.anchor (fun x h => L.site h)
  intro x hx y hy e
  apply L.same hx hy
  rw [e]
  have t := L.pos
  simp [rad,Budgeting.separation]
  omega

theorem room_span (i : x ∈ room L σ p) (j : y ∈ room L σ p) : span x y ≤ 56*k := by
  have a := near_bound i
  have b := near_bound j
  unfold span at *
  omega

theorem anchor_step (u : p ∈ L.labels) (v : q ∈ L.labels) (b : span p q = 1) :
    span (L.anchor p) (L.anchor q) ≤ 56*k+1 := by
  obtain ⟨e,t⟩ := common_bond (σ := fun _ => 0) u v b
  have h : span e.1 (tip e) ≤ 1 := by simp [span,tip]; cases e.2 <;> decide
  rcases t with ⟨a,b⟩|⟨a,b⟩ <;> have c := near_bound a <;> have d := near_bound b <;>
    unfold span at * <;> omega

theorem trail_span {l : List Garden.Link} (b : U ⊆ L.labels) (t : Garden.Trail U p q l) :
    span (L.anchor p) (L.anchor q) ≤ (56*k+1) * l.length := by
  induction t with
  | stay => simp [span]
  | next u e w ih =>
    rw [List.length_cons,Nat.mul_succ,add_comm _ (56*k+1)]
    exact (span_triangle ..).trans (Nat.add_le_add (anchor_step (b u) (b w.left) e) ih)

def reachCap (k m : ℕ) := 56*k + (56*k+1) * (33*m)

theorem width_cap (v : Family s g a₀ k N M) (f : FixedPlan L σ g s S B n ω)
    (e : n ≤ m) (i : x ∈ precinct L σ (repairBody L g S B))
    (j : y ∈ precinct L σ (repairBody L g S B)) : span x y ≤ reachCap k m := by
  obtain ⟨⟨z,h⟩,t⟩ := f
  obtain ⟨x₁,x₂⟩ := precinct_mem.mp i
  obtain ⟨y₁,y₂⟩ := precinct_mem.mp j
  have u := linked_region L (Complete.toCandidate h).connected v.regular _ x₂ _ y₂
  have l := (h.extent_le v.regular (t.le.trans e)).trans (v.allow_le _)
  have a := (trail_span (L := L) region_le u.steps).trans
    (Nat.mul_le_mul_left _ (u.length.trans (Nat.mul_le_mul_left 33 l)))
  have d := near_bound (L := L) (σ := σ) (area_mem.mpr ⟨x₁,rfl⟩)
  have d' := near_bound (L := L) (σ := σ) (area_mem.mpr ⟨y₁,rfl⟩)
  unfold reachCap
  have w := span_triangle x (L.anchor (owner L σ x)) y
  have w' := span_triangle (L.anchor (owner L σ x)) (L.anchor (owner L σ y)) y
  have r : span (L.anchor (owner L σ y)) y ≤ 28*k := by unfold span at d' ⊢;omega
  omega

def withinCap (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ) (m : ℕ) :=
  (⋃ x ∈ L.labels, oversize L σ g s x m)ᶜ

theorem withinCap.limit (h : ω ∈ withinCap L σ g s m) (r : Garden.Regular g)
    (a : repair g L.labels (information L σ g s ω) z S B) :
    energy L σ s g S ω < m := by
  have u := (Complete.toCandidate a).connected.here
  by_contra! e
  exact h (mem_iUnion₂.mpr ⟨z,region_le u,too_large r a u e⟩)

def granted (L : Lattice k D) (g : Gauge) (s : ℝ) (m : ℕ) :=
  Measure.sum fun σ : Survey L =>
    (weighted s (selection L (extend σ) s g)).restrict (withinCap L (extend σ) g s m)

theorem granted_le (L : Lattice k D) (g : Gauge) (s : ℝ) (m : ℕ) :
    granted L g s m ≤ law s := by
  refine le_trans (b := Measure.sum fun σ : Survey L => weighted s (selection L (extend σ) s g))
    ?_ (sum_law L s k g.h).le
  apply Measure.le_iff.mpr
  intro T h
  rw [granted,Measure.sum_apply _ h,Measure.sum_apply _ h]
  exact tsum_le_tsum fun σ => Measure.restrict_le_self T

theorem total_grant (L : Lattice k D) (v : Family s g a₀ k N M) (u : g.b ≤ m) :
    1 ≤ granted L g s m univ + (D.card:ℝ≥0∞) * expFee (-(m:ℝ)) := by
  let μ (σ : Survey L) := weighted s (selection L (extend σ) s g)
  have f : (∑ σ, μ σ univ) = 1 := by
    have y : (Measure.sum μ) univ = 1 := by
      change (Measure.sum fun σ : Survey L => weighted s (priceWeight L (extend σ) s k g.h)) univ = _
      rw [sum_law,measure_univ]
    rwa [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype] at y
  rw [← f,granted,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [Measure.restrict_apply_univ]
  refine le_trans (b := ∑ σ, (μ σ (withinCap L (extend σ) g s m) +
    ∑ x ∈ L.labels, μ σ (oversize L (extend σ) g s x m))) ?_ ?_
  · apply Finset.sum_le_sum
    intro σ _
    have a := measure_union_le (μ := μ σ) (withinCap L (extend σ) g s m)
      (withinCap L (extend σ) g s m)ᶜ
    rw [union_compl_self] at a
    refine a.trans (add_le_add le_rfl ?_)
    rw [withinCap,compl_compl]
    exact measure_biUnion_finset_le ..
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := Finset.univ) (t := L.labels)]
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_sum fun x _ => oversized_bound (L := L) v.norm v.regular v.decay x u).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (labels_le L)) bot_le

theorem grant_weight (L : Lattice k D) (g : Gauge) (s : ℝ) (m : ℕ) (a : Known R₀) :
    KeyEdit.weight (granted L g s m) R₀ =
      ∑' σ : Survey L, KeyEdit.weight (weighted s (selection L (extend σ) s g))
        (restrictTo (withinCap L (extend σ) g s m) R₀) := by
  rw [granted,weight_sum _ a]
  apply tsum_congr
  intro σ
  apply tsum_congr
  intro z
  rw [Measure.restrict_apply (a _),inter_comm]
  rfl

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
