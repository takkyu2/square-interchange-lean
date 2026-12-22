module

public import Toth.PremiumWall

/-! Logarithmic loss in a refreshable region is controlled, up to an exponential error, by the loss on a single surrounding ring. -/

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

open Toth.Change
variable {c e : Layer} {F V : Finset Edge} {u t : Tick}
  {T : Finset U} {n N : ℕ} {a r : ℝ}

open Shell
variable {m L j : ℕ} {Y : Finset Site → ℕ}

variable {R Q P₀ X₀ B₀ U₀ : ℝ} {G : Group} {S : Set Sample}


structure Ring (s : ℝ) (W G H : Group) (C : Set Site) (F V : Finset Edge)
    (d n L : ℕ) (a R Q P₀ X : ℝ) (v : Score) (ω : Sample) : Prop where
  inner : G ⊆ H
  outer : H ⊆ W
  complete : ∀ A ∈ G, walls A ⊆ F
  quota : Quota s F V n (exp R) a ω
  small : a ≤ 1
  count : (W.card:ℝ) + 1 ≤ exp R
  free : ∀ A ∈ W, A ∉ H → Disjoint (incident A) F
  guard : ∀ A ∈ H, walls A ⊆ V
  allowance : ∀ A ∈ H, Allowance s A C ω d R P₀
  cost : ∀ A ∈ H, A ∉ G → (exponent s A C ω d:ℝ) ≤ Q
  regular : ∀ A ∈ H, A ∉ G →
    (gates s ω A C).card + 1 < A.card ∧ Separated s A ω (width a L)
  renewal : ∀ ζ, let ξ := replace F ω ζ
    timed s F V a ω ξ → ∀ η, let χ := replace (H.biUnion core) ξ η
    (∀ A ∈ W, book s χ A C = book s ω A C) → v ω ≤ expFee X * v χ

theorem Ring.feasible (z : Ring s W G H C F V d n L a R Q P₀ X₀ v ω) :
    Feasible s W C F V n a (exp R) v (v ω)
      (expFee (basePrice s F n H R P₀ X₀ + Q*(load s H a L ω - load s G a L ω))) ω := by
  have r : 0 ≤ R := zero_le_one.trans (exp_le_exp.mp z.quota.fee)
  exact ⟨z.quota,H,z.outer,z.free,d,fun A => a * exp (-wallLoss s G a L ω A),
    fun A => denomination R (wallLoss s G a L ω A),expFee X₀,fun A w =>
    ⟨z.guard _ w,(z.allowance A w).pay z.complete z.quota z.small (z.regular A w)⟩,
    price_total z.inner r z.allowance z.cost z.count,z.renewal⟩

def reserveLimit (s : ℝ) (G H : Group) (F : Finset Edge) (n m L : ℕ) (R P₀ X B : ℝ) :=
  (m:ℝ)*(basePrice s F n H R P₀ X + 1 + (G.card*log (L+1)+B))

def burst (s : ℝ) (G H : Group) (m L : ℕ) (a Q U : ℝ) :=
  {ω | U + m*Q*(load s H a L ω - load s G a L ω) ≤ load s G a L ω}

theorem burst_meas (s : ℝ) (G H : Group) (m L : ℕ) (a Q U : ℝ) :
    MeasurableSet (burst s G H m L a Q U) :=
  measurableSet_le (measurable_const.add (measurable_const.mul
    ((load_meas ..).sub (load_meas ..)))) (load_meas ..)

theorem Ring.hazard (z : Ring s W G H C F V d n L a R Q P₀ X₀ v ω)
    (h : reserveLimit s G H F n m L R P₀ X₀ B₀ ≤ U₀) (pm : 0 < m)
    (e : ω ∈ burst s G H m L a Q U₀) (l : p ω = v ω) :
    Imbalance s W G C F V n m L a (exp R) a p v (G.card*log (L+1)+B₀) ω := by
  refine ⟨fun A k i u x t => z.quota.count i u x (z.quota.edge (z.complete A k t)),?_⟩
  rw [l]
  apply z.feasible.raise
  apply expFee_mono
  rw [le_sub_iff_add_le,le_sub_iff_add_le,le_div_iff₀ (by positivity)]
  have x := le_trans (add_le_add_left h _) (show U₀ + _ ≤ _ from e)
  unfold reserveLimit at x
  linarith


theorem Mesh.burst_cost (hs : 0 < s) (u : Separate W) (z : Measurable v)
    (q : MeasurableSet S) (e : Mesh s G m n a) (pm : 0 < m)
    (i : ∀ A ∈ G, walls A ⊆ F)
    (h : reserveLimit s G H F n m L R P₀ X₀ B₀ ≤ U₀)
    (f : ∀ᵐ ω ∂law s, ω ∈ S → v ω ≠ 0 → Ring s W G H C F V d n L a R Q P₀ X₀ v ω) :
    (∫⁻ ω, (S ∩ burst s G H m L a Q U₀).indicator v ω ∂law s) ≤
      expFee (-B₀) * ∫⁻ ω, v ω ∂law s := by
  have j := z.indicator (q.inter (burst_meas s G H m L a Q U₀))
  rw [show -B₀ = G.card*log (L+1)-(G.card*log (L+1)+B₀) by ring]
  apply e.total (C := C) (V := V) (r := exp R) (b := a) (L := L) hs u z j i
  filter_upwards [f] with ω k l
  have x := Set.mem_of_indicator_ne_zero l
  rw [Set.indicator_of_mem x] at l
  exact (k x.1 l).hazard h pm x.2 (Set.indicator_of_mem x _)


end Renewal
end Account
end Room
end Trace
end Toth
