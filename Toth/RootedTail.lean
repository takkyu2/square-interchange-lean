module

public import Toth.LocalShapes

/-! A joint tail bound over all repairs containing a prescribed room, with the survey sum taken before the geometric sum. -/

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


variable {S : Finset Site} {n : ℕ}

def candidates (V : Finset Site) (g : Gauge) (x : Site) (n : ℕ) :=
  (Garden.shapes V g.w x (allowance g n)).filter fun c =>
    c.1 ⊆ V ∧ 0 < c.1.card ∧ c.1.card ≤ allowance g n

theorem candidates_size (V : Finset Site) (g : Gauge) (x : Site) (n : ℕ) :
    (candidates V g x n).card ≤ alphabet g.w ^ allowance g n := by
  by_cases l : 0 < allowance g n
  · exact (Finset.card_filter_le ..).trans (shapes_size V _ x l)
  have v : candidates V g x n = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun c t => ?_
    exact l ((Finset.mem_filter.mp t).2.2.1.trans_le (Finset.mem_filter.mp t).2.2.2)
  simp [v]

def extremeAt (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge)
    (s : ℝ) (x : Site) (n : ℕ) :=
  ⋃ c ∈ candidates L.labels g x n, {ω | n ≤ energy L σ s g c.1 ω}

theorem covered_at (r : Garden.Regular g)
    (a : repair g L.labels (information L σ g s ω) z S B)
    (t : x ∈ Garden.region g L.labels S B) :
    ω ∈ extremeAt L σ g s x (energy L σ s g S ω) := by
  have b := a.extent_le r le_rfl
  exact mem_iUnion₂.mpr ⟨(S,B),Finset.mem_filter.mpr ⟨a.rooted r le_rfl t,
    (Complete.toCandidate a).sub,a.positive r,(Nat.le_add_right _ _).trans b⟩,Set.mem_ofPred.mpr (le_refl _)⟩

def shapeCost (g : Gauge) (n : ℕ) : ℝ :=
  allowance g n * log (alphabet g.w)

theorem alphabet_pos (w : ℕ) : 0 < alphabet w := by
  have h : 0 < Garden.letters w := letters_ge w
  unfold alphabet;positivity

theorem shape_power (g : Gauge) (n : ℕ) :
    (alphabet g.w ^ allowance g n : ℕ) = expFee (shapeCost g n) := by
  have a : (0:ℝ) < alphabet g.w := by exact_mod_cast alphabet_pos g.w
  rw [expFee,shapeCost,Real.exp_nat_mul,Real.exp_log a,ENNReal.ofReal_pow a.le,
    ENNReal.ofReal_natCast,Nat.cast_pow]

theorem tail_mono {i j : ℕ} (q : i ≤ j) (s : ℝ) (k n : ℕ) :
    tailPrice s k i n ≤ tailPrice s k j n := by
  have h : 0 ≤ overhead s k := zero_le_one.trans (overhead_ge ..)
  unfold tailPrice inputPrice
  gcongr

theorem extreme_bound (q : Normal s k k g.h g.m) (r : Garden.Regular g) (x : Site) (n : ℕ) :
    (∑ σ : Survey L, weighted s (selection L (extend σ) s g)
      (extremeAt L (extend σ) g s x n)) ≤
      expFee (shapeCost g n + tailPrice s k (allowance g n) n) := by
  let F := candidates L.labels g x n
  refine (Finset.sum_le_sum fun σ _ => measure_biUnion_finset_le F
    (fun c => {ω | n ≤ energy L (extend σ) s g c.1 ω})).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => expFee (tailPrice s k (allowance g n) n)) ?_).trans ?_
  · intro c t
    obtain ⟨u,_,v⟩ := (Finset.mem_filter.mp t).2
    exact (energy_tail q r u n).trans (expFee_mono (tail_mono v ..))
  rw [Finset.sum_const,nsmul_eq_mul,expFee_add,← shape_power]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (candidates_size ..)) bot_le

theorem series_drop (c : ℝ) :
    (∑' i : ℕ, expFee (c - i)) ≤ expFee (c+1) := by
  have h : expFee (-1) ≤ (2:ℝ≥0∞)⁻¹ := by
    rw [expFee,Real.exp_neg,ENNReal.ofReal_inv_of_pos (exp_pos _)]
    exact ENNReal.inv_le_inv.mpr (by
      rw [← ENNReal.ofReal_ofNat (n := 2)]
      exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp 1]))
  refine (tsum_le_tsum (g := fun i : ℕ => expFee c * (2:ℝ≥0∞)⁻¹ ^ i) ?_).trans ?_
  · intro i
    simpa [expFee_pow,← expFee_add,sub_eq_add_neg] using mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ bot_le h i) (show 0 ≤ expFee c from bot_le)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,mul_two]
  exact expFee_factor _

def oversize (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge)
    (s : ℝ) (x : Site) (n : ℕ) :=
  ⋃ i : ℕ, extremeAt L σ g s x (n+i)

theorem too_large (r : Garden.Regular g)
    (a : repair g L.labels (information L σ g s ω) z S B)
    (t : x ∈ Garden.region g L.labels S B) (h : n ≤ energy L σ s g S ω) :
    ω ∈ oversize L σ g s x n :=
  mem_iUnion.mpr ⟨energy L σ s g S ω - n,by rw [Nat.add_sub_of_le h]; exact covered_at r a t⟩

def Decay (g : Gauge) (s : ℝ) (k : ℕ) :=
  ∀ n : ℕ, g.b ≤ n → shapeCost g n + tailPrice s k (allowance g n) n ≤ -2 * (n:ℝ)

theorem oversized_bound (q : Normal s k k g.h g.m) (r : Garden.Regular g)
    (w : Decay g s k) (x : Site) (a : g.b ≤ n) :
    (∑ σ : Survey L, weighted s (selection L (extend σ) s g)
      (oversize L (extend σ) g s x n)) ≤ expFee (-(n:ℝ)) := by
  refine (Finset.sum_le_sum fun σ _ => measure_iUnion_le (fun i : ℕ =>
    extremeAt L (extend σ) g s x (n+i))).trans ?_
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine (tsum_le_tsum (g := fun i : ℕ => expFee (-(n:ℝ)-1-i)) ?_).trans
    ((series_drop _).trans (by rw [sub_add_cancel]))
  intro i
  refine (extreme_bound q r x (n+i)).trans <| expFee_mono <|
    (w _ (a.trans (Nat.le_add_right n i))).trans ?_
  have t := Nat.cast_le (α := ℝ) |>.mpr (show 1 ≤ n from r.start.trans_le a)
  push_cast at *
  linarith [Nat.cast_nonneg (α := ℝ) i]

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
