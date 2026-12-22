module

public import Toth.Clearance
public import Toth.WallTail

/-! Exact cost of a complete blank and an explicit net gain from deleting excess rings. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Toth

namespace Records
namespace Given

open Marks Function

variable {s : ℝ} {J F : Finset Edge} {X Y E Q : Set Sample} {k : ℝ≥0∞}
  {ω ξ ζ : Sample}


open Trace Trace.Room.Account.Shell Trace.Pace Slots Real

def emptyClock (s : ℝ) (J : Finset Edge) :=
  {ω : Sample | ∀ i < pieces s, ∀ e ∈ J, (ω i e).1 = 0}

def busy (s : ℝ) (J : Finset Edge) (m : ℝ) :=
  {ω : Sample | m ≤ sumRings (Finset.range (pieces s) ×ˢ J) ω}

theorem empty_meas (s : ℝ) (J : Finset Edge) : MeasurableSet (emptyClock s J) :=
  (Measurable.forall fun _ => Measurable.forall fun _ =>
    Measurable.forall fun _ => Measurable.forall fun _ =>
      measurableSet_setOfPred.mp (measurableSet_eq_fun
        ((measurable_pi_apply _).comp (measurable_pi_apply _)).fst measurable_const)).setOf

theorem empty_local (s : ℝ) (J : Finset Edge) : OnEdges J (· ∈ emptyClock s J) := by
  intro ω ξ e
  apply propext
  exact ⟨fun h i l x m => by rw [← e i x m];exact h i l x m,
    fun h i l x m => by rw [e i x m];exact h i l x m⟩

theorem busy_local (s : ℝ) (J : Finset Edge) (m : ℝ) :
    OnEdges J (· ∈ busy s J m) := by
  intro ω ξ e
  have t : sumRings (Finset.range (pieces s) ×ˢ J) ω = sumRings (Finset.range (pieces s) ×ˢ J) ξ :=
    Finset.sum_congr rfl fun x h => by rw [e _ _ (Finset.mem_product.mp h).2]
  simp [busy,t]

theorem empty_iff : ω ∈ emptyClock s J ↔ Slots.record s J ω = fun _ => [] := by
  constructor
  · intro h
    funext i
    change (word J (ω i)).map Prod.fst = []
    rw [List.map_eq_nil_iff]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t l
    obtain ⟨u,b⟩ := mem_word.mp l
    rw [h i (Finset.mem_range.mp i.property) t.1 u] at b
    exact Nat.not_lt_zero _ b
  intro h i m e d
  have v : (word J (ω i)).map Prod.fst = [] := congrFun h ⟨i,Finset.mem_range.mpr m⟩
  by_contra y
  have t : (e,0) ∈ word J (ω i) := mem_word.mpr ⟨d,Nat.pos_of_ne_zero y⟩
  exact List.not_mem_nil ((List.map_eq_nil_iff.mp v) ▸ t)

theorem empty_mass (s : ℝ) (J : Finset Edge) :
    (law s).real (emptyClock s J) = exp (-((pieces s:ℝ)*J.card) * rate s) := by
  have e : emptyClock s J = {ω | Slots.record s J ω = fun _ => []} := by ext;exact empty_iff
  rw [e,record_prob _ _ _ (by simp)]
  simp only [Slots.weight,List.length_nil,Nat.factorial_zero,Nat.cast_one,pow_zero,
    mul_one,div_one,Finset.prod_const,Finset.card_univ,Fintype.card_coe,Finset.card_range]
  rw [← exp_nat_mul,← exp_nat_mul]
  congr 1
  ring

def wipeCost (s : ℝ) (J : Finset Edge) (a m : ℝ) :=
  ENNReal.ofReal (exp ((pieces s:ℝ)*J.card*boost (rate s) a-a*m))

theorem wipe_ratio (s : ℝ) (J : Finset Edge) (m : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    law s (busy s J m) ≤ wipeCost s J a m * law s (emptyClock s J) := by
  have u := count_upper s (Finset.range (pieces s) ×ˢ J) a ha m
  rw [Finset.card_product,Finset.card_range,Nat.cast_mul] at u
  rw [← ofReal_measureReal (μ := law s) (s := busy s J m),
    ← ofReal_measureReal (μ := law s) (s := emptyClock s J),empty_mass,
    wipeCost,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  refine ENNReal.ofReal_le_ofReal (u.trans ?_)
  exact le_of_eq (congrArg exp (by ring))

theorem wipe (h : MeasurableSet X) {m a : ℝ} (e : X ⊆ busy s J m) (ha : 0 ≤ a) :
    law s X ≤ wipeCost s J a m * law s (reset s J (emptyClock s J) X) :=
  erase_of h (empty_meas ..) (empty_local s J) (busy_local s J m) e (wipe_ratio s J m ha)

end Given
end Records
end Toth
