module

public import Toth.AlarmCost

/-! Conditional upper bound for the input of a repair, including the adaptive density. -/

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


variable {S T : Finset Site} {n : ℕ} {v₀ : Score}

def remainder (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (g : Gauge)
    (S : Finset Site) (ω : Sample) :=
  ENNReal.ofReal (contribution L σ s g (L.labels \ cover L S) ω)

def selection (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (g : Gauge) :=
  priceWeight L σ s k g.h

theorem cheaper (S : Finset Site) :
    selection L σ s g ω ≤ remainder L σ s g S ω := by
  rw [selection,split_weight L σ s g S ω]
  exact mul_le_of_le_one_right' ((ENNReal.ofReal_le_ofReal contrib_one).trans ENNReal.ofReal_one.le)

theorem remainder_fixed (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (g : Gauge)
    (S : Finset Site) (ω ξ : Sample) :
    remainder L σ s g S (replace (eraser L σ S) ω ξ) = remainder L σ s g S ω :=
  congrArg ENNReal.ofReal (outside_equal (fun i _ e l => by simp [replace,l]))

def overhead (s : ℝ) (k : ℕ) := pieces s * (patchSize k:ℝ) * |Shell.extra s 1| + 1

def inputPrice (s : ℝ) (k i n : ℕ) := overhead s k * i - discount k n + 2

theorem overhead_ge (s : ℝ) (k : ℕ) : 1 ≤ overhead s k := by
  unfold overhead
  exact le_add_of_nonneg_left (by positivity)

theorem charge_rings (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ)
    (S : Finset Site) (n : ℕ) (ω : Sample) :
    law s {ξ | discount k n ≤ ticksOn s (eraser L σ S) (replace (eraser L σ S) ω ξ)} ≤
      expFee (overhead s k * S.card - discount k n) := by
  refine (busy_conditional s (eraser L σ S) zero_le_one (discount k n) ω).trans (expFee_mono ?_)
  rw [one_mul]
  apply sub_le_sub_right
  refine le_trans (b := pieces s * ((eraser L σ S).card:ℝ) * |Shell.extra s 1|)
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) ?_
  refine le_trans (b := pieces s * (S.card * (patchSize k:ℝ)) * |Shell.extra s 1|) ?_ ?_
  · gcongr
    exact_mod_cast eraser_size L σ S
  unfold overhead
  linarith [Nat.cast_nonneg (α := ℝ) S.card]

theorem masked_cap {p : Score} {S : Set Sample} {Q b : ℝ≥0∞}
    (h : law s S ≤ b) (v : ∀ ω, p ω ≤ Q)
    (u : ∀ ω, ω ∉ S → p ω ≤ Q*b) :
    (∫⁻ ω, p ω ∂law s) ≤ Q * (b+b) := by
  let A := toMeasurable (law s) S
  have m : MeasurableSet A := measurableSet_toMeasurable ..
  have r : law s A ≤ b := (measure_toMeasurable (μ := law s) S).le.trans h
  have d : ∀ ω, p ω ≤ A.indicator (fun _ => Q) ω + Q*b := by
    intro ω
    by_cases a : ω ∈ A
    · rw [indicator_of_mem a]
      exact (v ω).trans (le_add_of_nonneg_right bot_le)
    exact (u ω (fun l => a (subset_toMeasurable _ _ l))).trans (le_add_of_nonneg_left bot_le)
  refine (lintegral_mono d).trans ?_
  rw [lintegral_add_left (measurable_const.indicator m),lintegral_indicator m,
    setLIntegral_const,lintegral_const,measure_univ,mul_one,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left r bot_le) le_rfl

theorem input_bound (q : Normal s k k g.h g.m) (r : Garden.Regular g) (a : S ⊆ L.labels)
    (u : ∀ ω, v₀ ω ≤ selection L σ s g ω) (p : ∀ ω, v₀ ω ≠ 0 → n ≤ energy L σ s g S ω)
    (ω : Sample) :
    refresh s (eraser L σ S) v₀ ω ≤ remainder L σ s g S ω *
      expFee (inputPrice s k S.card n) := by
  let F := eraser L σ S
  let X := {ξ | replace F ω ξ ∈ manyAlerts L σ s g S n}
  let Y := {ξ | discount k n ≤ ticksOn s F (replace F ω ξ)}
  let c := overhead s k * S.card - discount k n
  have t : (S.card:ℝ) - discount k n ≤ c :=
    sub_le_sub_right (le_mul_of_one_le_left (by positivity) (overhead_ge ..)) _
  have y : law s (X ∪ Y) ≤ expFee (c+1) := by
    refine (measure_union_le ..).trans <| (add_le_add ?_ (charge_rings L σ s S n ω)).trans
      (expFee_factor c)
    exact (measure_mono (fun _ v => alerts_reset v a)).trans
      ((alerts_probability q r a n).trans (expFee_mono t))
  have t₁ : -discount k n ≤ c+1 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((expFee_factor (c+1)).trans
    (expFee_mono (show c+1+1 ≤ inputPrice s k S.card n by unfold inputPrice c;linarith))) bot_le)
  refine masked_cap y ?_ ?_
  · intro ξ
    exact (u _).trans ((cheaper S).trans (remainder_fixed ..).le)
  intro ξ l
  by_cases i : v₀ (replace F ω ξ) = 0
  · exact i.le.trans bot_le
  have o := (discount_cases r (by have := q.base.diam;omega) a (p _ i)).resolve_right
    (fun z => l z.symm)
  refine (u _).trans ?_
  rw [selection,split_weight L σ s g S,← remainder_fixed L σ s g S ω ξ]
  exact mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal o).trans (expFee_mono t₁)) bot_le

theorem conditional_payment {Y : Set Sample} {price : ℝ}
    (q : Normal s k k g.h g.m) (r : Garden.Regular g) (a : S ⊆ L.labels)
    (e : MeasurableSet X) (w : MeasurableSet Y) (b : ∀ ω ∈ X, n ≤ energy L σ s g S ω)
    (u : ∀ ω ∈ X, remainder L σ s g S ω ≤ expFee price *
      refresh s (eraser L σ S) (restricted (selection L σ s g) Y) ω) :
    weighted s (selection L σ s g) X ≤ expFee (price + inputPrice s k S.card n) *
      weighted s (selection L σ s g) Y := by
  let v := selection L σ s g
  let F := eraser L σ S
  have m : Measurable v := priceWeight_meas ..
  have g₀ := m.indicator e
  have h₀ := m.indicator w
  rw [weighted_eq _ _ e,weighted_eq _ _ w,Billing.total,Billing.total,restricted,restricted,
    ← refresh_law g₀ s F,← refresh_law h₀ s F,← lintegral_const_mul _ (refresh_meas h₀ s F)]
  apply lintegral_mono
  intro ω
  by_cases c : ∃ ξ, replace F ω ξ ∈ X
  · obtain ⟨ξ,z⟩ := c
    have o := u _ z
    rw [remainder_fixed,Renewal.refresh_fixed] at o
    refine (input_bound (v₀ := X.indicator v) q r a (restricted_le v X)
      (fun _ m => b _ (Set.mem_of_indicator_ne_zero m)) ω).trans ?_
    dsimp only
    rw [expFee_add,mul_right_comm]
    exact mul_le_mul_of_nonneg_right o bot_le
  have o : (fun ξ => X.indicator v (replace F ω ξ)) = fun _ => 0 :=
    funext fun ξ => Set.indicator_of_notMem (fun l => c ⟨ξ,l⟩) _
  unfold refresh
  rw [o,lintegral_zero]
  exact bot_le

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
