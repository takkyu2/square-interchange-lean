module

public import Toth.RimPrice

/-! The input estimate on a larger resampling set, allowing a different exterior density on each input. -/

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


variable {S : Finset Site} {n : ℕ} {v₀ : Score} {Q : ℝ≥0∞}

theorem joint_input (q : Normal s k k g.h g.m) (r : Garden.Regular g) (a : S ⊆ L.labels)
    (sub : eraser L σ S ⊆ F)
    (p : ∀ ω, v₀ ω ≠ 0 → n ≤ energy L σ s g S ω) (ω : Sample)
    (u : ∀ ξ, v₀ (replace F ω ξ) ≤ Q *
      ENNReal.ofReal (contribution L σ s g (cover L S) (replace F ω ξ))) :
    refresh s F v₀ ω ≤ Q * expFee (inputPrice s k S.card n) := by
  let X := {ξ | replace F ω ξ ∈ manyAlerts L σ s g S n}
  let Y := {ξ | discount k n ≤ ticksOn s (eraser L σ S) (replace F ω ξ)}
  let c := overhead s k * S.card - discount k n
  have t : (S.card:ℝ) - discount k n ≤ c :=
    sub_le_sub_right (le_mul_of_one_le_left (by positivity) (overhead_ge ..)) _
  have y : law s (X ∪ Y) ≤ expFee (c+1) := by
    refine (measure_union_le ..).trans <| (add_le_add ?_ ((measure_mono ?_).trans (charge_rings L σ s S n ω))).trans
      (expFee_factor c)
    · refine (measure_mono ?_).trans ((alerts_probability (σ := σ) q r a n).trans (expFee_mono t))
      rintro ξ ⟨T,u,v,l,b⟩
      refine ⟨T,u,v,l,?_⟩
      intro p j
      have k := alarm_local (σ := σ) (s := s) (g := g) (a (u j))
        (replace F ω ξ) ξ (fun _ _ h => by simp [replace,sub (patch_sub (u j) h)])
      exact Finset.mem_filter.mpr ⟨u j,Eq.mp k (Finset.mem_filter.mp (b j)).2⟩
    · intro ξ v
      exact Eq.mp (busy_local s (eraser L σ S) (discount k n)
        (replace F ω ξ) (replace (eraser L σ S) ω ξ) (fun _ _ h => by simp [replace,sub h,h])) v
  have t₁ : -discount k n ≤ c+1 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((expFee_factor (c+1)).trans
    (expFee_mono (show c+1+1 ≤ inputPrice s k S.card n by unfold inputPrice c;linarith))) bot_le)
  refine masked_cap y ?_ ?_
  · intro ξ
    exact (u _).trans (mul_le_of_le_one_right'
      ((ENNReal.ofReal_le_ofReal contrib_one).trans ENNReal.ofReal_one.le))
  intro ξ l
  by_cases i : v₀ (replace F ω ξ) = 0
  · exact i.le.trans bot_le
  have o := (discount_cases r (by have := q.base.diam;omega) a (p _ i)).resolve_right
    (fun z => l z.symm)
  refine (u _).trans ?_
  exact mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal o).trans (expFee_mono t₁)) bot_le


theorem joint_payment {Y : Set Sample} {price : ℝ}
    (q : Normal s k k g.h g.m) (r : Garden.Regular g) (a : S ⊆ L.labels)
    (sub : eraser L σ S ⊆ F) (e : MeasurableSet X) (w : MeasurableSet Y)
    (b : ∀ ω ∈ X, n ≤ energy L σ s g S ω)
    (u : ∀ ω ∈ X, remainder L σ s g S ω ≤ expFee price *
      refresh s F (restricted (selection L σ s g) Y) ω) :
    weighted s (selection L σ s g) X ≤ expFee (price + inputPrice s k S.card n) *
      weighted s (selection L σ s g) Y := by
  let v := selection L σ s g
  have m : Measurable v := priceWeight_meas ..
  have g₀ := m.indicator e
  have h₀ := m.indicator w
  rw [weighted_eq _ _ e,weighted_eq _ _ w,Billing.total,Billing.total,restricted,restricted,
    ← refresh_law g₀ s F,← refresh_law h₀ s F,← lintegral_const_mul _ (refresh_meas h₀ s F)]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [expFee_add,mul_right_comm]
  refine joint_input (v₀ := X.indicator v) q r a sub
    (fun _ m => b _ (Set.mem_of_indicator_ne_zero m)) ω ?_
  intro ξ
  by_cases z : replace F ω ξ ∈ X
  · have o := u _ z
    rw [Renewal.refresh_fixed] at o
    rw [Set.indicator_of_mem z,show v = selection L σ s g from rfl]
    rw [selection,split_weight L σ s g S]
    exact mul_le_mul_of_nonneg_right o bot_le
  rw [Set.indicator_of_notMem z]
  exact bot_le

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
