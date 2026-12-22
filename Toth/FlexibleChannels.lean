module

public import Toth.VariablePaths
public import Toth.RoutingRate

/-! Price all choices of the two endpoints and the waypoint of each path. -/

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


variable {R T R' T' F₀ : Log} {a b c a₃ b₃ : Point}
  {n : ℕ} {t₀ : List Site} {l₀ : List (Point × Point)}
  {K : ℝ≥0∞} {ρ : Log → ℝ≥0∞} {mask : Finset Point → Point → Bool}
  {lab : Site → Site}

variable {u₁ : PanelRead L σ s} {X₁ Y₁ Z₁ : Set Sample}


variable {P : ℕ} {E : Finset Edge} {ζ η : Sample}

variable {α : Type} [Fintype α] {x₀ y₀ : α → Point} {S : Finset Site} {N₀ : Nodes α U}


variable {M₀ : Nodes α (Garden.region g L.labels S B)} {via : α → Site}

theorem flexible_channels (α : Type) [Fintype α]
    (q : Normal s k k g.h g.m) (r : FitsGauge g s k N)
    (c₀ : FewCuts C (Scores L σ id)) (a : MeasurableSet X₁) (y : MeasurableSet Y₁)
    (z : MeasurableSet Z₁) (b : Locked J Z₁)
    (u : N ≤ g.m) (l : P ≤ N) (h : 4*(28*k+1)*P ≤ g.b) (p : Fintype.card α*2 ≤ P)
    (w : ∀ ω ∈ X₁, RepairAt L σ g s S B n N ω ∧
      SafeArea L σ g s N J (Garden.region g L.labels S B) ω ∧
      Wants α L σ g s C (Garden.region g L.labels S B) Y₁ ω) :
    weighted s (selection L σ s g) (Z₁ ∩ X₁) ≤ expFee (workCost s g k N P n) *
      weighted s (selection L σ s g) (Z₁ ∩ Y₁) := by
  by_cases t : X₁.Nonempty
  · obtain ⟨ω,e⟩ := t
    have d := (w _ e).1
    obtain ⟨_,f⟩ := d.plan
    have i := f.extent_le r.toRegular d.amount.le
    let A := Nodes α (Garden.region g L.labels S B)
    let μ := weighted s (selection L σ s g)
    let V : A → Set Sample := fun a => X₁ ∩ {ξ | Demand L σ g s C Y₁ a ξ}
    have x : Z₁ ∩ X₁ ⊆ ⋃ j, Z₁ ∩ V j := by
      rintro ξ ⟨z₀,x₀⟩
      obtain ⟨j,q⟩ := (w _ x₀).2.2.demand
      exact mem_iUnion.mpr ⟨j,z₀,x₀,q⟩
    have o (j : A) : μ (Z₁ ∩ V j) ≤ expFee (lineFee s g k N P n) * μ (Z₁ ∩ Y₁) := by
      refine (join_channels (M₀ := j) q r c₀ (a.inter demand_meas) y z b u l h p
        (fun _ v => ⟨(w _ v.1).1,(w _ v.1).2.1,v.2⟩)).trans ?_
      exact mul_le_mul_of_nonneg_right (line_bound r.toRegular d p j) bot_le
    refine (measure_mono x).trans ((measure_iUnion_le _).trans ((tsum_le_tsum o).trans ?_))
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,workCost,expFee_add,mul_assoc]
    exact mul_le_mul_of_nonneg_right (node_total r.toRegular i
      ((f.positive r.toRegular).trans_le ((Nat.le_add_right S.card _).trans i)) L.labels p) bot_le
  rw [Set.not_nonempty_iff_eq_empty.mp t,inter_empty,measure_empty]
  exact bot_le

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
