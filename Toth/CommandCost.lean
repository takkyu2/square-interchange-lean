module

public import Toth.RoomTariff

/-! Weighted cost of any set of simultaneous commands whose sequence of room labels is fixed. -/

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


theorem finite_invoice {A B : Type} {f : A → ℝ≥0∞} {u : B → ℝ≥0∞} (v : B → Finset A)
    (z : ∀ y, (v y).card ≤ n)
    (t : ∀ a, f a ≠ 0 → ∃ b, a ∈ v b ∧ f a ≤ K*u b) :
    (∑' a, f a) ≤ n * (K * ∑' b, u b) := by
  have e := invoice (F := fun b => ↥(v b)) (R := fun _ k a => k.val = a)
    (m := f) (p := u) (k := K)
    (fun a h => by obtain ⟨b,x,y⟩ := t a h; exact ⟨b,⟨_,x⟩,rfl,y⟩)
    (fun _ _ _ _ _ _ a b => a.symm.trans b)
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  exact e.trans (tsum_le_tsum fun b => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by rw [Fintype.card_coe];exact z b)) bot_le)

def OrderReady (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge)
    (s : ℝ) (C : Set Site) (N : ℕ) (J : Finset Edge) (U : Finset Site)
    (t : List Site) (Y : Set Sample) (ω : Sample) :=
  Operational L σ g s N J U ω ∧
  ∃ l : List (Point × Point), l.map (fun z => unit (owner L σ) z.1) = t ∧
    (∃ n, Program L σ U s ω C l.toFinset n) ∧
    ∀ ξ, report L σ g s ξ = report L σ g s ω →
      keys (recordsAt L σ s C ξ) = keys (recordsAt L σ s C ω) →
      Untouched (owner L σ) U (recordsAt L σ s C ω) (recordsAt L σ s C ξ) →
      ExecutesAll l.toFinset (recordsAt L σ s C ξ) → ξ ∈ Y

def commandFee (m k n : ℕ) : ℝ≥0∞ := ((m^2:ℕ) : ℝ≥0∞) ^ n * payment m k ^ n

theorem cost_on_scan (q : Normal s k k g.h g.m) (r : FitsGauge g s k N)
    (c₀ : FewCuts C (Scores L σ id)) (a : MeasurableSet X₁) (y : MeasurableSet Y₁)
    (z : MeasurableSet Z₁) (b : Locked J Z₁)
    (h : ∀ ω ∈ X₁, OrderReady L σ g s C N J U t₀ Y₁ ω) (u : PanelRead L σ s) :
    portion L σ g s u (Z₁ ∩ X₁) ≤ commandFee g.m k t₀.length *
      portion L σ g s u (Z₁ ∩ Y₁) := by
  let μ := portion L σ g s u
  let c := owner L σ
  let W := withLog s D C c
  let v := active_amount q c₀ u z b
  have d := has_report L σ g s u
  rw [log_sum _ s D C c _ (z.inter a),log_sum _ s D C c _ (z.inter y),
    commandFee,← Nat.cast_pow,mul_assoc]
  refine finite_invoice (ancestors c g.m t₀) (ancestor_size c g.m t₀) ?_
  intro R e
  obtain ⟨ω,⟨⟨_,j⟩,l⟩,m⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae e (ae_restrict_of_ae d)
  change recordsAt L σ s C ω = R at l
  subst R
  let R := recordsAt L σ s C ω
  obtain ⟨w,t,p,⟨n,i⟩,f⟩ := h ω j
  have v₀ : μ (Z₁ ∩ W R) ≠ 0 := fun y => e (le_bot_iff.mp
    ((measure_mono (show (Z₁ ∩ X₁) ∩ W R ⊆ Z₁ ∩ W R from fun _ a =>
      ⟨a.1.1,a.2⟩)).trans y.le))
  obtain ⟨T,_,k',s'⟩ := i.run v v₀ (w.access q r c₀ m) rfl
    (fun _ l => List.mem_toFinset.mpr l)
  have len : t₀.length = t.length := by rw [← p,List.length_map]
  refine ⟨T,by rw [← p];exact s'.back,?_⟩
  rw [len]
  refine (measure_mono (show (Z₁ ∩ X₁) ∩ W R ⊆ Z₁ ∩ W R from fun _ x =>
    ⟨x.1.1,x.2⟩)).trans (k'.trans (mul_le_mul_of_nonneg_left (measure_mono_ae ?_) bot_le))
  filter_upwards [d] with ξ e v
  have l : recordsAt L σ s C ξ = T := v.2
  refine ⟨⟨v.1,f ξ (e.trans m.symm) ?_ ?_ ?_⟩,v.2⟩ <;> rw [l]
  · exact s'.domains
  · exact s'.stable
  exact fun _ _ y => s'.done _ _ (List.mem_toFinset.mp y)

theorem command_cost (q : Normal s k k g.h g.m) (r : FitsGauge g s k N)
    (c₀ : FewCuts C (Scores L σ id)) (a : MeasurableSet X₁) (y : MeasurableSet Y₁)
    (z : MeasurableSet Z₁) (b : Locked J Z₁)
    (h : ∀ ω ∈ X₁, OrderReady L σ g s C N J U t₀ Y₁ ω) :
    weighted s (selection L σ s g) (Z₁ ∩ X₁) ≤ commandFee g.m k t₀.length *
      weighted s (selection L σ s g) (Z₁ ∩ Y₁) := by
  rw [← slice_sum s (Scores L σ id) (extreme g.m),Measure.sum_apply _ (z.inter a),
    Measure.sum_apply _ (z.inter y),← ENNReal.tsum_mul_left]
  exact tsum_le_tsum (cost_on_scan q r c₀ a y z b h)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
