module

public import Toth.OuterInvoice

/-! Admissibility and cost of all marked exterior transpositions on a single slice of the wall observations. -/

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


variable {P₀ : ℕ} {E : Finset Edge} {ζ η : Sample}

variable {α : Type} [Fintype α] {x₀ y₀ : α → Point} {S : Finset Site} {N₀ : Nodes α U}


open Ear KeyEdit Planar

variable {P Q P' Q' : Route} {v₀ : Site → Bool} {sw : Bool}
  {l₁ l₂ l₃ l₄ l₅ l₆ : List Point} {jobs : List (Job Point)}
  {keep : Point → Bool} {O : Type} {ok : Point → Prop} {idx : Point → O}
  {V₀ : Finset (Point ⊕ Point)} {r₀ r₁ : Point → Point ⊕ Point}

variable {H₀ : Point → Prop} {r₂ : Point → Point ⊕ Point}

variable {S : Finset Site} {V₁ : Finset Site → Site → Bool} {V₂ : Finset Site → Point → Bool}
  {y₁ y₂ : Point}

def Closing (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (J : Finset Edge) (U : Finset Site) (d : ℕ) (V : Finset Site → Point → Bool)
    (a b : Point) (Y : Set Sample) (ω : Sample) :=
  let R := recordsAt L σ s C ω
  ∃ (jobs : List (Job Point)) (r₁ : Point → Point ⊕ Point), jobs.length ≤ d ∧
    (∀ x, SiteOf jobs x → x ∈ keys R ∧ enabled L σ g s (report L σ g s ω) J (keys R) x = true) ∧
    SeriesOf (unit (owner L σ)) jobs (mapOf D C R) r₁ ∧
    Written D (precinct L σ U) C (owner L σ) (V (hidden L σ g s ω)) a b d g.m R r₁ ∧
    ∀ ξ, report L σ g s ξ = report L σ g s ω → keys (recordsAt L σ s C ξ) = keys R →
      mapOf D C (recordsAt L σ s C ξ) = r₁ → ξ ∈ Y

theorem closing_meas : MeasurableSet {ω | Closing L σ g s C J U d V₂ a b Y₁ ω} := by
  apply Knowable.meas (L := L) (σ := σ) (g := g) (s := s) (C := C)
  intro ω w ξ e v
  simp only [mem_ofPred_eq,Closing] at w ⊢
  rw [v,same_hidden injective_id e,e]
  exact w

def anchorAt (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (V : Finset Site → Point → Bool) (a b : Point) (ω : Sample) :=
  unit (owner L σ) (whereAt (recordsAt L σ s C ω) D C (owner L σ) (V (hidden L σ g s ω)) a b)

theorem anchor_meas (U : Finset Site) :
    MeasurableSet {ω | anchorAt L σ g s C V₂ a b ω ∈ U} := by
  apply Knowable.meas (L := L) (σ := σ) (g := g) (s := s) (C := C)
  intro ω w ξ e v
  simpa only [mem_ofPred_eq,anchorAt,v,same_hidden injective_id e] using w

def closingFee (m k d : ℕ) : ℝ≥0∞ := ((m+2)^d:ℕ) * payment m k ^ d

theorem payment_one (u : 1 ≤ m) (k : ℕ) : 1 ≤ payment m k := by
  have t : 0 ≤ log (m:ℝ) := log_nonneg (by exact_mod_cast u)
  rw [payment_eq u,expFee,ENNReal.one_le_ofReal,Real.one_le_exp_iff,gateCharge]
  positivity

theorem closing_scan (q : Normal s k k g.h g.m) (r : Garden.Regular g)
    (c₀ : FewCuts C (Scores L σ id)) (h : MeasurableSet X₁) (y : MeasurableSet Y₁)
    (z : MeasurableSet Z₁) (w : Locked J Z₁)
    (o : ∀ ω ∈ X₁, Closing L σ g s C J U d V₂ a b Y₁ ω)
    (u : PanelRead L σ s) (keep : Point → Bool)
    (same : ∀ ω, report L σ g s ω = u → V₂ (hidden L σ g s ω) = keep) :
    portion L σ g s u (Z₁ ∩ X₁) ≤ closingFee g.m k d *
      portion L σ g s u (Z₁ ∩ (Y₁ ∩ {ω | anchorAt L σ g s C V₂ a b ω ∈ U})) := by
  let μ := portion L σ g s u
  let c := owner L σ
  let W := withLog s D C c
  have v := active_amount q c₀ u z w
  have t := has_report L σ g s u
  rw [log_sum _ s D C c _ (z.inter h),log_sum _ s D C c _ (z.inter (y.inter (anchor_meas U))),
    closingFee,mul_assoc]
  refine charge_codes (lab := c) (D := D) (C := C) (s := s) (keep := keep)
    (a := a) (b := b) (A := precinct L σ U) (fun _ e => of_pos e) ?_
  intro R e
  obtain ⟨ω,⟨⟨_,j⟩,l⟩,m⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae e (ae_restrict_of_ae t)
  change recordsAt L σ s C ω = R at l
  subst R
  let R := recordsAt L σ s C ω
  have base : μ ((Z₁ ∩ X₁) ∩ W R) ≤ μ (Z₁ ∩ W R) :=
    measure_mono (fun _ x => ⟨x.1.1,x.2⟩)
  have v₀ : μ (Z₁ ∩ W R) ≠ 0 := fun y => e (le_bot_iff.mp (base.trans y.le))
  obtain ⟨jobs,r₀,n,l,i,e₀,f⟩ := o ω j
  rw [same _ m] at e₀
  rw [m] at l
  obtain ⟨T,_,k',s',p⟩ := series_pay v v₀ l i
  obtain ⟨code,b₀⟩ := e₀.paid k' s'
  refine ⟨T,code,b₀,base.trans (p.trans (mul_le_mul' (pow_le_pow_right₀
    (payment_one (le_trans (by decide) r.level) k) n) ?_))⟩
  apply measure_mono_ae
  filter_upwards [t] with ξ e v
  have l : recordsAt L σ s C ξ = T := v.2
  refine ⟨⟨v.1,f ξ (e.trans m.symm) (by rw [l];exact k') (by rw [l];exact s'),?_⟩,v.2⟩
  simp only [mem_ofPred_eq,anchorAt,l,same _ e]
  exact affected_le (Guided.located b₀)

theorem closing_price (q : Normal s k k g.h g.m) (r : Garden.Regular g)
    (c₀ : FewCuts C (Scores L σ id)) (h : MeasurableSet X₁) (y : MeasurableSet Y₁)
    (z : MeasurableSet Z₁) (w : Locked J Z₁)
    (o : ∀ ω ∈ X₁, Closing L σ g s C J U d V₂ a b Y₁ ω) :
    weighted s (selection L σ s g) (Z₁ ∩ X₁) ≤ closingFee g.m k d *
      weighted s (selection L σ s g) (Z₁ ∩ (Y₁ ∩ {ω | anchorAt L σ g s C V₂ a b ω ∈ U})) := by
  rw [← slice_sum s (Scores L σ id) (extreme g.m),Measure.sum_apply _ (z.inter h),
    Measure.sum_apply _ (z.inter (y.inter (anchor_meas U))),← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun u => ?_
  by_cases i : ∃ ω, report L σ g s ω = u
  · obtain ⟨ω,t⟩ := i
    exact closing_scan q r c₀ h y z w o u (V₂ (hidden L σ g s ω))
      (fun ξ l => congrArg V₂ (same_hidden injective_id (l.trans t.symm)))
  exact closing_scan q r c₀ h y z w o u (fun _ => false) (fun ξ l => (i ⟨ξ,l⟩).elim)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
