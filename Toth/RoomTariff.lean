module

public import Toth.RunProgram

/-! A common price for all local moves licensed by one frozen scan. Exterior conditions can be retained on a specified complement. -/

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

abbrev PanelRead (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) :=
  Reading s (Scores L σ id)

abbrev report (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ) :=
  scan s (Scores L σ id) (extreme g.m)

abbrev recordsAt (L : Lattice k D) (σ : Site → Fin (k+1)) (s : ℝ) (C : Set Site) :=
  data s D C (owner L σ)

abbrev portion (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (u : PanelRead L σ s) := weighted s (part L σ id s k g.h g.m u)

variable {u₁ : PanelRead L σ s} {X₁ Y₁ Z₁ : Set Sample}


def enabled (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (u : PanelRead L σ s) (J : Finset Edge) (_ : Finset Point) (a : Point) : Bool :=
  decide (Licensed s (Scores L σ id) u (name L σ) J k g.m (zone D (owner L σ) a))

theorem active (r : FitsGauge g s k N) (a : p ∈ L.labels)
    (y : p ∉ hidden L σ g s ω) (b : LocalCap L σ g s N ω p)
    (w : footprint (vicinityOf L σ id g p) ⊆ J) (l : unit (owner L σ) c = p)
    (t : report L σ g s ω = u₁) (E : Finset Point) :
    enabled L σ g s u₁ J E c = true := by
  subst u₁
  unfold enabled
  apply decide_eq_true
  rw [zone,l]
  exact qualifies injective_id a y b r w

theorem active_amount (q : Normal s k k g.h g.m) (a : FewCuts C (Scores L σ id))
    (u : PanelRead L σ s) (g₁ : MeasurableSet X₁) (b : Locked J X₁) :
    Prices s D C (owner L σ) (enabled L σ g s u J)
      (fun R => portion L σ g s u (X₁ ∩ withLog s D C (owner L σ) R))
      (payment g.m k) := by
  have h := rate_of_licensed injective_id q a u (J := J) (V := enabled L σ g s u J)
    (fun _ _ _ y => of_decide_eq_true y)
  refine ⟨fun _ v => of_pos v,?_⟩
  intro R x y t w z v
  rw [portion,weighted_eq _ _ (g₁.inter (log_meas ..)),weighted_eq _ _ (g₁.inter (log_meas ..))]
  exact h.cost R x y t w z v X₁ g₁ b

theorem gate_class (_a : p ∈ L.labels) (σ : Site → Fin (k+1)) (ω : Sample)
    (s : ℝ) (C : Set Site) :
    Account.classOf (owner L σ) (keys (recordsAt L σ s C ω)) p =
      gates s ω (room L σ p) C := by
  ext x
  rw [class_mem,source_mem,mem_gates]
  constructor
  · rintro ⟨f,k⟩
    unfold feed zone at f
    rw [k] at f
    exact f
  intro g
  have j : unit (owner L σ) x = p := (area_mem.mp g.inside).2
  exact ⟨by unfold feed zone;rw [j];exact g,j⟩

theorem few_names (q : Normal s k k g.h g.m) (r : FitsGauge g s k N)
    (c₀ : FewCuts C (Scores L σ id)) (a : p ∈ L.labels)
    (y : p ∉ hidden L σ g s ω) (b : LocalCap L σ g s N ω p) :
    (Account.classOf (owner L σ) (keys (recordsAt L σ s C ω)) p).card ≤ g.m := by
  rw [gate_class a]
  have j := c₀ _ ((label_used injective_id).mpr ⟨_,a,rfl⟩)
  have t := basic a y (local_quiet b a (by simp [rad])) r
  refine (Shell.ports_le ..).trans ((Nat.add_le_add j t).trans ?_)
  exact (show 2+k^2 ≤ 4*(28*k+1)^2+1 by nlinarith [Nat.zero_le (k^2),Nat.zero_le k]).trans q.size

def Operational (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (N : ℕ) (J : Finset Edge) (U : Finset Site) (ω : Sample) :=
  ∀ p ∈ U, p ∈ L.labels ∧ p ∉ hidden L σ g s ω ∧ LocalCap L σ g s N ω p ∧
    footprint (vicinityOf L σ id g p) ⊆ J

theorem Operational.access (o : Operational L σ g s N J U ω)
    (q : Normal s k k g.h g.m) (r : FitsGauge g s k N)
    (c₀ : FewCuts C (Scores L σ id)) (t : report L σ g s ω = u₁) :
    CanUse (owner L σ) U g.m (enabled L σ g s u₁ J) (keys (recordsAt L σ s C ω)) := by
  intro a _ v
  obtain ⟨p,y,b,w⟩ := o _ v
  exact ⟨active r p y b w rfl t _,few_names q r c₀ p y b⟩

theorem has_report (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (u : PanelRead L σ s) :
    ∀ᵐ ω ∂portion L σ g s u, report L σ g s ω = u := slice_supported ..

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
