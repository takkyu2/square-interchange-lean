module

public import Toth.ParentTrim

/-! A single repair, including all choices of ordinary switches, charged to outputs located inside its region. -/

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

variable {V₃ : Finset Site → Site → Bool} {n₀ : ℕ}

variable {σ₁ σ₂ : Signal} {u₀ : Key} {κ : Rename} {W₀ : Finset Key}
  {R₀ R₁ : Event} {T₀ : PairTest} {z₀ : Point × Point} {μ : Measure Sample}

variable {M : ℕ}

structure ReadyRates (s : ℝ) (g : Gauge) (k N M : ℕ) : Prop where
  time : 0 < s
  base : Normal s k k g.h g.m
  tuning : FitsGauge g s k N
  lower : 6 < N
  upper : N ≤ g.m
  routes : M ≤ N
  low : 4*(28*k+1)*M ≤ g.b

def Offers (α : Type) [Fintype α] (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge)
    (s : ℝ) (C : Set Site) (J : Finset Edge) (S B : Finset Site) (n : ℕ)
    (v : Finset Site → Site → Bool) (T : PairTest) (Y : Event) :=
  let U := repairBody L g S B
  ∀ (z : Point × Point) (ω : Sample) (P Q : Route) (V : Finset Site), Starts s ω D C (owner L σ) z.1 P → Starts s ω D C (owner L σ) z.2 Q →
    FixedPlan L σ g s S B n ω → InReach L σ g s (U ∪ V) J →
    T (hidden L σ g s ω) z P Q →
    Marked (owner L σ) (precinct L σ U) v (hidden L σ g s ω) P Q V →
    z.1 ≠ z.2 ∧ Lights v (hidden L σ g s ω) U ∧ ∃ sw, Supplies α L σ g s C U P Q sw (Y z) ω

def Admits (v : Finset Site → Site → Bool) := ∀ H x, v H x = true → x ∉ H

def installed (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge)
    (s : ℝ) (C : Set Site) (J : Finset Edge) (U : Finset Site) (n : ℕ)
    (v : Finset Site → Site → Bool) (Y : Event) : Event :=
  fun z => {ω | Closing L σ g s C J U (exitLimit g n) (visible (owner L σ) v) z.1 z.2 (Y z) ω}

def anchored (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (U : Finset Site) (v : Finset Site → Site → Bool) (Y : Event) : Event :=
  fun z => Y z ∩ {ω | anchorAt L σ g s C (visible (owner L σ) v) z.1 z.2 ω ∈ U}

theorem Offers.order (p : Offers α L σ g s C J S B n V₃ T₀ R₁)
    (q : Normal s k k g.h g.m) (r : FitsGauge g s k N) (c₀ : FewCuts C (Scores L σ id))
    (v : Admits V₃) (z : Point × Point)
    (a : ω ∈ gather (clippedFile L σ g s C J S B n N V₃ T₀) z) :
    let U := repairBody L g S B
    RepairAt L σ g s S B n N ω ∧ SafeArea L σ g s N J U ω ∧
      Wants α L σ g s C U (installed L σ g s C J U n V₃ R₁ z) ω := by
  obtain ⟨V,h,x,f,P,Q,i,j,t,u⟩ := Set.mem_iUnion.mp a
  obtain ⟨ne,light,sw,sup⟩ := p z ω P Q V i j f x t u
  have y := InReach.safe x Finset.subset_union_left h
  obtain ⟨_,d⟩ := f.1
  exact ⟨⟨f.1,f.2,y.cap region_le⟩,y,
    u.1.request q r c₀ i j ne region_le (v _) light u.2.2
      (InReach.safe x Finset.subset_union_right h) (exits_le r.toRegular d f.2.le C) sup⟩

def fileFee (s : ℝ) (g : Gauge) (k N M n : ℕ) :=
  trimFee s g k N n * (expFee (workCost s g k N M n) * closingFee g.m k (exitLimit g n))

theorem file_price (p : Offers α L σ g s C J S B n V₃ T₀ R₁)
    (q : ReadyRates s g k N M) (c₀ : FewCuts C (Scores L σ id)) (l : Fintype.card α*2 ≤ M)
    (v : Admits V₃) (a : Invariant T₀) (y : Known R₁) (e : MeasurableSet Z₁) (z : Locked J Z₁) :
    weight (weighted s (selection L σ s g))
      (restrictTo Z₁ (gather (filed L σ g s C J S B n V₃ T₀))) ≤
    fileFee s g k N M n * weight (weighted s (selection L σ s g))
      (restrictTo Z₁ (anchored L σ g s C (repairBody L g S B) V₃ R₁)) := by
  have r := q.tuning
  have reg := r.toRegular
  rw [fileFee,mul_assoc]
  refine (trim_all q.time reg q.lower a e z).trans (mul_le_mul_of_nonneg_left ?_ bot_le)
  unfold KeyEdit.weight
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  rw [mul_assoc]
  refine (flexible_channels α q.base r c₀ (gathered_known w) closing_meas e z q.upper
    q.routes q.low l (fun _ => p.order q.base r c₀ v w)).trans (mul_le_mul_of_nonneg_left ?_ bot_le)
  exact closing_price q.base reg c₀ closing_meas (y w) e z (fun _ h => h)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
