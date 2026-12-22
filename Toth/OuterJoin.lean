module

public import Toth.OuterSteps

/-! After the interior repair, exterior switches change only entries on the first input route. The target can also test extra passages. -/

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

def visible (lab : Site → Site) (v : Finset Site → Site → Bool) :=
  fun H => lit (unit lab) (v H)

def Lights (v : Finset Site → Site → Bool) (H U : Finset Site) :=
  (∀ p ∈ U, v (H \ U) p = true) ∧ ∀ p ∉ U, v (H \ U) p = v H p

def Acts (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (P Q : Route) (sw : Bool) (η ξ : Sample) :=
  report L σ g s ξ = report L σ g s η ∧
  keys (recordsAt L σ s C ξ) = keys (recordsAt L σ s C η) ∧
  Ends (mapOf D C (recordsAt L σ s C ξ)) P Q sw ∧
  ∀ z ∉ P.letters, mapOf D C (recordsAt L σ s C ξ) z = mapOf D C (recordsAt L σ s C η) z

theorem ready_parents (v : ∀ p, v₀ p = true → p ∉ hidden L σ g s ω)
    (h : SafeArea L σ g s N J V ω) (i : Starts s ω D C (owner L σ) a P)
    (e : hidden L σ g s η = hidden L σ g s ω \ U) (o : OuterEq D s ω η)
    (w : Spine (unit (owner L σ)) (Target.mask (precinct L σ U) (owner L σ) v₀)
      (Target.affected (precinct L σ U) (owner L σ)) l₁ l₂ l₃ jobs)
    (t : l₁.Sublist P.letters) (p : parents (owner L σ) jobs = V) :
    Operational L σ g s N J V η := by
  intro z j
  have g₀ := h z j
  rw [← p,parents,List.mem_toFinset] at j
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp j
  have s₁ := (w.jobs m).1.1
  have u : v₀ (unit (owner L σ) y.start) = true := by
    unfold Target.mask at s₁
    split at s₁
    · contradiction
    exact s₁
  have l := i.read y.start (t.subset (w.loc ⟨_,m,.inl rfl⟩))
  exact ⟨(wins L σ l.mem).label,by rw [e];exact fun j => v _ u (Finset.mem_sdiff.mp j).1,
    o.local g₀.1,g₀.2⟩

omit [Fintype α] in
theorem open_entry {via : α → Site} (a : Rejoined L σ g s C U x₀ y₀ via ω η)
    (l : (innerExits D C (gates s ω (precinct L σ U) C)).card ≤ d) :
    readExits D (precinct L σ U) C (keys (recordsAt L σ s C η)) d =
      innerExits D C (gates s ω (precinct L σ U) C) := by
  simp only [readExits,recordsAt,whole_keys whole_precinct,a.border,ite_eq_left l]

def Supplies (α : Type) [Fintype α] (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (U : Finset Site) (P Q : Route) (sw : Bool) (F : Set Sample) (ω : Sample) :=
  let H := Target.affected (precinct L σ U) (owner L σ)
  ∀ l r x m t y, Trim H P l x r → Trim H Q m y t →
    Wants α L σ g s C U {η | Rejoined L σ g s C U (Target.two x y)
      (Target.reverseAt sw (Ear.tip P r) (Ear.tip Q t)) (fun _ => unit (owner L σ) x) ω η ∧
      ∀ ξ, Acts L σ g s C P Q sw η ξ →
        (∀ z, H z → mapOf D C (recordsAt L σ s C ξ) z = mapOf D C (recordsAt L σ s C η) z) →
        Pieces (owner L σ) H (mapOf D C (recordsAt L σ s C ξ)) P Q sw → ξ ∈ F} ω

theorem Supplies.two (i : Starts s ω D C (owner L σ) a P)
    (j : Starts s ω D C (owner L σ) b Q) (ne : a ≠ b)
    (o : ∀ η, hidden L σ g s η = hidden L σ g s ω \ U → OuterEq D s ω η →
      ∀ ξ, Acts L σ g s C P Q sw η ξ → ξ ∈ Y₁) :
    Supplies Bool L σ g s C U P Q sw Y₁ ω := by
  intro l r x m t y p q
  exact ⟨_,_,fun _ => unit (owner L σ) x,Target.requested whole_precinct i j ne p q sw,
    fun _ => affected_le p.atHead,fun η f => ⟨f,fun ξ h _ _ => o η f.visible f.outer ξ h⟩⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
