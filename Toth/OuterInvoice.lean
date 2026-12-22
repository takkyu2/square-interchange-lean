module

public import Toth.FieldPair

/-! Count the exterior switches from the output ledger. Only the marked rooms must have a bounded gate list. -/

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

def readExits (D A : Finset Site) (C : Set Site) (E : Finset Point) (d : ℕ) :=
  let F := innerExits D C (edgeKeys A E)
  if F.card ≤ d then F else ∅

theorem readExits_le (D A : Finset Site) (C : Set Site) (E : Finset Point) (d : ℕ) :
    (readExits D A C E d).card ≤ d := by
  simp only [readExits]
  split <;> simp_all

abbrev outerCode (D A : Finset Site) (C : Set Site) (E : Finset Point) (m d : ℕ) :=
  ↥(readExits D A C E d) → Option (Fin (m+1))

theorem code_size (D A : Finset Site) (C : Set Site) (E : Finset Point) (m d : ℕ) :
    Fintype.card (outerCode D A C E m d) ≤ (m+2)^d := by
  simp only [outerCode,Fintype.card_fun,Fintype.card_coe,Fintype.card_option,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) (readExits_le ..)

def Written (D A : Finset Site) (C : Set Site) (lab : Site → Site)
    (keep : Point → Bool) (a b : Point) (d m : ℕ) (R : Log) (r : Point → Point ⊕ Point) :=
  (∀ x, Target.affected A lab x → r x = mapOf D C R x) ∧
  ∃ code : outerCode D A C (keys R) m d, ∃ f, Coded (unit lab) keep (Target.affected A lab)
      (.inl a) (.inl b) (allowed lab (m+1) (keys R)) (labelOf lab (m+1) (keys R)) code f r ∧
    ∀ x, ¬ Target.affected A lab x → mapOf D C R x = f x

def inverseAt (D A : Finset Site) (C : Set Site) (lab : Site → Site)
    (keep : Point → Bool) (a b : Point) (d m : ℕ) (T : Log)
    (code : outerCode D A C (keys T) m d) (R : Log) :=
  Guided D A C lab keep a b (allowed lab (m+1) (keys T)) (labelOf lab (m+1) (keys T)) code R T

theorem Written.paid (v : Written D A C lab keep a b d m R r₁)
    (h : keys T = keys R) (e : mapOf D C T = r₁) :
    ∃ code : outerCode D A C (keys T) m d, inverseAt D A C lab keep a b d m T code R := by
  unfold Written at v
  rw [← h] at v
  obtain ⟨i,c,f,g,w⟩ := v
  exact ⟨_,h,by rw [e];exact i,_,by rw [e];exact g,w⟩

theorem charge_codes {μ ν : Log → ℝ≥0∞}
    (u : ∀ R, μ R ≠ 0 → Realized s D C lab R)
    (f : ∀ R, μ R ≠ 0 → ∃ T, ∃ code : outerCode D A C (keys T) m d,
      inverseAt D A C lab keep a b d m T code R ∧ μ R ≤ K*ν T) :
    (∑' R, μ R) ≤ ((m+2)^d:ℕ) * (K * ∑' T, ν T) := by
  have h := invoice (R := inverseAt D A C lab keep a b d m) f
    (fun _ _ _ _ v w x y => Guided.unique (u _ v) (u _ w) x y)
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  exact h.trans (tsum_le_tsum fun _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (code_size ..)) bot_le)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
