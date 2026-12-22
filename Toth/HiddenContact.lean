module

public import Toth.ShapeInvoices
public import Toth.Transverse

/-! A contact surviving the deletion of ordinary loops supplies a repair certificate rooted in a hidden room. -/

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

variable {tests : Tests} {c₁ : Shape}

def reveal (H : Finset Site) (p : Site) := decide (p ∉ H)

theorem admit_reveal : Admits reveal := fun _ _ => of_decide_eq_true

theorem light_reveal (H U : Finset Site) : Lights reveal H U :=
  ⟨fun _ h => by simp [reveal,h],fun _ h => by simp [reveal,h]⟩

def HiddenContact (lab : Site → Site) (v : Finset Site → Site → Bool)
    (H : Finset Site) (P Q : Route) (x : Site) :=
  x ∈ H ∧ ∃ l, Thin (unit lab) (v H) P.letters l ∧
    x ∈ l.map (unit lab) ∧ x ∈ Q.letters.map (unit lab)

def blocked (lab : Site → Site) (v : Finset Site → Site → Bool)
    (H : Finset Site) (P Q : Route) :=
  ¬ Contact (unit lab) (P.letters.filter (visible lab v H)) (Q.letters.filter (visible lab v H))

theorem HiddenContact.marked (d : HiddenContact (owner L σ) V₃ S P Q x)
    (h : blocked (owner L σ) V₃ S P Q) (l : U ⊆ L.labels) (w : x ∈ U) :
    ∃ V, Marked (owner L σ) (precinct L σ U) V₃ S P Q V := by
  obtain ⟨_,_,a,t,e⟩ := d
  obtain ⟨j,g⟩ := share_target (H := Target.affected (precinct L σ U) (owner L σ))
    t e (fun _ k => (affected_iff l).mpr (k.symm ▸ w))
  have z := Target.hidden (precinct L σ U) (owner L σ) (V₃ S)
  have p := a.select z (fun _ b => ite_eq_right b) j (mt a.compare.mpr h)
  exact ⟨_,pickedRooms_valid p,rfl,g⟩

theorem HiddenContact.repair (d : HiddenContact (owner L σ) V₃ (hidden L σ g s ω) P Q x)
    (r : Garden.Regular g) :
    ∃ S B, Garden.repair g L.labels (information L σ g s ω) x S B ∧
      g.b ≤ energy L σ s g S ω ∧ x ∈ repairBody L g S B := by
  obtain ⟨S,B,h⟩ := repair_at r (show Garden.Field L.labels from ⟨_,_,rfl⟩) d.1
  exact ⟨_,_,h,h.enough r d.1,(Complete.toCandidate h).connected.here⟩

theorem HiddenContact.submit (r : Garden.Regular g)
    (i : Starts s ω D C (owner L σ) z₀.1 P) (j : Starts s ω D C (owner L σ) z₀.2 Q)
    (d : HiddenContact (owner L σ) V₃ (hidden L σ g s ω) P Q x)
    (h : blocked (owner L σ) V₃ (hidden L σ g s ω) P Q)
    (u : ∀ S B, Garden.repair g L.labels (information L σ g s ω) x S B →
      tests (energy L σ s g S ω) S B (hidden L σ g s ω) z₀ P Q ∧
      ∀ V, Marked (owner L σ) (precinct L σ (repairBody L g S B)) V₃
        (hidden L σ g s ω) P Q V → InReach L σ g s (repairBody L g S B ∪ V) J) :
    ω ∈ ⋃ m : ℕ, atLevel L σ g s C J V₃ tests (g.b+m) z₀ := by
  obtain ⟨S,B,p,v,w⟩ := d.repair r
  obtain ⟨V,a⟩ := d.marked h region_le w
  obtain ⟨e,f⟩ := u S B p
  refine mem_iUnion.mpr ⟨energy L σ s g S ω - g.b,?_⟩
  rw [Nat.add_sub_of_le v]
  exact mem_iUnion.mpr ⟨(S,B),mem_iUnion.mpr ⟨V,f V a,⟨⟨_,p⟩,rfl⟩,P,Q,i,j,e,a⟩⟩

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
