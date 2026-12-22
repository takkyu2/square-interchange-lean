module

public import Toth.RepairMarks

/-! Sum the truncation inequalities over the chosen parent sets without a cardinality loss. -/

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

variable {R₂ : Finset Site → Event}

abbrev repairBody (L : Lattice k D) (g : Gauge) (S B : Finset Site) :=
  Garden.region g L.labels S B

def filed (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (J : Finset Edge) (S B : Finset Site) (n : ℕ)
    (v : Finset Site → Site → Bool) (T : PairTest) (V : Finset Site) : Event :=
  let U := repairBody L g S B
  fun z => {_ω | InReach L σ g s (U ∪ V) J} ∩
    place L σ g s C S B n (markedTest (owner L σ) (precinct L σ U) v T V) z

def clippedFile (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (J : Finset Edge) (S B : Finset Site) (n N : ℕ)
    (v : Finset Site → Site → Bool) (T : PairTest) (V : Finset Site) :=
  KeyEdit.trim (allNearby L σ g s (repairBody L g S B ∪ V)) N (filed L σ g s C J S B n v T V)

def gather (R : Finset Site → Event) : Event := fun z => ⋃ V, R V z

def restrictTo (Z : Set Sample) (R : Event) : Event := fun z => Z ∩ R z

theorem filed_known : Known (filed L σ g s C J S B n V₃ T₀ V) :=
  fun _ => (MeasurableSet.const _).inter (place_meas _)

theorem clipped_known : Known (clippedFile L σ g s C J S B n N V₃ T₀ V) :=
  filed_known.trimmed _ _

theorem gathered_known : Known (gather (clippedFile L σ g s C J S B n N V₃ T₀)) :=
  fun _ => MeasurableSet.iUnion (fun _ => clipped_known _)

theorem sum_restricted (μ : Measure Sample) (e : MeasurableSet Z₁) (a : ∀ V, Known (R₂ V))
    (b : ∀ z ω U V, ω ∈ R₂ U z → ω ∈ R₂ V z → U = V) :
    (∑' V, weight μ (restrictTo Z₁ (R₂ V))) = weight μ (restrictTo Z₁ (gather R₂)) := by
  unfold KeyEdit.weight restrictTo gather
  rw [tsum_comm]
  refine tsum_congr fun z => ?_
  rw [inter_iUnion]
  exact (measure_iUnion (f := fun i => Z₁ ∩ R₂ i z) (fun i j n => Set.disjoint_left.mpr fun ω v u =>
    n (b _ ω _ _ v.2 u.2)) (fun i => e.inter (a i z))).symm

def trimFee (s : ℝ) (g : Gauge) (k N n : ℕ) :=
  exteriorFactor s g k N ^ spaceCost g n

theorem trim_file (hs : 0 < s) (r : Garden.Regular g) (b : 6 < N)
    (a : Invariant T₀) (e : MeasurableSet Z₁) (z : Locked J Z₁) (V : Finset Site) :
    weight (weighted s (selection L σ s g)) (restrictTo Z₁ (filed L σ g s C J S B n V₃ T₀ V)) ≤
      trimFee s g k N n * weight (weighted s (selection L σ s g))
        (restrictTo Z₁ (clippedFile L σ g s C J S B n N V₃ T₀ V)) := by
  let U := repairBody L g S B ∪ V
  let W := allNearby L σ g s U
  let R := restrictTo Z₁ (filed L σ g s C J S B n V₃ T₀ V)
  by_cases m : ∃ z ω, ω ∈ R z
  · obtain ⟨_,_,_,h,j⟩ := m
    have d := marked_size r j
    have c : Known R := fun _ => e.inter (filed_known _)
    have t : Retained W (selection L σ s g) R := by
      rintro u l ω g₀ b₀ z₀ ⟨w,_,i⟩
      obtain ⟨κ,p,f,z',i'⟩ := locked_place (marked_invariant a _ _ _ _) z h
        u l ω g₀ b₀ z₀ ⟨w,i⟩
      exact ⟨_,p,f,z',h,i'⟩
    have w : W.card ≤ totalKeys g s k * spaceCost g n :=
      (nearby_size ..).trans (Nat.mul_le_mul_left _ d)
    refine (Retained.bound hs (priceWeight_meas ..) c t b).trans (mul_le_mul' ?_ ?_)
    · rw [trimFee,exteriorFactor,← pow_mul]
      exact pow_le_pow_right₀ (le_add_of_nonneg_right bot_le) w
    exact weight_le _ fun _ _ v => ⟨v.2.1,v.1,v.2.2⟩
  have x (z) : R z = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω j => m ⟨z,ω,j⟩
  refine le_trans (b := weight (weighted s (selection L σ s g)) R) le_rfl ?_
  simp [KeyEdit.weight,x]

theorem trim_all (hs : 0 < s) (r : Garden.Regular g) (b : 6 < N)
    (a : Invariant T₀) (e : MeasurableSet Z₁) (z : Locked J Z₁) :
    weight (weighted s (selection L σ s g))
      (restrictTo Z₁ (gather (filed L σ g s C J S B n V₃ T₀))) ≤
      trimFee s g k N n * weight (weighted s (selection L σ s g))
        (restrictTo Z₁ (gather (clippedFile L σ g s C J S B n N V₃ T₀))) := by
  rw [← sum_restricted _ e (fun _ => filed_known) (fun _ _ _ _ v u => marked_one v.2 u.2),
    ← sum_restricted _ e (fun _ => clipped_known) (fun _ _ _ _ v u => marked_one v.2.2 u.2.2),
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum (trim_file hs r b a e z)

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
