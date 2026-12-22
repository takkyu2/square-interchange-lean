module

public import Toth.OfferCost
public import Toth.WitnessMass

/-! Bound the number of possible repair shapes separately at each output, using the first visible contact. -/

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

abbrev Shape := Finset Site × Finset Site
abbrev Tests := ℕ → Finset Site → Finset Site → PairTest

variable {tests : Tests} {c₁ : Shape}

theorem FixedPlan.located (h : FixedPlan L σ g s S B n ω) (r : Garden.Regular g)
    (p : x ∈ repairBody L g S B) : (S,B) ∈ candidates L.labels g x n := by
  obtain ⟨⟨_,j⟩,a⟩ := h
  have v := j.extent_le r a.le
  exact Finset.mem_filter.mpr ⟨j.rooted r a.le p,(Complete.toCandidate j).sub,
    j.positive r,(Nat.le_add_right _ _).trans v⟩

def receiving (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (v : Finset Site → Site → Bool) (Y : Event) (n : ℕ) (c : Shape) : Event :=
  fun z => Y z ∩ {ω | c ∈ candidates L.labels g (anchorAt L σ g s C
    (visible (owner L σ) v) z.1 z.2 ω) n}

theorem receiving_meas (y : Known R₁) :
    Known (receiving L σ g s C V₃ R₁ n c₁) := by
  intro z
  refine (y z).inter ?_
  apply Knowable.meas (L := L) (σ := σ) (g := g) (s := s) (C := C)
  intro ω w ξ e v
  simpa only [mem_ofPred_eq,anchorAt,v,same_hidden injective_id e] using w

theorem receiving_sum (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (v : Finset Site → Site → Bool) (n : ℕ)
    (y : Known R₁) (e : MeasurableSet Z₁) (μ : Measure Sample) :
    (∑' c, weight μ (restrictTo Z₁ (receiving L σ g s C v R₁ n c))) ≤
      expFee (shapeCost g n) * weight μ (restrictTo Z₁ R₁) := by
  unfold KeyEdit.weight
  rw [tsum_comm,← shape_power,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => Many.cap μ (fun _ => e.inter (receiving_meas y z))
    (fun _ _ a => ⟨a.1,a.2.1⟩) ?_
  exact fun _ => ⟨_,candidates_size _ _ _ _,fun _ a => a.2.2⟩

def sending (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (J : Finset Edge) (v : Finset Site → Site → Bool) (t : Tests)
    (n : ℕ) (c : Shape) :=
  gather (filed L σ g s C J c.1 c.2 n v (t n c.1 c.2))

def atLevel (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Gauge) (s : ℝ)
    (C : Set Site) (J : Finset Edge) (v : Finset Site → Site → Bool) (t : Tests)
    (n : ℕ) : Event := fun z => ⋃ c, sending L σ g s C J v t n c z

theorem send_price (p : Offers α L σ g s C J c₁.1 c₁.2 n V₃ (tests n c₁.1 c₁.2) R₁)
    (q : ReadyRates s g k N M) (c₀ : FewCuts C (Scores L σ id)) (l : Fintype.card α*2 ≤ M)
    (v : Admits V₃) (a : Invariant (tests n c₁.1 c₁.2)) (y : Known R₁)
    (e : MeasurableSet Z₁) (z : Locked J Z₁) :
    weight (weighted s (selection L σ s g)) (restrictTo Z₁ (sending L σ g s C J V₃ tests n c₁)) ≤
    fileFee s g k N M n * weight (weighted s (selection L σ s g))
      (restrictTo Z₁ (receiving L σ g s C V₃ R₁ n c₁)) := by
  by_cases h : ∃ ω, FixedPlan L σ g s c₁.1 c₁.2 n ω
  · obtain ⟨_,h⟩ := h
    refine (file_price p q c₀ l v a y e z).trans (mul_le_mul_of_nonneg_left (weight_le _ ?_) bot_le)
    exact fun _ _ b => ⟨b.1,b.2.1,h.located q.tuning.toRegular b.2.2⟩
  refine le_trans (weight_le _ (S := fun _ => ∅) ?_) (by simp [KeyEdit.weight])
  rintro _ ω ⟨_,k⟩
  obtain ⟨_,_,b,_⟩ := Set.mem_iUnion.mp k
  exact (h ⟨_,b⟩).elim

def Drops (s : ℝ) (g : Gauge) (k N M : ℕ) :=
  ∀ n : ℕ, g.b ≤ n → fileFee s g k N M n * expFee (shapeCost g n) ≤ expFee (-2*(n:ℝ))

theorem price_level (p : ∀ S B, Offers α L σ g s C J S B n V₃ (tests n S B) R₁)
    (q : ReadyRates s g k N M) (c₀ : FewCuts C (Scores L σ id)) (l : Fintype.card α*2 ≤ M)
    (v : Admits V₃) (a : ∀ S B, Invariant (tests n S B)) (y : Known R₁)
    (e : MeasurableSet Z₁) (z : Locked J Z₁) (r : Drops s g k N M) (u : g.b ≤ n) :
    weight (weighted s (selection L σ s g)) (restrictTo Z₁ (atLevel L σ g s C J V₃ tests n)) ≤
      expFee (-2*(n:ℝ)) * weight (weighted s (selection L σ s g)) (restrictTo Z₁ R₁) := by
  refine (weight_cover _ (fun c => restrictTo Z₁ (sending L σ g s C J V₃ tests n c))
    (fun _ => by unfold restrictTo atLevel; rw [inter_iUnion])).trans
    ((tsum_le_tsum fun c => send_price (c₁ := c) (p _ _) q c₀ l v (a _ _) y e z).trans ?_)
  rw [ENNReal.tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (receiving_sum L σ g s C V₃ n y e _) bot_le).trans (by
    rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (r n u) bot_le)

theorem price_exception
    (p : ∀ n, g.b ≤ n → ∀ S B, Offers α L σ g s C J S B n V₃ (tests n S B) R₁)
    (q : ReadyRates s g k N M) (c₀ : FewCuts C (Scores L σ id)) (l : Fintype.card α*2 ≤ M)
    (v : Admits V₃) (a : ∀ n S B, Invariant (tests n S B)) (y : Known R₁)
    (e : MeasurableSet Z₁) (z : Locked J Z₁) (r : Drops s g k N M)
    (h : ∀ z, R₀ z ⊆ ⋃ i : ℕ, atLevel L σ g s C J V₃ tests (g.b+i) z) :
    weight (weighted s (selection L σ s g)) (restrictTo Z₁ R₀) ≤
      expFee (-(g.b:ℝ)) * weight (weighted s (selection L σ s g)) (restrictTo Z₁ R₁) := by
  let μ := weighted s (selection L σ s g)
  refine (weight_cover μ (fun i : ℕ => restrictTo Z₁ (atLevel L σ g s C J V₃ tests (g.b+i)))
    (fun w => by unfold restrictTo; rw [← inter_iUnion];exact fun _ t => ⟨t.1,h w t.2⟩)).trans ?_
  refine (tsum_le_tsum (g := fun i : ℕ => expFee (-(g.b:ℝ)-1-i) * weight μ (restrictTo Z₁ R₁))
    (fun i => (price_level (p _ (Nat.le_add_right g.b i)) q c₀ l v (a _) y e z r
      (Nat.le_add_right g.b i)).trans (mul_le_mul_of_nonneg_right (expFee_mono ?_) bot_le))).trans ?_
  · have t : 1 ≤ (g.b:ℝ) := by exact_mod_cast q.tuning.start
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_of_nonneg_right ((series_drop _).trans (by rw [sub_add_cancel])) bot_le

end Layout
end Renewal
end Account
end Room
end Trace
end Toth
