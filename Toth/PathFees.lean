module

public import Toth.WeightedFees

/-! Charge a successful stage of the relay at the loss of that stage. -/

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

namespace Tube

open Planar Grid

namespace Passage

open Ear Pace Renewal Renewal.Layout Renewal.KeyEdit Real Filter Course.Bars
variable {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {C A W : Set Site}
  {lab : Site → Site} {p q z : Point} {x y w : Site} {l m n j k i r h d a N M : ℕ}
  {P Q F G R : Route} {H U V : Finset Site} {u t b e : List Point}
  {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {z₀ : Point × Point} {R₀ R₁ : Event} {τ : Survey L}
  {E Y S : Set Sample} {ρ : Measure Sample}


open Billing
variable {Z : Finset Point} {φ : Point → Point} {j₀ : Phase}
  {E₀ E₁ E₂ : Point → Set Sample} {Y₀ : ℕ → Set Sample} {Y₁ : ℕ → Point → Set Sample}
  {β δ c : ℝ} {r₀ : ℝ≥0∞}
  {f₀ f₁ : ℕ → ℝ≥0∞} {I : Type}

theorem charge_served (v : Layout.Family s g a k N M) (l : 1030 ≤ M)
    (h : Interior L σ g s A) (Z : Finset Point) (x y : Site) (p q : Point)
    (u : ∀ ω ∈ E, ∃ j ≥ g.b, ∃ i ≤ 513,
      Served (Bool ⊕ Fin i) L σ g s {x,y} A p q j
        {ξ | reportsAt s D Z ξ = reportsAt s D Z ω → ξ ∈ Y₀ j} ω) :
    mass L σ g s E ≤ ∑' j, tariff j * mass L σ g s (Y₀ j) := by
  let μ := mass L σ g s
  let T (j i : ℕ) := {ω | g.b ≤ j ∧ Served (Bool ⊕ Fin i) L σ g s {x,y} A p q j
    {ξ | reportsAt s D Z ξ = reportsAt s D Z ω → ξ ∈ Y₀ j} ω}
  have b : E ⊆ ⋃ j, ⋃ i ∈ Finset.range 514, T j i := by
    intro ω m
    obtain ⟨j,r,i,c,w⟩ := u ω m
    exact mem_iUnion.mpr ⟨j,mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le c),⟨r,w⟩⟩⟩
  refine ((measure_mono b).trans (measure_iUnion_le _)).trans (tsum_le_tsum fun j => ?_)
  refine (measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum
    (g := fun _ => expFee (-2*(j:ℝ)) * μ (Y₀ j)) ?_).trans ?_)
  · intro i t
    by_cases a₀ : g.b ≤ j
    · apply repair_fee (α := Bool ⊕ Fin i) v h (reportsAt_ext s D Z) x y p q _ a₀
      · exact fun _ e => e.2
      have := Finset.mem_range.mp t
      simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
      omega
    have : T j i = ∅ := eq_empty_iff_forall_notMem.mpr fun _ e => a₀ e.1
    simp [this]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,tariff,mul_assoc]
  exact le_of_eq (by norm_num [μ])

def Staged (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ) (x y : Site)
    (Z : Finset Point) (Y : ℕ → Set Sample) (d : ℕ) (j₀ : Phase)
    (E : Point → Set Sample) (F : ℕ → Point → Set Sample) :=
  ∀ p ω, ω ∈ E p → j₀.valid s D lab n x y p ω ∧
    ∃ φ, Stable x y p φ ∧ Guided s D x y Z φ Y d ω ∧
    ∀ r ξ, j₀.done s D lab n x y p ξ →
      Guided s D x y Z (advanceBy j₀ x y p φ) Y r ξ → ξ ∈ F r p

theorem Staged.fee (v : Layout.Family s g a k N M) (l : 1030 ≤ M)
    (w : Venue L σ g s n m) (c : Central D n x y)
    (h : Staged s D (owner L σ) n x y Z Y₀ d j₀ E₀ Y₁) (β : ℝ) :
    let μ := mass L σ g s
    tally μ E₀ ≤ cutoff L σ g s n m β + fees a (fun r => tally μ (Y₁ r)) d := by
  intro μ
  let bad p := gap L σ g s n m j₀.radius x y (j₀.src x y) (j₀.dst x p)
  let W := withinCap L σ g s m
  let O p := (E₀ p ∩ W) \ bad p
  have z (p) : E₀ p ⊆ (E₀ p \ W) ∪ O p ∪ (E₀ p ∩ bad p) := by
    intro ω e
    by_cases a : ω ∈ W
    · by_cases b : ω ∈ bad p
      · exact .inr ⟨e,b⟩
      exact .inl (.inr ⟨⟨e,a⟩,b⟩)
    exact .inl (.inl ⟨e,a⟩)
  rw [fees,← add_assoc]
  refine (divide μ z).trans (add_le_add (add_le_add (beyond (j₀ := j₀) (x := x) (y := y)
    w β (fun p ω e => ⟨(h p ω e.1).1,e.2⟩)) ?_) ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (payment_price v) bot_le)
    unfold tally
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun p => ordinary_fee v (w.interior j₀.placed) (reportsAt_ext s D Z)
      x y (j₀.src x y) (j₀.dst x p) ?_
    intro ω e
    obtain ⟨a₀,φ,u,f,r⟩ := h p ω e.1.1
    exact Phase.simple w c a₀ e.1.2 e.2 (fun ξ b a t => r d ξ a (f.ordinary u b a₀.1 t))
  unfold tally
  simp only [← ENNReal.tsum_mul_left]
  rw [tsum_comm (f := fun j p => tariff j * μ (Y₁ (d*lossFactor (j+1)) p))]
  refine tsum_le_tsum fun p => charge_served (Y₀ := fun j => Y₁ (d*lossFactor (j+1)) p)
    v l (w.interior j₀.placed) Z x y (j₀.src x y) (j₀.dst x p) ?_
  intro ω e
  obtain ⟨a₀,φ,u,f,r⟩ := h p ω e.1
  exact f.repair (Y₁ := fun j => Y₁ (d*lossFactor (j+1)))
    c v w a₀ u e.2 (fun _ => r _)

end Passage
end Tube
end Account
end Room
end Trace
end Toth
