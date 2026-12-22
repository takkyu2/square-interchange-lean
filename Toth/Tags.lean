module

public import Toth.TurnChain

/-! Decompose the price by a countable exterior observation. -/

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
variable {I : Type} [Countable I] {f : Sample → I}

def Exterior (D : Finset Site) (f : Sample → I) :=
  ∀ i, MeasurableSet {ω | f ω = i} ∧ Locked (core D) {ω | f ω = i}

theorem Exterior.sum (h : Exterior D f) (ρ : Measure Sample) (E : Set Sample) :
    (∑' i, ρ ({ω | f ω = i} ∩ E)) = ρ E := by
  have a : (⋃ i, {ω | f ω = i}) = univ := by ext; simp
  have b : Pairwise (Function.onFun Disjoint (fun i => {ω | f ω = i})) :=
    fun i j ne => Set.disjoint_left.mpr (fun _ di dj => ne (di.symm.trans dj))
  have e := Measure.restrict_iUnion b (fun i => (h i).1) (μ := ρ)
  rw [a,Measure.restrict_univ] at e
  conv_rhs => rw [e,Measure.sum_apply_of_countable]
  exact tsum_congr fun i => by rw [Measure.restrict_apply' (h i).1,Set.inter_comm]

theorem Exterior.charge (h : Exterior D f) (ρ : Measure Sample) {B : ℝ≥0∞}
    (k : ∀ i S, MeasurableSet S → Locked (core D) S → S = {ω | f ω = i} →
      ρ (S ∩ E) ≤ B * ρ (S ∩ Y)) :
    ρ E ≤ B * ρ Y := by
  rw [← h.sum ρ E,← h.sum ρ Y,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i => k _ _ (h i).1 (h i).2 rfl

def mass (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge) (s : ℝ) :=
  weighted s (selection L σ s g)

theorem ordinary_fee (v : Layout.Family s g a k N M) (h : Interior L σ g s A)
    (t : Exterior D f) (x y : Site) (p q : Point)
    (u : ∀ ω ∈ E, ScreenMove L σ g s {x,y} A p q {ξ | f ξ = f ω → ξ ∈ Y} ω) :
    mass L σ g s E ≤ payment g.m k * mass L σ g s Y := by
  refine t.charge _ (fun i S e z eq => ?_)
  let J := {ξ | f ξ = i → ξ ∈ Y}
  have c : S ∩ J ⊆ S ∩ Y := fun ξ j => ⟨j.1,j.2 (show ξ ∈ {ω | f ω = i} from eq ▸ j.1)⟩
  have l : S ∩ E ⊆ S ∩ (S ∩ E) := fun _ m => ⟨m.1,m⟩
  refine (measure_mono l).trans ((screen_cost (x₀ := p) (y₀ := q) (F₀ := J) v
    (pair_cuts x y _) h e z ?_).trans (mul_le_mul_of_nonneg_left (measure_mono c) bot_le))
  intro ω a
  have d : f ω = i := show ω ∈ {ω | f ω = i} from eq ▸ a.1
  subst i
  exact u ω a.2

variable {α : Type} [Fintype α] {sw : Bool}

theorem supply_mono (e : E ⊆ Y) (h : Supplies α L σ g s C U P Q sw E ω) :
    Supplies α L σ g s C U P Q sw Y ω := by
  intro l r x m t y u v
  obtain ⟨a,b,c,d,j,k⟩ := h _ _ _ _ _ _ u v
  exact ⟨a,b,c,d,j,fun η f => ⟨(k η f).1,fun ξ i w r => e ((k η f).2 ξ i w r)⟩⟩

def Served (α : Type) [Fintype α] (L : Lattice k D) (σ : Site → Fin (k+1))
    (g : Garden.Gauge) (s : ℝ) (C A : Set Site) (p q : Point) (n : ℕ)
    (Y : Set Sample) (ω : Sample) :=
  ∃ U B P Q V sw, FixedPlan L σ g s U B n ω ∧
    (∀ u ∈ repairBody L g U B, u ∈ A) ∧
    Starts s ω D C (owner L σ) p P ∧ Starts s ω D C (owner L σ) q Q ∧ p ≠ q ∧
    Marked (owner L σ) (precinct L σ (repairBody L g U B)) (Layout.screen A)
      (Layout.hidden L σ g s ω) P Q V ∧ Supplies α L σ g s C (repairBody L g U B) P Q sw Y ω

theorem repair_fee (v : Layout.Family s g a k N M) (h : Interior L σ g s A)
    (t : Exterior D f) (x y : Site) (p q : Point) (l : Fintype.card α*2 ≤ M) (b : g.b ≤ n)
    (u : ∀ ω ∈ E, Served α L σ g s {x,y} A p q n {ξ | f ξ = f ω → ξ ∈ Y} ω) :
    mass L σ g s E ≤ expFee (-2*(n:ℝ)) * mass L σ g s Y := by
  let μ := mass L σ g s
  refine t.charge _ (fun i S e z eq => ?_)
  let F := toMeasurable μ (S ∩ Y)
  let J := Sᶜ ∪ F
  have c : S ∩ J ⊆ F := fun ξ j => j.2.resolve_left (not_not.mpr j.1)
  refine le_trans ?_ ((inside_level v (pair_cuts x y _) l h
    (e.compl.union (measurableSet_toMeasurable μ (S ∩ Y))) e z b p q).trans
      (mul_le_mul_of_nonneg_left ((measure_mono c).trans (measure_toMeasurable _).le) bot_le))
  apply measure_mono
  rintro ω ⟨a,d⟩
  obtain ⟨U,B,P,Q,V,sw,j,m,ip,iq,ne,w,o⟩ := u ω d
  refine ⟨a,enter_order v (pair_cuts x y _) h ip iq ne j m w (supply_mono ?_ o)⟩
  intro ξ z
  by_cases k : ξ ∈ S
  · rw [eq] at a k
    exact .inr (subset_toMeasurable μ _ ⟨by rwa [eq],z ((show f ξ = i from k).trans
      (show f ω = i from a).symm)⟩)
  exact .inl k

end Passage
end Tube
end Account
end Room
end Trace
end Toth
