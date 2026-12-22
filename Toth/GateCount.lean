module

public import Toth.Fallback

/-! Sum over the auxiliary entrance, including a central failure shared by every possible entrance. -/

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
variable {I : Type} [Countable I] {f : Sample → I} {j₀ : Phase}
  {E₀ E₁ E₂ E₃ : Point → Set Sample} {α : Type} [Fintype α] {r₀ δ β : ℝ}


def tally (ρ : Measure Sample) (E : Point → Set Sample) := ∑' p, ρ (E p)

def surge (ρ : Measure Sample) (s : ℝ) (D : Finset Site) (n : ℕ) (β : ℝ) :=
  ∫⁻ ω, ENNReal.ofReal (Balance.remainder β (Balance.traffic s D n ω)) ∂ρ

def limit (β : ℝ) := ENNReal.ofReal (8*β)

theorem tally_cap (h : Inset D lab (Balance.disc n) n) (ρ : Measure Sample) (β : ℝ)
    (g : ∀ p, E₀ p ⊆ flagged s D C lab n p ∩ S) :
    tally ρ E₀ ≤ limit β * ρ S + surge ρ s D n β := by
  let T p := flagged s D C lab n p ∩ toMeasurable ρ S
  have m (p) : MeasurableSet (T p) := flagged_meas.inter (measurableSet_toMeasurable ..)
  have u := measurableSet_toMeasurable ρ S
  have a (p) : E₀ p ⊆ T p := fun _ e => ⟨(g p e).1,subset_toMeasurable _ _ (g p e).2⟩
  refine (tsum_le_tsum fun p => measure_mono (a p) (μ := ρ)).trans ?_
  rw [Many.sum_eq ρ m,← measure_toMeasurable S,← lintegral_indicator_const u,surge,
    ← lintegral_add_left (measurable_const.indicator u)]
  refine lintegral_mono fun ω => ?_
  by_cases q : ω ∈ toMeasurable ρ S
  · rw [indicator_of_mem q]
    let F := notices D C lab (Balance.disc n) (data s D C lab ω)
    have r := (Many.upper (E := T) (ω := ω) (n := F.card) ⟨F,le_rfl,fun _ b => b.1⟩).trans
      ((ENNReal.ofReal_natCast _).ge.trans (ENNReal.ofReal_le_ofReal (h.bound s ω C)))
    rcases le_total (Balance.traffic s D n ω) (8*β) with v|v
    · exact (r.trans (ENNReal.ofReal_le_ofReal v)).trans le_self_add
    exact (r.trans (ENNReal.ofReal_le_ofReal (Balance.linear v))).trans le_add_self
  have e (p) : ω ∉ T p := fun v => q v.2
  simp [Many.choices,e]

def allowance (ρ : Measure Sample) (s : ℝ) (D : Finset Site) (n : ℕ) (β : ℝ)
    (g : Garden.Gauge) :=
  limit β * (expFee (-(g.b:ℝ)) * ρ univ) + surge ρ s D n β

theorem last_gap (v : Layout.Family s g a k N M) (l : 4 ≤ M)
    (d : Venue L σ g s n m) (b : r ≤ 4200) (β : ℝ)
    (u : ∀ p ω, ω ∈ E₀ p → ¬timeZero p ∧ ω ∈ gap L σ g s n m r x y q p) :
    tally (mass L σ g s) E₀ ≤ allowance (mass L σ g s) s D n β g := by
  let μ := mass L σ g s
  let T := flagged s D {x,y} (owner L σ) n
  have z (p : Point) : μ (E₀ p) ≤ expFee (-(g.b:ℝ)) * μ (T p) := by
    by_cases e : timeZero p
    · have h : E₀ p = ∅ := Set.eq_empty_of_forall_notMem fun ω a => (u p ω a).1 e
      simp [h]
    exact (measure_mono fun _ a => (u p _ a).2).trans (gap_fee v l d b x y q p
      (fun _ k => k e))
  refine (tsum_le_tsum z).trans ?_
  rw [ENNReal.tsum_mul_left]
  have h : tally μ T ≤ limit β * μ univ + surge μ s D n β :=
    tally_cap (s := s) (C := {x,y}) d.deep _ _ fun _ _ j => ⟨j,mem_univ _⟩
  refine (mul_le_mul_of_nonneg_left h bot_le).trans ?_
  rw [mul_add, mul_left_comm,allowance]
  exact add_le_add le_rfl (mul_le_of_le_one_left' (by
    simp [expFee]))

theorem all_gaps (v : Layout.Family s g a k N M) (l : 4 ≤ M)
    (d : Venue L σ g s n m) (β : ℝ)
    (u : ∀ p ω, ω ∈ E₀ p → j₀.valid s D (owner L σ) n x y p ω ∧
      ω ∈ gap L σ g s n m j₀.radius x y (j₀.src x y) (j₀.dst x p)) :
    tally (mass L σ g s) E₀ ≤ allowance (mass L σ g s) s D n β g := by
  cases j₀ with
  | inner =>
    exact last_gap (q := base x) (x := x) (y := y) v l d Phase.inner.placed β
      (fun p ω a => ⟨(u p ω a).1.1.nt,(u p ω a).2⟩)
  | outer =>
    exact last_gap (q := base y) (x := x) (y := y) v l d Phase.outer.placed β
      (fun p ω a => ⟨(u p ω a).1.1.nt,(u p ω a).2⟩)
  | middle =>
    refine le_trans (tally_cap (s := s) (C := {x,y}) d.deep _ β
      (S := gap L σ g s n m Phase.middle.radius x y (base y) (base x)) (fun p ω a =>
        ⟨Phase.registered (u p ω a).1.1 (u p ω a).1.2,(u p ω a).2⟩)) ?_
    exact add_le_add (mul_le_mul_of_nonneg_left
      (gap_fee v l d Phase.middle.placed x y _ _ (fun _ _ => mem_univ _)) bot_le) le_rfl

def cutoff (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (n m : ℕ) (β : ℝ) :=
  limit β * mass L σ g s (withinCap L σ g s m)ᶜ + surge (mass L σ g s) s D n β

theorem beyond (d : Venue L σ g s n m) (β : ℝ)
    (u : ∀ p ω, ω ∈ E₀ p → j₀.valid s D (owner L σ) n x y p ω ∧
      ω ∉ withinCap L σ g s m) :
    tally (mass L σ g s) E₀ ≤ cutoff L σ g s n m β :=
  tally_cap (s := s) (C := {x,y}) d.deep _ _ fun p ω a =>
    ⟨Phase.registered (u p ω a).1.1 (u p ω a).1.2,(u p ω a).2⟩

theorem divide (ρ : Measure Sample) (g : ∀ p, E₀ p ⊆ E₁ p ∪ E₂ p ∪ E₃ p) :
    tally ρ E₀ ≤ tally ρ E₁ + tally ρ E₂ + tally ρ E₃ := by
  unfold tally
  rw [← tsum_add,← tsum_add]
  exact tsum_le_tsum fun p => ((measure_mono (g p)).trans (measure_union_le ..)).trans
    (add_le_add (measure_union_le ..) le_rfl)

def leakage (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (n m : ℕ) (β : ℝ) :=
  cutoff L σ g s n m β + allowance (mass L σ g s) s D n β g

def Sends (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ) (x y : Site)
    (f : Sample → I) (i : Phase) (E Y : Point → Set Sample) :=
  ∀ p ω, ω ∈ E p → i.valid s D lab n x y p ω ∧
    ∀ ξ, Turn s D {x,y} (i.src x y) (i.dst x p) ω ξ →
      i.done s D lab n x y p ξ → f ξ = f ω → ξ ∈ Y p

theorem Sends.fee (v : Layout.Family s g a k N M) (l : 4 ≤ M)
    (d : Venue L σ g s n m) (c : Central D n x y) (t : Exterior D f)
    (h : Sends s D (owner L σ) n x y f j₀ E₀ E₁) (β : ℝ) :
    let μ := mass L σ g s
    tally μ E₀ ≤ leakage L σ g s n m β + payment g.m k * tally μ E₁ := by
  intro μ
  let bad p := gap L σ g s n m j₀.radius x y (j₀.src x y) (j₀.dst x p)
  let W := withinCap L σ g s m
  let Z p := (E₀ p ∩ W) \ bad p
  have z (p) : E₀ p ⊆ (E₀ p \ W) ∪ (E₀ p ∩ bad p) ∪ Z p := by
    intro ω e
    by_cases a : ω ∈ W
    · by_cases b : ω ∈ bad p
      · exact .inl (.inr ⟨e,b⟩)
      exact .inr ⟨⟨e,a⟩,b⟩
    exact .inl (.inl ⟨e,a⟩)
  refine (divide μ z).trans (add_le_add (add_le_add (beyond (j₀ := j₀) (x := x) (y := y)
    d β (fun p ω e => ⟨(h p ω e.1).1,e.2⟩)) (all_gaps (j₀ := j₀) (x := x) (y := y)
      v l d β (fun p ω e => ⟨(h p ω e.1).1,e.2⟩))) ?_)
  unfold tally
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun p => ordinary_fee v (d.interior j₀.placed) t x y (j₀.src x y)
    (j₀.dst x p) fun ω e => Phase.simple d c (h p ω e.1.1).1 e.1.2 e.2 (h p ω e.1.1).2

end Passage
end Tube
end Account
end Room
end Trace
end Toth
