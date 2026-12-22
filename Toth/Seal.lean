module

public import Toth.TwoCharges
public import Toth.Provide
import Mathlib.Tactic.Linarith

/-! Separate the analytic price estimates for the two surgeries from the physical clock input. -/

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

namespace Seal

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D A : Finset Site} {C : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d : ℕ} {K : ℝ≥0∞}


open Planar

variable {P Q F G : Route} {m n r b N l h : ℕ} {u : Point}
  {v : Finset Point → Point → Bool} {U : Set Sample} {J : Finset Edge}

open Grid Real

variable {a L j : ℕ} {δ ρ ε M : ℝ}

theorem depth_smaller (k : Depth D c b d a) (t : m ≤ b) : Depth D c m d a :=
  ⟨fun x y h z e i => k.1 x y h z e (square_mono t i),k.2⟩

theorem loss (k : Depth D c b d a) (t : m ≤ b) (i : Narrow D c m j)
    (ha : 0 < a) (sub : D ⊆ square (L*a))
    (low : (4*h:ℝ) ≤ ∫ ω, abundance s D cut r m b j ω ∂law s)
    (high : 4 * (Grid.factor L * conductance s a) ≤ N) (U : Set Sample) :
    (law s).real (firstLoss s D c U r m b h N) ≤ (law s).real Uᶜ + expense h N ∧
    (law s).real (nextLoss s D c U b N) ≤ (law s).real Uᶜ + expense h N := by
  let f := abundance s D cut r m b j
  let g := farCount s D (incident D) a univ
  have e : Concentrated (law s) f := abundance_concentrated ..
  have v : Concentrated (law s) g := far_concentrated ..
  have z : 4 * (∫ ω, g ω ∂law s) ≤ N := (mul_le_mul_of_nonneg_left
    (far_mean s (incident D) (show (D : Set Site) ⊆ (square (L*a) : Set Site) from sub) ha)
    (by norm_num : (0:ℝ) ≤ 4)).trans high
  let E := {ω | f ω ≤ (4*h:ℝ)/4}
  let F := {ω | (N:ℝ) ≤ g ω}
  have u : (law s).real (Uᶜ ∪ (E ∪ F)) ≤ (law s).real Uᶜ + expense h N :=
    (measureReal_union_le ..).trans (add_le_add le_rfl ((measureReal_union_le ..).trans
      (add_le_add (e.lower low) (v.upper z))))
  refine ⟨(measureReal_mono ?_).trans u,(measureReal_mono ?_).trans u⟩
  · intro ω h₁
    by_contra t₁
    have x : ¬ f ω ≤ (4*h:ℝ)/4 := fun h => t₁ (.inr (.inl h))
    have y : ¬ (N:ℝ) ≤ g ω := fun h => t₁ (.inr (.inr h))
    apply h₁
    refine ⟨not_not.mp fun h => t₁ (.inl h),
      Nat.cast_le.mp (((depth_smaller k t).bound s ω cut).trans (not_le.mp y).le),
      entrants s D cut r m b j ω,?_,?_⟩
    · apply Nat.cast_le (α := ℝ) |>.mp
      rw [entrants_card]
      unfold f at x
      linarith
    intro q hq
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hq
    exact i.turns hg
  intro ω h₁
  by_contra t₁
  have y : ¬ (N:ℝ) ≤ g ω := fun h => t₁ (.inr (.inr h))
  exact h₁ ⟨not_not.mp fun h => t₁ (.inl h),
    Nat.cast_le.mp ((k.bound s ω cut).trans (not_le.mp y).le)⟩

theorem real_charges {p q u z : ℝ≥0∞} (i : 0 ≤ δ)
    (hq : q ≠ ⊤) (hu : u ≠ ⊤)
    (b : z ≤ h * ENNReal.ofReal δ) (hb : 0 < h) (j : 0 ≤ ρ)
    (l : ρ * (N+1:ℕ) ≤ M * h) (w :
      h * p ≤ h * q + (z + ENNReal.ofReal ρ * ((N+1:ℕ) * u))) :
    p.toReal ≤ q.toReal + δ + M * u.toReal := by
  have r := w.trans (add_le_add le_rfl (add_le_add b le_rfl))
  have t := ENNReal.toReal_mono (by finiteness) r
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at t
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal i,ENNReal.toReal_ofReal j] at t
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ) by positivity)
  linarith only [t,mul_le_mul_of_nonneg_right l (show 0 ≤ u.toReal from ENNReal.toReal_nonneg)]


/-- Sufficient data for closing a trajectory in a finite region. The clock
exceptions in the two comparisons need not be independent or identical. -/
structure Input (s : ℝ) (a l n : ℕ) (Z M ε : ℝ) where
  D : Finset Site
  c : Site → ℕ
  r : ℕ
  m : ℕ
  b : ℕ
  j : ℕ
  d : ℕ
  L : ℕ
  N : ℕ
  h : ℕ
  V₁ : Finset Point → Point → Bool
  V₂ : Finset Point → Point → Bool
  J₁ : Finset Edge
  J₂ : Finset Edge
  U₁ : Set Sample
  U₂ : Set Sample
  K₁ : ℝ
  K₂ : ℝ
  δ₁ : ℝ
  δ₂ : ℝ
  root : 0 ∈ D
  inner : D ⊆ square (n-1)
  sub : D ⊆ square (L*a)
  widths : m ≤ b
  tight : Narrow D c m j
  depth : Depth D c b d a
  pos : 0 < h
  lo : (4*h:ℝ) ≤ ∫ ω, abundance s D cut r m b j ω ∂law s
  hi : 4 * (Grid.factor L * conductance s a) ≤ N
  one : OpenPrice s D cut c J₁ V₁ U₁ (ENNReal.ofReal K₁)
  two : OpenPrice s D cut c J₂ V₂ U₂ (ENNReal.ofReal K₂)
  near₁ : localizes D c V₁ m
  near₂ : localizes D c V₂ b
  far : ∀ ω ∈ U₂, avoids s ω D c V₂ l
  fee₁ : 0 ≤ K₁ ∧ K₁ * (N+1:ℕ) ≤ M*h
  fee₂ : 0 ≤ K₂ ∧ K₂ * (N+1:ℕ) ≤ M*Z
  bad₁ : 0 ≤ δ₁ ∧ ∑' u, law s (firstFail s D c U₁ V₁ r m b n N u) ≤
    h * ENNReal.ofReal δ₁
  bad₂ : 0 ≤ δ₂ ∧ ∑' u, law s (nextFail s D c U₂ V₂ r b N u) ≤ ENNReal.ofReal δ₂
  spent : (law s).real U₁ᶜ + expense h N + δ₁ +
    M*((law s).real U₂ᶜ + expense h N + δ₂) ≤ ε

variable {Z : ℝ}

theorem Input.decrease (w : Input s a l n Z M ε) (e : 0 ≤ M) (ha : 0 < a) :
    (law s).real (reaches s n) ≤ ε + M^2 * Z * (law s).real (reaches s l \ reaches s n) := by
  have u := real_charges w.bad₁.1 (measure_ne_top (law s) _) (measure_ne_top (law s) _)
    w.bad₁.2 w.pos w.fee₁.1 w.fee₁.2 (first_bound w.one w.root w.near₁ w.r w.b n w.N w.h)
  have v := real_charges (h := 1) (N := w.N) (p := law s (middle s w.D w.c w.r w.b))
    (u := law s (reaches s l \ reaches s n)) (q := law s (nextLoss s w.D w.c w.U₂ w.b w.N))
    (z := ∑' u, law s (nextFail s w.D w.c w.U₂ w.V₂ w.r w.b w.N u)) (M := M * Z)
    w.bad₂.1 (measure_ne_top (law s) _) (measure_ne_top (law s) _) (by simpa using w.bad₂.2)
    (by decide) w.fee₂.1 (by simpa using w.fee₂.2)
    (by simpa using next_bound w.two w.near₂ w.inner w.far w.r w.N)
  have f := (loss w.depth w.widths w.tight ha w.sub w.lo w.hi w.U₁).1
  have g := (loss w.depth w.widths w.tight ha w.sub w.lo w.hi w.U₂).2
  have j := w.spent
  unfold Measure.real at *
  linarith only [u,j,f,mul_le_mul_of_nonneg_left v e,mul_le_mul_of_nonneg_left g e]



open Toth.Dyadic Filter

def Annuli (s : ℝ) (u w : ℕ) : Prop :=
  ∃ (b : ℕ) (M : ℝ), 0 < M ∧ ∀ᶠ i in atTop, good s u w i →
    Nonempty (Input s (2^i) (2^i) (2^(i+b)) (scale s i) M (theta s/2))

theorem Annuli.closing {u w : ℕ} (s : ℝ) (hs : 0 < s) (a : Annuli s u w) :
    Closing s u w := by
  obtain ⟨b,M,h,t⟩ := a
  refine ⟨b,M^2,by positivity,?_⟩
  filter_upwards [t] with i gi
  intro z
  obtain ⟨w⟩ := gi z
  have l := theta_le_arm s hs (i+b)
  unfold arm at *
  linarith only [l,w.decrease h.le (by positivity)]


end Seal
end Account
end Room
end Trace
end Toth
