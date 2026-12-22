module

public import Toth.GateRegister

/-! Charging a choice of gates to either a buffered repair or an ordinary visible exchange. -/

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

open Renewal Renewal.Layout Renewal.KeyEdit Real Filter

namespace Balance

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site}
  {k n a N M m i h : ℕ} {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {μ : I → Measure Sample} {X Y Z : I → Set Sample} {P Q R : I → Event}
  {B : Sample → ℝ} {b c r δ ε κ t : ℝ}

open Ear Seal
variable {A C W : Set Site} {x y : Site} {S : Set Sample} {lab : Site → Site}
  {T T' : PairTest} {R₀ R₁ : Event} {p q : Point} {sw : Bool}
  {F G : Route} {z : Point × Point} {H : Finset Site}

variable {U V : Survey L → Set Sample} {E : Survey L → Event} {d : ℝ}


def standard (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge) (s : ℝ)
    (C A : Set Site) (T : PairTest) : Event :=
  let c := owner L σ
  Layout.recorded L σ g s C id (touches c (Layout.visible c (Layout.screen A)) T)

def Funded (s : ℝ) (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (N : ℕ) (E R : Event) :=
  let μ := Billing.weighted s (selection L σ s g)
  KeyEdit.weight μ E ≤ ordinaryFactor s g k N * KeyEdit.weight μ R

theorem fund (v : Layout.Family s g a k N M) (j : FewCuts C (Scores L σ id))
    (a : Invariant T) (b : Known R₁)
    (u : Settles L σ g s C (Layout.visible (owner L σ) (Layout.screen A)) T R₁) :
    Funded s L σ g N (standard L σ g s C A T) R₁ :=
  let q := v.ready
  Layout.ordinary q.time q.lower q.base j q.tuning
    (fun _ _ p => screen_admits A _ _ p) (fun _ _ _ _ => rfl) a b u

def input (L : Lattice k D) (σ : Site → Fin (k+1)) (g : Garden.Gauge)
    (s : ℝ) (C A : Set Site) (m : ℕ) (T : PairTest) (E : Event) : Event :=
  fun z => raised L σ g s C A m T z ∪ E z

theorem input_cost (v : Layout.Family s g a k N 4) (c₀ : FewCuts C (Scores L σ id))
    (t : Invariant T) (b : Known R₀) (r : PaysRepair L σ g s C A T R₀)
    {E : Event} (p : Funded s L σ g N E R₁) (m : ℕ) :
    let μ := Billing.weighted s (selection L σ s g)
    KeyEdit.weight μ (input L σ g s C A m T E) ≤
      ENNReal.ofReal (tolerance g) * KeyEdit.weight μ R₀ +
      ENNReal.ofReal (charge a) * KeyEdit.weight μ R₁ := by
  have f : expFee (-(g.b:ℝ)) ≤ ENNReal.ofReal (tolerance g) :=
    ENNReal.ofReal_le_ofReal (by unfold tolerance;linarith [exp_pos (-(g.b:ℝ))])
  have h : ordinaryFactor s g k N ≤ ENNReal.ofReal (charge a) :=
    le_self_add.trans v.switch_le
  exact (weight_add ..).trans (add_le_add
    ((raised_cost v le_rfl c₀ t b r m).trans (mul_le_mul_of_nonneg_right f bot_le))
    (p.trans (mul_le_mul_of_nonneg_right h bot_le)))

def Moves (s : ℝ) (L : Lattice k D) (g : Garden.Gauge) (i : ℕ) (C A : Set Site)
    (T : PairTest) (E : Survey L → Event) (U : Survey L → Set Sample) (S : Set Sample) (h : ℕ) :=
  ∀ τ ω, ω ∈ U τ → ω ∉ S → ω ∈ withinCap L (Layout.extend τ) g s (100*i) →
    ∃ F : Finset (Point × Point), h ≤ F.card ∧
      ∀ z ∈ F, ω ∈ input L (Layout.extend τ) g s C A (100*i) T (E τ) z

def tickets (L : Lattice k D) (s : ℝ) (C W : Set Site) (sw : Bool) (p : Point)
    (V : Survey L → Set Sample) (τ : Survey L) :=
  register sw p s D C (owner L (Layout.extend τ)) W (V τ)

theorem run_step (w : Setup s g a k N i) (l : D ⊆ square (16384*2^i))
    (j : ∀ τ : Survey L, FewCuts C (Scores L (Layout.extend τ) id))
    (q : ∀ τ : Survey L, Inset D (owner L (Layout.extend τ)) W (2^i))
    (t : Invariant T)
    {R : Survey L → Event} (u : ∀ τ, Known (R τ))
    (r : ∀ τ, PaysRepair L (Layout.extend τ) g s C A T (R τ))
    (b : bill (surveyLaw s L g) R ≤ ENNReal.ofReal d)
    (y : ∀ τ, MeasurableSet (V τ))
    (f : ∀ τ, Funded s L (Layout.extend τ) g N (E τ) (tickets L s C W sw p V τ))
    (e : (law s).real S ≤ exp (-(g.b:ℝ))) (o : Moves s L g i C A T E U S h) :
    Step (surveyLaw s L g) U V h (traffic s D (2^i)) (charge a) (tolerance g) d := by
  refine ⟨_,fun τ => input L (Layout.extend τ) g s C A (100*i) T (E τ),
    R,tickets L s C W sw p V,w.bad L l e,?_,fun τ =>
    input_cost w.rates (j τ) t (u τ) (r τ) (f τ) _,b,fun τ => register_cap sw p s C (q τ) (y τ)⟩
  intro τ ω m k
  exact o τ ω m (fun d => k (.inr d)) (by_contra fun d => k (.inl d))

theorem begin_step (w : Setup s g a k N i) (l : D ⊆ square (16384*2^i))
    (j : ∀ τ : Survey L, FewCuts C (Scores L (Layout.extend τ) id))
    (q : ∀ τ : Survey L, Inset D (owner L (Layout.extend τ)) W (2^i))
    (a₀ : Allowed L A W) (y : ∀ τ, MeasurableSet (V τ))
    (f : ∀ τ, Funded s L (Layout.extend τ) g N (E τ) (tickets L s C W false (base x) V τ))
    (e : (law s).real S ≤ exp (-(g.b:ℝ))) (o : Moves s L g i C A (origin x) E U S h) :
    Step (surveyLaw s L g) U V h (traffic s D (2^i)) (charge a) (tolerance g)
      (charge a * scale s i) := by
  have t : ∀ τ, Capped (tickets L s C W false (base x) (fun _ => univ) τ)
      univ (traffic s D (2^i)) := fun τ => register_cap _ _ _ _ (q τ) MeasurableSet.univ
  exact run_step w l j q (origin_inv _) (fun τ => (t τ).1) (fun _ => origin_pays _ _ _ _ _ a₀)
    (capped_full (survey_sum ..) t (far_concentrated ..) (w.traffic_bound l)) y f e o

theorem end_step (w : Setup s g a k N i) (l : D ⊆ square (16384*2^i))
    (j : ∀ τ : Survey L, FewCuts C (Scores L (Layout.extend τ) id))
    (q : ∀ τ : Survey L, Inset D (owner L (Layout.extend τ)) W (2^i))
    (y₀ : ∀ τ, MeasurableSet (V τ))
    (f : ∀ τ, Funded s L (Layout.extend τ) g N (E τ) (tickets L s C W true (base x) V τ))
    (o : Moves s L g i C A (arriving x y) E U ∅ 1) :
    Step (surveyLaw s L g) U V 1 (traffic s D (2^i)) (charge a) (tolerance g) 1 := by
  have t := target_cap s D C (base x) (base y)
  refine run_step w l j q (arriving_inv _ _) (R := fun _ => byTarget s D C (base x) (base y))
    (fun _ => t.1) (fun _ => arriving_pays _ _ _ _ _ _ _ _) ?_ y₀ f ?_ o
  · rw [ENNReal.ofReal_one]
    exact capped_one (survey_sum ..) (X := fun _ => univ) (fun _ => t)
  rw [measureReal_empty]
  exact (exp_pos _).le

end Balance
end Tube
end Account
end Room
end Trace
end Toth
