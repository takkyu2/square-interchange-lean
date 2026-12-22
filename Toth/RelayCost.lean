module

public import Toth.GateCount

/-! Compose three changes without selecting measurable paths or counting every external entrance. -/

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


def TransitTest (s : ℝ) (D : Finset Site) (x y : Site) (f : Sample → I) (E Y : Set Sample) :=
  ∀ ω ∈ E, Both s ω D x y ∧ ∀ ξ, Turn s D {x,y} (base x) (base y) ω ξ → f ξ = f ω → ξ ∈ Y

def launch (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ) (x y : Site)
    (E : Set Sample) (p : Point) :=
  {ω ∈ E | Returning s ω D {x,y} lab n p}

def halt (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ) (x y : Site)
    (Y : Set Sample) (p : Point) :=
  flagged s D {x,y} lab n p ∩ Y

def reachedBy (s : ℝ) (D : Finset Site) (lab : Site → Site) (n : ℕ) (x y : Site)
    (f : Sample → I) (j : Phase) (E : Point → Set Sample) (p : Point) :=
  {ξ | j.done s D lab n x y p ξ ∧ ∃ ω ∈ E p,
    Turn s D {x,y} (j.src x y) (j.dst x p) ω ξ ∧ f ξ = f ω}

omit [Countable I] in
theorem TransitTest.chain (h : TransitTest s D x y f E Y) (c : Central D n x y)
    (lab : Site → Site) :
    ∃ F G, Sends s D lab n x y f .inner (launch s D lab n x y E) F ∧
      Sends s D lab n x y f .middle F G ∧ Sends s D lab n x y f .outer G (halt s D lab n x y Y) := by
  let step := reachedBy s D lab n x y f
  let F := step .inner (launch s D lab n x y E)
  let G := step .middle F
  refine ⟨F,G,?_,?_,?_⟩
  · intro p ω k
    refine ⟨⟨c.begin (h ω k.1).1 k.2,?_⟩,fun ξ t d e => ⟨d,ω,k,t,e⟩⟩
    obtain ⟨_,Q,q,_,u⟩ := k.2
    exact ⟨Q,q,u⟩
  · intro p ω k
    exact ⟨k.1,fun ξ t d e => ⟨d,ω,k,t,e⟩⟩
  intro p ζ k
  refine ⟨k.1,?_⟩
  intro η w z l
  obtain ⟨_,ξ,⟨_,ω,a,i,u⟩,j,b⟩ := k
  have t := h ω a.1
  exact ⟨z.2,t.2 η (relay c.ne (c.begin t.1 a.2) i j w) (l.trans (b.trans u))⟩

theorem triple_bound {a b c d e p : ℝ≥0∞} (h : 1 ≤ p)
    (u : a ≤ e + p*b) (v : b ≤ e + p*c) (w : c ≤ e + p*d) :
    a ≤ p^3 * (3*e + d) := by
  have t : 1 ≤ p^3 := one_le_pow₀ h
  apply (u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (v.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left w bot_le))) bot_le))).trans
  rw [show e+p*(e+p*(e+p*d)) = e+p*e+p^2*e+p^3*d by ring,
    show p^3*(3*e+d) = p^3*e+p^3*e+p^3*e+p^3*d by ring]
  exact add_le_add (add_le_add (add_le_add (le_mul_of_one_le_left' t)
    (mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ h (by decide : 1 ≤ (3:ℕ))) bot_le))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (by decide)) bot_le)) le_rfl

def price (a : ℕ) := expFee ((a:ℝ)^53)

theorem payment_price (v : Layout.Family s g a k N M) : payment g.m k ≤ price a := by
  rw [payment_eq (le_trans (by decide) v.regular.level)]
  exact expFee_mono (v.gates.up (by decide))

theorem price_one (a : ℕ) : 1 ≤ price a := by
  rw [price,expFee,ENNReal.one_le_ofReal,one_le_exp_iff]
  positivity

theorem TransitTest.tally_le (v : Layout.Family s g a k N M) (l : 4 ≤ M)
    (d : Venue L σ g s n m) (c : Central D n x y) (t : Exterior D f)
    (h : TransitTest s D x y f E Y) (β : ℝ) :
    let μ := mass L σ g s
    tally μ (launch s D (owner L σ) n x y E) ≤
      price a ^ 3 * (3 * leakage L σ g s n m β + (limit β * μ Y + surge μ s D n β)) := by
  intro μ
  have u {P Q} (i : Phase) (u : Sends s D (owner L σ) n x y f i P Q) :
      tally μ P ≤ leakage L σ g s n m β + price a * tally μ Q :=
    (u.fee v l d c t β).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (payment_price v) bot_le))
  obtain ⟨F,G,o,r,w⟩ := h.chain c (owner L σ)
  exact (triple_bound (price_one _) (u _ o) (u _ r) (u _ w)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (tally_cap (s := s)
      (C := {x,y}) d.deep μ β fun _ => Subset.rfl)) bot_le)

theorem many_real (ρ : Measure Sample)
    (k : ∀ ω ∈ E, ∃ F : Finset Point, r₀ ≤ (F.card:ℝ) ∧ ∀ i ∈ F, ω ∈ E₀ i) :
    ENNReal.ofReal r₀ * ρ E ≤ tally ρ E₀ := by
  refine le_trans ?_ (Many.charge (s := E) (E := E₀) (n := ⌈r₀⌉₊) ρ (fun ω t => ?_))
  · exact mul_le_mul_of_nonneg_right (by
      simpa using ENNReal.ofReal_le_ofReal (Nat.le_ceil r₀)) bot_le
  obtain ⟨F,m,v⟩ := k ω t
  exact ⟨F,Nat.ceil_le.mpr m,v⟩

def short (s : ℝ) (D : Finset Site) (n : ℕ) (x y : Site) (δ : ℝ) :=
  {ω | Circuit.count s D {x,y} n ω ≤ δ/4}

theorem short_small (j : δ ≤ Circuit.support s n {x,y}) :
    law s (short s (arena n) n x y δ) ≤ expFee (-δ/64) :=
  (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).mpr
    ((Circuit.concentrated ..).lower j)

theorem enter_many (ρ : Measure Sample) (f : Fine n lab) (δ : ℝ) (x y : Site) (E : Set Sample) :
    ENNReal.ofReal (δ/4) * ρ E ≤ ENNReal.ofReal (δ/4) * ρ (short s (arena n) n x y δ) +
      tally ρ (launch s (arena n) lab n x y E) := by
  let T := short s (arena n) n x y δ
  have u : E ⊆ T ∪ (E \ T) := by intro ω k;tauto
  refine (mul_le_mul_of_nonneg_left ((measure_mono u).trans (measure_union_le ..)) bot_le).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl (many_real ρ fun ω t =>
    ⟨Circuit.choices s (arena n) {x,y} n ω,?_,fun p a => ⟨t.1,choose f a⟩⟩)
  rw [Circuit.listed]
  exact (not_le.mp t.2).le

end Passage
end Tube
end Account
end Room
end Trace
end Toth
