module

public import Toth.RelaySum

/-! A law comparison on the square, uniform over the two marked sites and the exterior observation. -/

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

variable {c : ℝ}


def capacity : ℝ := Grid.factor 16384
def multiplier (c : ℝ) := 32*capacity/c

theorem capacity_one : 1 ≤ capacity := by norm_num [capacity,Grid.factor]

theorem multiplier_one (h : 0 < c) (u : c ≤ 1) : 1 ≤ multiplier c :=
  (le_div_iff₀ h).mpr (by linarith [capacity_one])

theorem central_inside (p : 0 < n) : square (4201*n) ⊆ arena n :=
  square_mono (by unfold extent; omega)

theorem centered (p : 0 < n) (l : x ∈ square (64*n)) (r : y ∈ square (64*n)) (u : x ≠ y) :
    Central (arena n) n x y :=
  ⟨l,r,(square_mono (Nat.mul_le_mul_right n (by decide : 64 ≤ 4201))).trans (central_inside p),u⟩

structure Operating (s c : ℝ) (g : Garden.Gauge) (a k N M i : ℕ) : Prop where
  rates : Layout.Family s g a k N M
  quota : 4 ≤ M
  large : 2*16384+1 ≤ i
  start : g.b ≤ i
  thick : 324*k ≤ 2^i
  reach : reachCap k (100*i) ≤ 2^i
  room : safety k g ≤ 2^i
  pos : 0 < c
  small : c ≤ 1
  high : 64*g.b ≤ c * scale s i

namespace Operating

variable (v : Operating s c g a k N M i)

include v

theorem grid : Nonempty (Lattice k (arena (2^i))) := by
  obtain ⟨x,y,h,l,t⟩ := square_wide (show 0 < (2:ℕ)^i by positivity)
  have := v.thick
  have e : WideBox k (arena (2^i)) := ⟨x,y,by omega,by omega,t⟩
  exact e.grid (Nat.zero_lt_of_lt (v.rates.basic.nat.trans_le v.rates.a_k))

theorem venue (L : Lattice k (arena (2^i))) (σ : Site → Fin (k+1)) :
    Venue L σ g s (2^i) (100*i) := by
  have h : 56*k ≤ 2^i := by have := v.thick;omega
  exact ⟨h,v.room,v.reach,central_inside (by positivity),Balance.inset_disc h _⟩

theorem rate : 64 ≤ (g.b:ℝ) := by
  have t := v.rates.big
  have u : a ≤ g.b := by rw [v.rates.seeds]; exact Nat.le_self_pow (by decide) _
  exact_mod_cast (show 64 ≤ g.b by omega)

theorem sized : c * scale s i ≤ capacity * scale s i :=
  mul_le_mul_of_nonneg_right (v.small.trans capacity_one) (Transit.scale_nonneg ..)

theorem bottom : 1 ≤ limit (capacity * scale s i) := by
  rw [limit,ENNReal.one_le_ofReal]
  linarith only [v.sized,v.high,v.rate]

theorem rare : peak (capacity * scale s i) ≤ reject g := by
  refine ENNReal.ofReal_le_ofReal ?_
  have b : (64:ℝ) ≤ exp (3*g.b) := by linarith only [v.rate,add_one_le_exp (3*g.b)]
  refine (mul_le_mul_of_nonneg_right b (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [v.sized,v.high]

theorem tight :
    limit (capacity * scale s i) ≤ ENNReal.ofReal (c * scale s i / 4) *
      ENNReal.ofReal (multiplier c) := by
  have e : 0 < c := v.pos
  rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg e.le (Transit.scale_nonneg ..)) (by norm_num))]
  exact ENNReal.ofReal_le_ofReal (by unfold multiplier; field_simp; exact le_of_eq (by ring))

end Operating

def Compares (s : ℝ) (D : Finset Site) (x y : Site) (B δ : ℝ) :=
  ∀ {I : Type} [Countable I] (f : Sample → I), Exterior D f →
  ∀ E Y, TransitTest s D x y f E Y →
    law s E ≤ ENNReal.ofReal B * law s Y + ENNReal.ofReal δ

theorem Operating.compare (v : Operating s c g a k N M i)
    (j : c * scale s i ≤ Circuit.support s (2^i) {x,y}) (u : Central (arena (2^i)) (2^i) x y) :
    Compares s (arena (2^i)) x y (bid (multiplier c) a) (margin (multiplier c) a g) := by
  intro I _ f t E Y h
  obtain ⟨L⟩ := v.grid
  have d := area_bound (2^i)
  have w : (∫ ω, Balance.traffic s (arena (2^i)) (2^i) ω ∂law s) ≤ capacity * scale s i :=
    Dial.far_mean s _ (show ((arena (2^i)) : Set Site) ⊆ (square (16384*2^i) : Set Site)
      from d) (by positivity : 0 < (2:ℕ)^i)
  have b := v.start
  have u₀ : Balance.total (Balance.surveyLaw s L g) (Balance.excluded s L g (100*i)) ≤ reject g :=
    (Balance.excluded_cost L v.rates v.large (by omega) d).trans (expFee_mono (by
      have : (g.b:ℝ) ≤ i := Nat.cast_le.mpr b
      linarith))
  refine raw_cancel (by linarith only [v.high,v.rate]) (multiplier_one v.pos v.small)
    v.bottom (ENNReal.ofReal_le_ofReal ?_) v.tight (expFee_mono ?_) v.rare
    (survey_bound v.rates v.quota (v.venue L) u t h u₀ j w)
  · linarith only [v.high,v.sized,v.rate]
  linarith only [v.high]

def Plentiful (s c : ℝ) (i : ℕ) :=
  ∀ C : Set Site, C ⊆ square (64*2^i) → c * scale s i ≤ Circuit.support s (2^i) C

theorem abundant (hs : 0 < s) (g : Dyadic.Growing s) :
    ∃ (w : ℕ) (c : ℝ), 0 < c ∧ c ≤ 1 ∧ ∀ᶠ i in atTop, Dyadic.good s 6 w i → Plentiful s c i := by
  obtain ⟨b,d,u,h⟩ := Circuit.many hs g
  refine ⟨b+6,min d 1,lt_min u one_pos,min_le_right ..,?_⟩
  filter_upwards [h] with i t
  exact fun j _ v => (mul_le_mul_of_nonneg_right (min_le_left _ _) (g.scale_pos i).le).trans (t j _ v)

end Passage
end Tube
end Account
end Room
end Trace
end Toth
