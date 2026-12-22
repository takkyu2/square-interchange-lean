module

public import Toth.RelayScale

/-! Check the spatial margins at growing resolution and the scale-dependent bound on the offer. -/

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

open Marks Marks.Bands Selection
variable {c B d r : ℝ} {K w₀ : ℕ}


theorem reaches (p : 1 ≤ i) (b : k ≤ i) :
    reachCap k (100*i) ≤ 200000*i^2 := by
  have t : 56*k+1 ≤ 57*i := by omega
  have l := Nat.mul_le_mul_right (33*(100*i)) t
  unfold reachCap
  nlinarith only [l,b,p]

set_option exponentiation.threshold 13000 in
theorem protects (p : 1 ≤ i) (b : k ≤ i) (u : g.m = k^8) :
    safety k g ≤ 4000*i^12801 := by
  have e : k ≤ i^12801 := b.trans (Nat.le_self_pow (by decide) i)
  have t : 1 ≤ i^12801 := p.trans (Nat.le_self_pow (by decide) i)
  have r : 38*k*(100*g.m^1600) = 3800*k^12801 := by
    rw [u,← pow_mul,show 12801 = 1+8*1600 by decide,pow_add,pow_one]
    rw [show 3800 = 38*100 by decide]; ac_rfl
  rw [safety,r]
  have l := Nat.pow_le_pow_left b 12801
  omega

structure Roomy (i : ℕ) : Prop where
  large : 2*16384+1 ≤ i
  thin : 324*i ≤ 2^i
  reach : 200000*i^2 ≤ 2^i
  safe : 4000*i^12801 ≤ 2^i
  log : 2^88 * Bands.span i ≤ i

theorem roomy : ∀ᶠ i in atTop, Roomy i := by
  filter_upwards [eventually_ge_atTop (2*16384+1),polynomial 324 1,polynomial 200000 2,
    polynomial 4000 12801,span_small (2^88)] with i a b d t r
  exact ⟨a,by simpa using b,d,t,r⟩

theorem operate (z : Roomy i) (p : 0 < c) (u : c ≤ 1)
    (v : Layout.Family s g a k N M) (h : 4 ≤ M) (b : (a:ℝ)^84 ≤ budget s c i) :
    Operating s c g a k N M i := by
  have t := (size_rate b).trans z.log
  have w : k ≤ i := v.width.le.trans ((Nat.pow_le_pow_right (by have := v.big; omega) (by decide : 48 ≤ 84)).trans t)
  have l : 1 ≤ i := le_trans (by decide) z.large
  refine ⟨v,h,z.large,v.seeds.le.trans t,(Nat.mul_le_mul_left _ w).trans z.thin,
    (reaches l w).trans z.reach,(protects l w v.count).trans z.safe,p,u,?_⟩
  rw [v.seeds,Nat.cast_pow]
  linarith only [b.trans (min_le_left (c * scale s i/64) _)]

def radial (i : ℕ) := 16384*2^i+1

theorem radius_edge (i : ℕ) (e : Edge) (h : e ∈ incident (arena (2^i))) :
    e.1 ∈ square (radial i) := by
  obtain ⟨x,m,u⟩ := incident_mem.mp h
  have t := square_iff.mp (area_bound _ m)
  rw [radial,square_iff]
  rcases u with rfl|rfl
  · omega
  rcases e with ⟨y,_|_⟩ <;> simp [tip,Toth.step] at t ⊢ <;> omega

theorem contained (t : x ∈ cell i) : x ∈ square (64*2^i) := by
  have h := cell_mem.mp t
  rw [square_iff]
  push_cast
  omega

theorem area_ok (h : 32769 * (2:ℝ)^i ≤ r) : ((arena (2^i)).card : ℝ) ≤ r^2 := by
  have l := Finset.card_le_card (area_bound (2^i))
  rw [square_card] at l
  apply (Nat.cast_le.mpr l).trans
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i)]) _

theorem radial_ok (p : 1 ≤ B) (h : 200000 * B * (2:ℝ)^i ≤ r) :
    ((arena (2^i)).card : ℝ) ≤ r^2 ∧ (2*(2*radial i:ℕ)+1 : ℝ)*(2*B) ≤ r := by
  have a := mul_le_mul_of_nonneg_right p (by positivity : (0:ℝ) ≤ 2^i)
  have t := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i))
    (zero_le_one.trans p)
  constructor
  · exact area_ok (by linarith only [h,a,t,p])
  unfold radial
  push_cast
  linarith only [h,t,p]

theorem polynomial_price (_r : 1 ≤ B) (p : 200000*B ≤ Bands.span i)
    (h : 2^88 ≤ a) (b : (a:ℝ)^84 ≤ budget s c i) :
    200000 * bid B a * (2:ℝ)^i ≤ priceBound 8 i := by
  have t : (a:ℝ)^53 ≤ Bands.span i := by
    have v : a^53 ≤ Bands.span i := by
      refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (2:ℕ)^88)
      have l := (Nat.mul_le_mul_right (a^53) h)
      rw [← pow_succ'] at l
      have j : 1 ≤ a := by omega
      exact l.trans ((Nat.pow_le_pow_right j (by decide : 54 ≤ 84)).trans (size_rate b))
    exact_mod_cast v
  rw [bid,priceBound,pow_add,mul_comm ((2:ℝ)^i),← exp_nat_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have g : 200000*B ≤ exp (Bands.span i) := by linarith only [p,add_one_le_exp (Bands.span i:ℝ)]
  refine (mul_le_mul_of_nonneg_right g (exp_pos _).le).trans ?_
  rw [← exp_add,← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
  push_cast
  have e := mul_le_mul_of_nonneg_right log_lb (Nat.cast_nonneg (α := ℝ) (Bands.span i))
  linarith only [e,t]

def Quote (s c : ℝ) (i : ℕ) :=
  ∃ a, Operating s c (patternGauge a) a (a^48) (a^2) 4 i ∧
    2*margin (multiplier c) a (patternGauge a) ≤ (reserve s i)^2 ∧
    200000 * bid (multiplier c) a * (2:ℝ)^i ≤ priceBound 8 i

theorem quotes (hs : 0 < s) (h : Dyadic.Growing s) (p : 0 < c) (u : c ≤ 1) :
    ∀ᶠ i in atTop, Quote s c i := by
  have r := multiplier_one p u
  obtain ⟨K,z⟩ := eventually_atTop.mp ((eventually_ge_atTop (2^88)).and
    ((family_eventually s hs 4).and (shrink r)))
  have e := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp span_top).eventually
    (eventually_ge_atTop (200000*multiplier c))
  filter_upwards [roomy,large_budget h p K,suppress h p,e] with i t f j q
  obtain ⟨a,l,b,d⟩ := grade f (le_trans (by decide) (z K le_rfl).1)
  obtain ⟨y,g,m⟩ := z a l
  exact ⟨a,operate t p u g le_rfl b,m.trans (j a d),polynomial_price r q y b⟩

theorem Quote.offer (hs : 0 < s) (q : Quote s c i) (f : Plentiful s c i)
    (x y : Site) (a : x ∈ cell i) (b : y ∈ cell i) (e : x ≠ y) :
    Offer s x y ((reserve s i)^2) (priceBound 8 i) := by
  obtain ⟨u,v,d,m⟩ := q
  have j := centered (by positivity) (contained a) (contained b) e
  have h : Compares s (arena (2^i)) x y _ _ := v.compare (f _ j.sub) j
  have t := bid_one (multiplier_one v.pos v.small) u
  obtain ⟨w,r⟩ := radial_ok t m
  exact h.offer t (j.inside j.left) (j.inside j.right) e hs d (radius_edge _) w r

theorem access (hs : 0 < s) (h : Dyadic.Growing s)
    (p : 0 < c) (u : c ≤ 1) (z : ∀ᶠ i in atTop, Dyadic.good s 6 w₀ i → Plentiful s c i) :
    Access s 6 w₀ 10 (reserve s) := by
  apply Offers.access (b := 8) _ (reserve_nn s) (by decide)
  filter_upwards [quotes hs h p u,z] with i q l
  exact fun g x a y b e => q.offer hs (l g) x y a b e

end Passage
end Tube
end Account
end Room
end Trace
end Toth
