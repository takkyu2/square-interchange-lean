module

public import Toth.FluxRatio

/-! AI3 for all eight lanes and the fourth-power rapidity estimate, conditional on the local clock comparisons. -/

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

namespace Sprint

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {U W C H : Set Site}
    {c : Site → I} {p q z u : Point} {x y a b : Site} {l m n j k i r h : ℕ}
    {P Q F G : Route} {d : Dir} {v : Choice}


open Course.Bars.Post Toth.Dyadic Filter Real Transit
variable {N K Z t α ρ δ B : ℝ} {T R u₀ v₀ : ℕ} {S : Set Sample}


def FastPrices (s : ℝ) :=
  ∀ R : ℕ, 1 ≤ R → ∀ B : ℝ, 0 < B → ∃ (T : ℕ) (K : ℝ), 1 ≤ T ∧ 0 ≤ K ∧
    ∀ᶠ i : ℕ in atTop, ∀ m l : ℕ, i ≤ 2*m → m+36 ≤ i →
      (2:ℝ)^i ≤ (l:ℝ)^2 → (l:ℝ) ≤ Transit.time s m → ∀ v, ∃ S,
        (law s).real Sᶜ ≤ exp (-32*i) ∧
        Supported s (court v (2^i)) (2^m) (2^(i-36)) l ⌊B * epoch s m⌋₊ R T K S

theorem time_epoch (g : Growing s) (i : ℕ) : Transit.time s i ≤ epoch s i := by
  unfold Transit.time epoch
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) (g.scale_pos i) (le_record s i)

theorem staff_epoch (hs : 0 < s) (g : Growing s) (t : 2 ≤ epoch s m)
    (a : 0 < α) (b : 0 < B) (w : 16*B ≤ α*exp (-2*B)*scale s m)
    (h : ∀ X Y, Windows (2^m) X Y → α / scale s m ≤
      (law s).real (connection s (arena (2^m)) ⌊B * epoch s m⌋₊ X Y)) (i : ℕ) :
    (law s).real (staffed s (2^m) (2^(i-m)) ⌊B * epoch s m⌋₊ (epoch s m)
      (α*exp (-2*B)*scale s m))ᶜ ≤
      196*((2:ℕ)^(i-m):ℝ)^2 * exp (-(α*exp (-2*B)*scale s m)/64) := by
  have r := g.scale_pos m
  have d : scale s m * epoch s m = ((↑((2:ℕ)^m)):ℝ)^2 := by
    unfold epoch
    push_cast
    field_simp
  have o := staff_bound hs t a.le r (Nat.floor_le (by positivity : 0 ≤ B * epoch s m))
    w d (by positivity : 0 < (2:ℕ)^(i-m)) h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using o

theorem all_lanes (s : ℝ) (a : 1 ≤ i) (b : ∀ v, (∫ ω, lane s v (2^i) l ω ∂law s) ≤ B) :
    fastCount s i l ≤ 8*B := by
  have n : 2 ≤ (2:ℕ)^i := Nat.one_lt_pow (by omega) (by decide)
  have h := (lane_lower s n l).trans (Finset.sum_le_sum (s := Finset.univ) (fun v _ => b v))
  have t : (Finset.univ : Finset Choice).card = 8 := by decide
  rw [Finset.sum_const,t,nsmul_eq_mul] at h
  simpa only [fastCount,Nat.cast_pow,Nat.cast_ofNat] using h

def TotalPrices (s : ℝ) :=
  ∀ R : ℕ, 1 ≤ R → ∀ B : ℝ, 0 < B → ∃ (T : ℕ) (K : ℝ), 1 ≤ T ∧ 0 ≤ K ∧
    ∀ᶠ i : ℕ in atTop, ∀ m l : ℕ, i ≤ 2*m → m+36 ≤ i →
      (2:ℝ)^i ≤ (l:ℝ)^2 → (l:ℝ) ≤ Transit.time s m → ∀ v, ∃ S,
        (law s).real Sᶜ ≤ exp (-32*i) ∧
        Totals s (court v (2^i)) (2^m) (2^(i-36)) l ⌊B * epoch s m⌋₊ R T K S

theorem TotalPrices.bridge (f : TotalPrices s) (hs : 0 < s) (g : Growing s)
    (p : Internal s u₀ v₀) : Bridge s u₀ v₀ (fastCount s) := by
  obtain ⟨α,B,a,b,p⟩ := p
  let ρ := α*exp (-2*B)
  have u : 0 < ρ := by unfold ρ;positivity
  obtain ⟨N,z,h⟩ := Pace.simultaneous s hs
  let R := ⌈8*N⌉₊
  have r : 8*N ≤ R := Nat.le_ceil _
  have t : 1 ≤ R := by exact_mod_cast (show (1:ℝ) ≤ R by linarith)
  obtain ⟨T,K,l₀,k₀,m₀⟩ := f R t B b
  let C := enoughCost s K B N ρ T
  have c : 1 ≤ C := le_max_left _ _
  refine ⟨36,T,by decide,l₀,8*C,ρ/128,by linarith,by positivity,?_⟩
  have y := g.top.eventually (eventually_ge_atTop (16*B/ρ))
  have e : ∀ᶠ m in atTop, 2 ≤ epoch s m :=
    (time_tendsto s).eventually (eventually_ge_atTop 2) |>.mono
      fun i t => t.trans (time_epoch g i)
  obtain ⟨j₀,H⟩ := eventually_atTop.mp (p.and (y.and e))
  obtain ⟨q₀,J⟩ := eventually_atTop.mp (g.top.eventually (eventually_ge_atTop 1))
  filter_upwards [eventually_ge_atTop (2*j₀),eventually_ge_atTop (q₀+36),m₀,
    clocks_small s,active_length 64] with i h₁ j₁ k d x
  intro m l i₀ w y h₂ h₃
  have t' : 0 < l := by
    by_contra! r'
    obtain rfl := Nat.eq_zero_of_le_zero r'
    simp at h₂
    exact (by positivity : 0 < (2:ℝ)^i).not_ge h₂
  obtain ⟨o,h₀,g₀⟩ := H m (by omega)
  have v := staff_epoch hs g g₀ a b ((div_le_iff₀' u).mp h₀) (o y) i
  have j := J (i-36) (by omega)
  let F := (flux s (2^(i-36)) / flux s (2^m)) * fastCount s (i-36) (T*l) +
        record s i * remainder s i m ρ
  have lanes (v₁ : Choice) : (∫ ω, lane s v₁ (2^i) l ω ∂law s) ≤ C * F := by
    obtain ⟨S,A,t₀⟩ := k m l i₀ w h₂ h₃ v₁
    have l' := h₃.trans (time_epoch g m)
    have y₁ : 1 ≤ epoch s m := one_le_two.trans g₀
    have o₀ := lane_from_total hs g z h u k₀ (zero_lt_one.trans_le y₁) r w t' (x _ h₂) l'
      (d _ i₀) v t₀ A
    exact lane_simplify g w k₀ u j z y₁ l'
      (Nat.floor_le (by positivity : 0 ≤ B*epoch s m)) o₀
  apply (all_lanes s (by omega) lanes).trans
  unfold F remainder
  exact le_of_eq (by ring)

theorem FastPrices.totals (f : FastPrices s) : TotalPrices s := by
  intro R t B b
  obtain ⟨T,K,e,z,h⟩ := f R t B b
  refine ⟨T,K,e,z,?_⟩
  filter_upwards [h] with i y
  intro m l a d p q v
  obtain ⟨S,w,u⟩ := y m l a d p q v
  exact ⟨S,w,u.totals⟩

theorem FastPrices.bridge (f : FastPrices s) (hs : 0 < s) (g : Growing s)
    (p : Internal s u₀ v₀) : Bridge s u₀ v₀ (fastCount s) :=
  f.totals.bridge hs g p

end Sprint
end Tube
end Account
end Room
end Trace
end Toth
