module

public import Toth.Ribbon
public import Toth.Dyadic

/-! A fixed number of joins uses a fixed positive fraction of the scale, even if the fraction is very small. -/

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

namespace Fan

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {n : ℕ} {P Q : Route}

  {r a b : Point} {U W : Set Site} {V : Point → ℕ → Set Site}
  {i j k l m h : ℕ}

  {y v t : ℤ} {w N : ℕ} {u : Site}

variable {R : ℕ} {K d x z : ℝ}

variable {L : ℕ}

open Filter Toth.Dyadic Real

variable {b₀ u₀ v₀ H : ℕ}

theorem ready (g : Growing s) (a : 0 < K) (b : 0 ≤ d) (v : 0 < x) :
    ∀ᶠ i in atTop, Enough K d x (scale s i) := by
  filter_upwards [g.top.eventually (eventually_ge_atTop 1),
    g.top.eventually (eventually_ge_atTop (512/x)),
    g.top.eventually (eventually_ge_atTop (1024*K*(d+8)/(x*x)))] with i y l m
  exact ⟨a,b,v,y,(div_le_iff₀' v).mp l,(div_le_iff₀' (by positivity)).mp m⟩

theorem iterate_pos (a : 0 < K) (b : 0 ≤ d) (v : 0 < x) (j : ℕ) :
    0 < (gain K d)^[j] x := by
  induction j with
  | zero => exact v
  | succ j ih => rw [Function.iterate_succ_apply'];exact gain_pos a b ih

theorem enough_joins (g : Growing s) (a : 0 < K) (b : 0 ≤ d) (v : 0 < x) (L : ℕ) :
    ∀ᶠ i in atTop, ∀ j < L, Enough K d ((gain K d)^[j] x) (scale s i) := by
  induction L with
  | zero => simp
  | succ j ih =>
    filter_upwards [ih,ready g a b (iterate_pos a b v j)] with i y l
    intro k h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with e|rfl
    · exact y k e
    exact l

def distortion (u : ℕ) := exp (1000000*(u+1:ℝ))

def Wide (u b : ℕ) := 2 * Grid.factor 64 * distortion u ≤ ((2^b:ℕ):ℝ)

theorem has_width (u : ℕ) : ∃ b, Wide u b := by
  obtain ⟨b,l⟩ := pow_unbounded_of_one_lt (2 * Grid.factor 64 * distortion u)
    (by norm_num : (1:ℝ) < 2)
  exact ⟨b,by simpa [Wide] using l.le⟩

theorem ratio (g : Growing s) (r : steady s u₀ i) (l : 6 ≤ u₀) (t : Wide u₀ b₀) :
    2 * Grid.factor 64 * flux s (2^(i-6)) ≤ (↑(2^b₀:ℕ)) * flux s (2^i) := by
  have k := g.compare r (m := 2^(i-6)) (n := 2^i)
    (pow_le_pow_right₀ (by decide) (by omega)) (pow_le_pow_right₀ (by decide) (by omega))
  have y := mul_le_mul_of_nonneg_left k
    (show 0 ≤ 2 * Grid.factor 64 by unfold Grid.factor;positivity)
  rw [← mul_assoc] at y
  exact y.trans (mul_le_mul_of_nonneg_right t (flux_nonneg ..))

theorem charge_scale (g : Growing s) (r : steady s u₀ i) (l : k ≤ u₀) (h : ℕ) :
    Grid.factor h * conductance s (2^(i-k)) ≤ Grid.factor h * distortion u₀ * scale s i := by
  have k₀ := g.compare r (m := 2^(i-k)) (n := 2^i)
    (pow_le_pow_right₀ (by decide) (by omega)) (pow_le_pow_right₀ (by decide) (by omega))
  have a : (↑(2^(i-k):ℕ):ℝ) ≤ ↑(2^i:ℕ) :=
    Nat.cast_le.mpr (pow_le_pow_right₀ (by decide) (by omega))
  have b := mul_le_mul a k₀ (flux_nonneg ..) (by positivity)
  rw [scale,conductance,conductance]
  apply (mul_le_mul_of_nonneg_left b (show 0 ≤ Grid.factor h by unfold Grid.factor;positivity)).trans
  exact le_of_eq (by unfold distortion;ring)

def budget (u v N L : ℕ) := Grid.factor 64 * distortion u + Grid.factor (64*N+2*L) * distortion v

theorem amounts (g : Growing s) (r : good s u₀ v₀ i) (l : 6 ≤ u₀) (a : b₀+6 ≤ v₀) (N L : ℕ) :
    Grid.factor 64 * conductance s (2^(i-6)) ≤ budget u₀ v₀ N L * scale s i ∧
    Grid.factor (64*N+2*L) * conductance s (2^(i-(b₀+6))) ≤ budget u₀ v₀ N L * scale s i := by
  refine ⟨(charge_scale g r.1 l _).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right ?_) (g.scale_pos _).le),(charge_scale g r.2 a _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ?_) (g.scale_pos _).le)⟩ <;>
    unfold Grid.factor distortion <;> positivity


def Premiums (s : ℝ) (b L : ℕ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
    Hinge s (2^(i-6)) (2^(i-(b+6))) K ∧ Chain s (2^(i-6)) (2^(i-(b+6))) L K

def Long (s : ℝ) (u v H : ℕ) :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, good s u v i →
    a * scale s i ≤ vertical s (2^i) (H*2^i)

theorem fixed_length (g : Growing s) (l : 6 ≤ u₀) (a : b₀+6 ≤ v₀)
    (t : Wide u₀ b₀) (h : 0 < H) (f : Premiums s b₀ (64*2^b₀*H)) :
    Long s u₀ v₀ H := by
  let N := 2^b₀
  let L := 64*N*H
  let d := budget u₀ v₀ N L
  have hN : 0 < N := by unfold N;positivity
  have hd : 0 ≤ d := by unfold d budget Grid.factor distortion;positivity
  have e : 0 < seed N := by unfold seed;positivity
  obtain ⟨K,hK,y⟩ := f
  let x := gain K d (seed N)
  let X := gain K d x
  have p : 0 < x := gain_pos hK hd e
  have q : 0 < X := gain_pos hK hd p
  refine ⟨(gain K d)^[L] X,iterate_pos hK hd q L,?_⟩
  filter_upwards [y,eventually_ge_atTop (b₀+6),ready g hK hd e,ready g hK hd p,
    enough_joins g hK hd q L] with i k j j₁ j₂ j₃
  intro r
  let n := 2^(i-6)
  let w := 2^(i-(b₀+6))
  have wh : 0 < w := by unfold w;positivity
  have nh : 0 < n := by unfold n;positivity
  have u : w*N = n := by
    unfold w N n
    rw [← pow_add,show i-(b₀+6)+b₀ = i-6 by omega]
  have o : 64*n = 2^i := by
    unfold n
    rw [show 64 = (2:ℕ)^6 by decide,← pow_add,show 6+(i-6) = i by omega]
  have e' := ratio g r.1 l t
  obtain ⟨b,c⟩ := amounts g r l a N L
  have start : X * scale s i ≤ short s n w := by
    have v := initial (n := n) (w := w) (d := d) k.1 nh wh hN u
    rw [o] at v
    exact v e' j₁ j₂ b
  have m := (run k.2 wh u j₃ c start (g.scale_pos i).le L le_rfl).1
  have y₀ : H*2^i ≤ w*L := by unfold L;rw [← o,← u];exact le_of_eq (by ring)
  have y₁ := m.trans (crossing_le s (by positivity) y₀ wh n)
  rwa [o] at y₁


end Fan
end Tube
end Account
end Room
end Trace
end Toth
