module

public import Toth.LanePrice

/-! The station count converts the conductance ratio to a flux ratio. Constants are independent of the two widths. -/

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


def coefficient (K B : ℝ) (T : ℕ) :=
  2*K*(T*(B+1)+1)^2 * sizeFactor * (sizeFactor+16)

theorem coeff_nonneg (k : 0 ≤ K) (B : ℝ) (T : ℕ) : 0 ≤ coefficient K B T := by
  have := size_pos
  unfold coefficient
  positivity

theorem fare_upper {F J : ℝ} (k : 0 ≤ K) (z : 1 ≤ Z) (e : 0 ≤ F) (u : F ≤ Z)
    (j : 0 ≤ J) (g : J ≤ (T*(B+1)+1)*t) :
    fare K J F ≤ coefficient K B T * F * Z * t^2 := by
  have a := size_pos
  have i : sizeFactor*F + 16 ≤ (sizeFactor+16)*Z := by
    linarith [mul_le_mul_of_nonneg_left u a.le]
  have h := mul_le_mul (pow_le_pow_left₀ j g 2)
    (mul_le_mul_of_nonneg_left i (mul_nonneg a.le e))
    (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*K)).trans ?_
  unfold coefficient
  exact le_of_eq (by ring)

theorem scale_ratio (g : Growing s) (w : m+36 ≤ i) :
    scale s (i-36) ≤ (flux s (2^(i-36)) / flux s (2^m)) *
      ((2:ℝ)^(i-m-20)*scale s m) := by
  rw [scale_eq,scale_eq]
  have p := g.pos (2^m)
  have q := g.pos (2^(i-36))
  calc
    _ ≤ (2:ℝ)^(i-m-20+m)*flux s (2^(i-36)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) q.le
    _ = _ := by rw [pow_add];field_simp

theorem fare_simplify (g : Growing s) (w : m+36 ≤ i)
    (k : 0 ≤ K) (a : 0 < α) (p : 1 ≤ scale s (i-36))
    (z : 1 ≤ t) (t₀ : (l:ℝ) ≤ t) (f : (j:ℝ) ≤ B*t) :
    fare K (T*(j+l)+1:ℕ) (fastCount s (i-36) (T*l)) /
      (((2:ℕ)^(i-m-20):ℝ) * (α*scale s m/8*t^2)) ≤
        (8*coefficient K B T/α) * (flux s (2^(i-36)) / flux s (2^m)) *
          fastCount s (i-36) (T*l) := by
  let F := fastCount s (i-36) (T*l)
  have n : 0 ≤ F := mul_nonneg (by positivity) (fastFlux_nonneg ..)
  have r := g.scale_pos m
  have h : ((T*(j+l)+1:ℕ):ℝ) ≤ (T*(B+1)+1)*t := by
    push_cast
    linarith only [z,mul_le_mul_of_nonneg_left t₀ (Nat.cast_nonneg (α := ℝ) T),
      mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) T)]
  rw [div_le_iff₀ (by positivity)]
  refine (fare_upper k p n (fastCount_le ..) (by positivity) h).trans ?_
  have y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (scale_ratio g w)
    (mul_nonneg (coeff_nonneg k B T) n)) (sq_nonneg t)
  refine y.trans (le_of_eq ?_)
  have c := g.pos (2^m)
  push_cast
  unfold F
  field_simp

def remainder (s : ℝ) (i m : ℕ) (α : ℝ) := exp ((i:ℝ)-m-α/128*scale s m) + exp (-16*i)

theorem drift_bound (s : ℝ) (i m : ℕ) (p : 1 ≤ N) (α : ℝ) :
    (5*scale s i+8)*drift s N α i m ≤
      13*(slack s N+14)*record s i * remainder s i m α := by
  have r := record_pos s i
  have z : 0 ≤ slack s N := by unfold slack;positivity
  have k : 5*scale s i+8 ≤ 13*record s i := by
    linarith [le_record s i,one_record s i]
  have e : 0 ≤ drift s N α i m := by unfold drift;positivity
  have f : drift s N α i m ≤ (slack s N+14)*remainder s i m α := by
    unfold drift remainder
    linarith only [mul_nonneg z (exp_pos ((i:ℝ)-m-α/128*scale s m)).le,exp_pos (-16*(i:ℝ))]
  exact (mul_le_mul k f e (by positivity)).trans (le_of_eq (by ring))

def enoughCost (s K B N α : ℝ) (T : ℕ) :=
  max 1 (max (8*coefficient K B T/α) (13*(slack s N+14)))

theorem lane_simplify (g : Growing s) (w : m+36 ≤ i)
    (k : 0 ≤ K) (a : 0 < α) (p : 1 ≤ scale s (i-36)) (e : 1 ≤ N)
    (z : 1 ≤ t) (t₀ : (l:ℝ) ≤ t) (f : (j:ℝ) ≤ B*t)
    (x : ρ ≤ fare K (T*(j+l)+1:ℕ) (fastCount s (i-36) (T*l)) /
      (((2:ℕ)^(i-m-20):ℝ) * (α*scale s m/8*t^2)) + (5*scale s i+8)*drift s N α i m) :
    ρ ≤ enoughCost s K B N α T *
      ((flux s (2^(i-36)) / flux s (2^m)) * fastCount s (i-36) (T*l) +
        record s i * remainder s i m α) := by
  have y : 0 ≤ fastCount s (i-36) (T*l) := mul_nonneg (by positivity) (fastFlux_nonneg ..)
  have u := g.pos (2^(i-36))
  have d := g.pos (2^m)
  have c : 0 ≤ remainder s i m α := by unfold remainder;positivity
  have r := record_pos s i
  refine x.trans ((add_le_add (fare_simplify (T := T) g w k a p z t₀ f)
    (drift_bound s i m e α)).trans ?_)
  rw [mul_assoc (8*_/α),mul_assoc (13*_),mul_add (enoughCost ..)]
  unfold enoughCost
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))

end Sprint
end Tube
end Account
end Room
end Trace
end Toth
