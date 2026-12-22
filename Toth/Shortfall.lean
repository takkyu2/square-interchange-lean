module

public import Toth.VisiblePrice

/-! Control the exceptional inputs on an entire dyadic court; the width ratio enters only through the window count. -/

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


theorem pow_exp (i : ℕ) : (2:ℝ)^i ≤ exp i := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) i
  rwa [← exp_nat_mul,mul_one] at h

theorem half_exp (i : ℕ) : (1/2:ℝ)^(128*i) ≤ exp (-64*i) := by
  have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) i)]

theorem court_vol (i : ℕ) (v : Choice) : ((court v (2^i)).card:ℝ) ≤ 49*exp (2*i) := by
  have sub : court v (2^i) ⊆ square (3*2^i) := Finset.filter_subset ..
  have h := Finset.card_le_card sub
  rw [square_card] at h
  apply (Nat.cast_le.mpr h).trans
  push_cast
  rw [show (2:ℝ)*i=i+i by ring,exp_add,← sq]
  calc
    _ ≤ (7 * exp i)^2 := pow_le_pow_left₀ (by positivity)
      (by linarith [pow_exp i,one_le_exp (by positivity : 0 ≤ (i:ℝ))]) _
    _ = _ := by ring

theorem active_length (A : ℝ) :
    ∀ᶠ i : ℕ in atTop, ∀ j : ℕ, (2:ℝ)^i ≤ (j:ℝ)^2 → A * i ≤ j := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).const_mul (A^2)
  rw [mul_zero] at t
  filter_upwards [t.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1))] with i f j h
  have g : (A*i)^2 ≤ (2:ℝ)^i := by
    rw [mul_pow]
    exact ((div_le_iff₀ (by positivity : (0:ℝ) < 2^i)).mp
      (by rwa [← mul_div_assoc] at f : A^2*(i:ℝ)^2 / 2^i ≤ 1)).trans (by simp)
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem clocks_small (s : ℝ) :
    ∀ᶠ i : ℕ in atTop, ∀ m : ℕ, i ≤ 2*m → pieces s * (128*i) ≤ 2^m := by
  filter_upwards [active_length ((pieces s:ℝ)*128)] with i e m h
  have v : (2:ℝ)^i ≤ ((↑((2:ℕ)^m)):ℝ)^2 := by
    push_cast
    rw [← pow_mul,Nat.mul_comm]
    exact pow_le_pow_right₀ (by norm_num) h
  rw [← Nat.mul_assoc]
  exact_mod_cast e _ v

def slack (s N : ℝ) := 2+49*(N+pieces s)

theorem shortfall (hs : 0 < s) (p : 1 ≤ N)
    (a : ∀ B : ℝ, 0 ≤ B → ∀ D : Finset Site,
      (law s).real {ω | ¬Pace.Temperate s N B D ω} ≤ N * D.card * exp (-B))
    (w : (law s).real Sᶜ ≤ exp (-32*i)) (d : 64*(i:ℝ) ≤ l) (v : Choice) :
    (law s).real (Sᶜ ∪ ({ω | ¬Pace.Temperate s N l (court v (2^i)) ω} ∪
      {ω | ¬Calm s (court v (2^i)) (128*i) ω})) ≤ (slack s N * exp (-16*i))^2 := by
  let D := court v (2^i)
  have y (x b : ℝ) (h : 0 ≤ x) (k : b ≤ exp (-64*i)) :
      x * D.card * b ≤ 49*x*exp (-32*i) := calc
    _ ≤ x*(49*exp (2*i))*exp (-64*i) :=
      mul_le_mul_of_nonneg_left k (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (court_vol _ _) h) (exp_pos _).le)
    _ = 49*x*exp (2*i+ -64*i) := by rw [exp_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) i]))
      (by positivity)
  have u := (a l (by positivity) D).trans
    (y _ _ (zero_le_one.trans p) (exp_le_exp.mpr (by linarith)))
  have z := (calm_prob s hs D (128*i)).trans
    (y _ _ (Nat.cast_nonneg _) (half_exp _))
  refine (measureReal_union_le ..).trans ((add_le_add w
    ((measureReal_union_le ..).trans (add_le_add u z))).trans ?_)
  rw [mul_pow, sq (exp _),← exp_add,show -16*(i:ℝ) + -16*i = -32*i by ring]
  have g : 1 ≤ slack s N := by unfold slack;linarith [Nat.cast_nonneg (α := ℝ) (pieces s)]
  have f := pow_le_pow_right₀ g (by decide : 1 ≤ (2:ℕ))
  apply le_trans _ (mul_le_mul_of_nonneg_right f (exp_pos _).le)
  unfold slack
  linarith [exp_pos (-32*(i:ℝ))]

theorem staff_loss (w : (law s).real S ≤
    196 * ((2:ℕ)^(i-m):ℝ)^2 * exp (-(α*Z)/64)) (o : m ≤ i) :
    (law s).real S ≤ (14 * exp ((i:ℝ)-m-α/128*Z))^2 := by
  apply w.trans
  push_cast
  have t := pow_exp (i-m)
  rw [Nat.cast_sub o] at t
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t 2) (by norm_num))
    (exp_pos _).le).trans ?_
  rw [mul_pow,sq (exp _),sq (exp _),mul_assoc,← exp_add,← exp_add,← exp_add]
  exact le_of_eq (by norm_num;ring_nf)

end Sprint
end Tube
end Account
end Room
end Trace
end Toth
