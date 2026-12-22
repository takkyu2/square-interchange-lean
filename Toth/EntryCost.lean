module

public import Toth.Admission

/-! Lower probability of admissible inputs, including the simultaneous length cutoff on auxiliary paths. -/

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

namespace Course

namespace Bars

namespace Post

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}



variable {X Y z z' : Site} {u v : Point} {F G R₀ : Route}
  {V V' : Finset Point → I → Bool} {S : Set Sample} {J : Finset Edge} {K : ℝ≥0∞}
  {B M δ Z α ε : ℝ}

open Ear Seal


open Real Divider Pace
variable {N B₀ : ℝ}

def volumeFactor : ℝ := 32769^2

theorem volume_bound (g : 0 < n) : ((arena n).card:ℝ) ≤ volumeFactor * n^2 := by
  have t := Finset.card_le_card (area_bound n)
  rw [square_card] at t
  apply (Nat.cast_le.mpr t).trans
  push_cast
  rw [volumeFactor,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by
    have e : (1:ℝ) ≤ n := by exact_mod_cast g
    linarith) _

theorem temp_rare (p : 1 ≤ N) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, N * (arena n).card * exp (-(n:ℝ)) ≤ ε := by
  have a := tendsto_pow_const_mul_const_pow_of_lt_one 2 (exp_pos (-1)).le
    (exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))
  have t := a.const_mul (N * volumeFactor)
  rw [mul_zero] at t
  filter_upwards [eventually_gt_atTop 0,t.eventually (ge_mem_nhds e)] with n g v
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (volume_bound g)
    (zero_le_one.trans p)) (exp_pos _).le).trans ?_
  simpa [← exp_nat_mul,mul_assoc] using v

theorem runner_count (s : ℝ) (n : ℕ) (a : (8:ℝ)*h ≤ Tally.avg (law s) (runners s n)) :
    (law s).real {ω | ¬2*h ≤ (runners s n ω).card} ≤ exp (-(4*h:ℝ)/64) := by
  have t : Tally.Regular (law s) (runners s n) := observed ..
  refine (measureReal_mono ?_).trans ((t.focus.lower a).trans (exp_le_exp.mpr ?_))
  · intro ω w
    have q : (runners s n ω).card ≤ 2*h := le_of_not_ge w
    have b := Nat.cast_le (α := ℝ) |>.mpr q
    change ((runners s n ω).card:ℝ) ≤ 8*h/4
    push_cast at b
    linarith
  linarith [Nat.cast_nonneg (α := ℝ) h]

theorem event_lower (a : theta s^2/2 ≤ (law s).real (live s X Y))
    (w : (law s).real {ω | ¬Temperate s N n (arena n) ω} ≤ ε)
    (x : (law s).real {ω | B₀ ≤ loadAt s (arena n) X ω} ≤ ε)
    (y : (law s).real {ω | B₀ ≤ loadAt s (arena n) Y ω} ≤ ε)
    (r : (8:ℝ)*h ≤ Tally.avg (law s) (runners s n))
    (d : exp (-(4*h:ℝ)/64) ≤ ε) :
    theta s^2/2 ≤ (law s).real (event s n X Y N B₀ h) + 4*ε := by
  let U := {ω | ¬Temperate s N n (arena n) ω}
  let A := {ω | B₀ ≤ loadAt s (arena n) X ω}
  let B := {ω | B₀ ≤ loadAt s (arena n) Y ω}
  let R := {ω | ¬2*h ≤ (runners s n ω).card}
  have j : live s X Y ⊆ event s n X Y N B₀ h ∪ ((U ∪ A) ∪ (B ∪ R)) := by
    intro ω l
    apply or_iff_not_imp_right.mpr
    intro o
    exact ⟨l,not_not.mp (fun k => o (.inl (.inl k))),le_of_not_ge (fun k => o (.inl (.inr k))),
      le_of_not_ge (fun k => o (.inr (.inl k))),not_not.mp (fun k => o (.inr (.inr k)))⟩
  refine (a.trans (measureReal_mono j)).trans ((measureReal_union_le ..).trans
    (add_le_add le_rfl ?_))
  have e := (measureReal_union_le (μ := law s) (U ∪ A) (B ∪ R)).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add w x))
      ((measureReal_union_le ..).trans (add_le_add y ((runner_count s n r).trans d))))
  exact e.trans (by linarith)

def connection (s : ℝ) (D : Finset Site) (N : ℕ) (X Y : Site) :=
  {ω | Marks.Arms.connects (plane s ω) D N X Y}

theorem connection_lower (w : Policy s n X Y k M ε) (hs : 0 < s) (g : 0 < n)
    (a : Windows n X Y) (m : 1 ≤ M) (e : 0 ≤ ε) (f : Grid.factor 16384 ≤ M)
    (z : M ≤ conductance s n) (t : exp (-(right M (conductance s n):ℝ)/64) ≤ ε)
    (p : 1 ≤ N) (t' : 0 < B₀) (l : ((arena n).card:ℝ) ≤ B₀ * left M (conductance s n))
    (b : N*(B₀+3+n) ≤ j)
    (u : theta s^2/2 ≤ (law s).real (event s n X Y N B₀ (left M (conductance s n))) + 4*ε)
    (r : error M ε + 4*ε ≤ theta s^2/4) (o : 3*j*k ≤ i) :
    theta s^2/4 / (1 + Seal.cost M^2) / conductance s n ≤
      (law s).real (connection s (arena n) i X Y) := by
  have c := w.compare g a m e f z t j
  have d := event_upper hs a g w.fine p t' l b
  have h : 1 ≤ conductance s n := m.trans z
  have sub : (law s).real (reachedAt s n w.c X Y j) ≤
      (law s).real (connection s (arena n) i X Y) := by
    apply real_mono_ae
    filter_upwards [ae_regular s hs] with ω hw
    rintro ⟨P,q,y,b⟩
    exact q.connects y (a.inside g).2 (a.ne g) hw w.cap ((Nat.mul_le_mul_right k b).trans o)
  rw [div_le_iff₀ (zero_lt_one.trans_le h),div_le_iff₀ (by positivity)]
  have j' : (law s).real (reachedAt s n w.c X Y j) ≤
      (law s).real (connection s (arena n) i X Y) * conductance s n :=
    sub.trans (le_mul_of_one_le_right measureReal_nonneg h)
  linarith only [c,d,u,r,j',mul_le_mul_of_nonneg_left sub
    (show 0 ≤ Seal.cost M^2 * conductance s n by positivity)]

end Post
end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
