module

public import Toth.SurveySteps

/-! Fixed exchange costs with arbitrarily small error and a common survey for both steps. -/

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

variable {d z : ℝ}

def surveyLaw (s : ℝ) (L : Lattice k D) (g : Garden.Gauge) (τ : Survey L) :=
  Billing.weighted s (selection L (Layout.extend τ) s g)

theorem survey_sum (s : ℝ) (L : Lattice k D) (g : Garden.Gauge) :
    Measure.sum (surveyLaw s L g) = law s := sum_law L s k g.h


def excluded (s : ℝ) (L : Lattice k D) (g : Garden.Gauge) (m : ℕ) (τ : Survey L) :=
  (withinCap L (Layout.extend τ) g s m)ᶜ

theorem within_meas : MeasurableSet (withinCap L σ g s m) := by
  refine (MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun c =>
      MeasurableSet.iUnion fun j => ?_).compl
  exact energy_meas (Finset.mem_filter.mp j).2.1

theorem excluded_cost (L : Lattice k D) (v : Layout.Family s g a k N M)
    (e : 2*h+1 ≤ i) (u : g.b ≤ 100*i) (d : D ⊆ square (h*2^i)) :
    total (surveyLaw s L g) (excluded s L g (100*i)) ≤ expFee (-64*(i:ℝ)) := by
  have r := total_const (survey_sum s L g) univ
  have t : granted L g s (100*i) univ +
      total (surveyLaw s L g) (excluded s L g (100*i)) = 1 := by
    rw [← measure_univ (μ := law s),← r]
    rw [granted,Measure.sum_apply _ MeasurableSet.univ,total,total,← tsum_add]
    apply tsum_congr
    intro τ
    rw [Measure.restrict_apply_univ]
    exact measure_add_measure_compl within_meas
  have a := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans t.le)
  have b := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans t.le)
  have j := congrArg ENNReal.toReal t
  rw [ENNReal.toReal_add a b,ENNReal.toReal_one] at j
  rw [expFee,ENNReal.le_ofReal_iff_toReal_le b (exp_pos _).le]
  have w := grant_bound L v e u d
  unfold Measure.real at w
  linarith only [w,j]

def charge (a : ℕ) := exp ((a:ℝ)^53)

def tolerance (g : Garden.Gauge) := 2 * exp (-(g.b:ℝ))

theorem one_charge (a : ℕ) : 1 ≤ charge a := one_le_exp (by positivity)

theorem tolerance_pos (g : Garden.Gauge) : 0 < tolerance g := by unfold tolerance;positivity

theorem polynomial_loss (h : 1 ≤ c) (e : 0 ≤ ε) : loss c ε + 4*ε ≤ 32*c^4*ε := by
  have a : c^0 ≤ c^4 := pow_le_pow_right₀ h (by decide)
  have b := pow_le_pow_right₀ h (by decide : 1 ≤ (4:ℕ))
  have d := pow_le_pow_right₀ h (by decide : 2 ≤ (4:ℕ))
  have f := pow_le_pow_right₀ h (by decide : 3 ≤ (4:ℕ))
  unfold loss fee
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ e
  linarith only [a,b,d,f,show 0 ≤ c^4 from by positivity]

theorem loss_decay (v : Layout.Family s g a k N M) :
    loss (charge a) (tolerance g) + 4 * tolerance g ≤ 64 * exp (-(a:ℝ)) := by
  have p := v.basic
  refine (polynomial_loss (one_charge _) (tolerance_pos g).le).trans ?_
  rw [charge,tolerance,← exp_nat_mul, v.seeds,Nat.cast_pow]
  rw [show ∀ x y : ℝ, 32*x*(2*y)=64*(x*y) by intros;ring,← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  have l := (((p.tiny (x := 4) (by norm_num) (by norm_num)).mul
    (p.power 53)).add p.M).up (by decide : max (1+53) 1+1 ≤ 84)
  norm_num
  linarith only [l]

theorem choose_rates (s : ℝ) (hs : 0 < s) (M : ℕ) (d : ℝ) (t : 0 < δ) :
    ∃ a, let g := patternGauge a
         Layout.Family s g a (a^48) (a^2) M ∧ d ≤ charge a ∧
         loss (charge a) (tolerance g) + 4*tolerance g ≤ δ := by
  obtain ⟨a,v,h,b⟩ := ((family_eventually s hs M).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((eventually_ge_atTop d).and (eventually_ge_atTop (64/δ))))).exists
  refine ⟨a,v,h.trans ?_,(loss_decay v).trans ?_⟩
  · unfold charge
    linarith [v.basic.large (by decide : 1 ≤ 53),add_one_le_exp ((a:ℝ)^53)]
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm,← div_le_iff₀ t]
  linarith [add_one_le_exp (a:ℝ)]

def traffic (s : ℝ) (D : Finset Site) (n : ℕ) :=
  Dial.farCount s D (incident D) n univ

structure Setup (s : ℝ) (g : Garden.Gauge) (a k N i : ℕ) : Prop where
  rates : Layout.Family s g a k N 4
  factor : Grid.factor 16384 ≤ charge a
  large : 2*16384+1 ≤ i
  start : g.b ≤ i
  thick : 324*k ≤ 2^i
  reach : reachCap k (100*i) ≤ 2^i
  mean : charge a ≤ scale s i
  tail : 64 * exp (-(charge a*scale s i)/16) ≤ tolerance g
  few : exp (-(4*Seal.left (charge a) (scale s i):ℝ)/64) ≤ exp (-(g.b:ℝ))

theorem arranged (u : Dyadic.Growing s) (v : Layout.Family s g a k N 4)
    (b : Grid.factor 16384 ≤ charge a) : ∀ᶠ i : ℕ in atTop, Setup s g a k N i := by
  have p := one_charge a
  have r := tolerance_pos g
  filter_upwards [eventually_ge_atTop (2*16384+1),eventually_ge_atTop g.b,
    eventually_ge_atTop (324*k),thin_enough k 1,u.top.eventually (eventually_ge_atTop (charge a)),
    u.top.eventually (eventually_ge_atTop (16*(64/tolerance g))),
    u.top.eventually (eventually_ge_atTop (charge a*(16*g.b)))] with i l j z h m e f
  refine ⟨v,b,l,j,z.trans Nat.lt_two_pow_self.le,by simpa using h,m,?_,?_⟩
  · rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm,← div_le_iff₀ r]
    have x := le_mul_of_one_le_left (u.scale_pos i).le p
    linarith only [x,e,add_one_le_exp (charge a * scale s i/16)]
  rw [exp_le_exp]
  have t := f.trans (Seal.left_bounds p m).2.1
  have j := le_of_mul_le_mul_left t (zero_lt_one.trans_le p)
  linarith

namespace Setup

theorem room (w : Setup s g a k N i) : 56*k ≤ 2^i := by have := w.thick;omega

theorem loss_bound (w : Setup s g a k N i) (L : Lattice k D) (d : D ⊆ square (16384*2^i)) :
    total (surveyLaw s L g) (excluded s L g (100*i)) ≤ expFee (-(g.b:ℝ)) :=
  (excluded_cost L w.rates w.large (w.start.trans (by omega)) d).trans
    (expFee_mono (by have t : (g.b:ℝ) ≤ i := Nat.cast_le.mpr w.start;linarith))

theorem traffic_bound (w : Setup s g a k N i) (d : D ⊆ square (16384*2^i)) :
    (∫ ω, traffic s D (2^i) ω ∂law s) ≤ charge a * scale s i :=
  (Dial.far_mean s (incident D) (show (D : Set Site) ⊆ (square (16384*2^i) : Set Site)
    from d) (by positivity : 0 < (2:ℕ)^i)).trans
    (mul_le_mul_of_nonneg_right w.factor (Transit.scale_nonneg ..))

theorem grid (w : Setup s g a k N i) (j : WideBox (2^i/324) D) : Nonempty (Lattice k D) := by
  obtain ⟨x,y,h,l,t⟩ := j
  have h₁ := w.thick
  have e : WideBox k D := ⟨x,y,by omega,by omega,t⟩
  exact e.grid (Nat.zero_lt_of_lt (w.rates.basic.nat.trans_le w.rates.a_k))

end Setup

theorem Setup.compare (w : Setup s g a k N i) (d : D ⊆ square (16384*2^i))
    {A F H : Survey L → Set Sample}
    (p : Step (surveyLaw s L g) A F (Seal.left (charge a) (scale s i))
      (traffic s D (2^i)) (charge a) (tolerance g) (charge a * scale s i))
    (q : Step (surveyLaw s L g) F H 1 (traffic s D (2^i)) (charge a) (tolerance g) 1) :
    (total (surveyLaw s L g) A).toReal ≤ loss (charge a) (tolerance g) +
      fee (charge a) ^ 2 * scale s i * (total (surveyLaw s L g) H).toReal := by
  obtain ⟨j,h,_⟩ := Seal.left_bounds (one_charge _) w.mean
  exact two_steps p q (survey_sum ..) (far_concentrated ..) (w.traffic_bound d) w.tail
    (one_charge _) (Transit.scale_nonneg ..) j h

theorem Setup.bad (w : Setup s g a k N i) (L : Lattice k D) (d : D ⊆ square (16384*2^i))
    {T : Set Sample} (u : (law s).real T ≤ exp (-(g.b:ℝ))) :
    total (surveyLaw s L g) (fun j => excluded s L g (100*i) j ∪ T) ≤
      ENNReal.ofReal (tolerance g) := by
  have r : law s T ≤ expFee (-(g.b:ℝ)) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).mpr u
  refine (total_union _ _ (fun _ => T)).trans ?_
  rw [total_const (survey_sum ..),tolerance,two_mul,ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  exact add_le_add (w.loss_bound _ d) r

end Balance
end Tube
end Account
end Room
end Trace
end Toth
