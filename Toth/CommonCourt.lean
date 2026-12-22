module

public import Toth.FastTransfer
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-! A single set of high probability supports all the ticket estimates. All eight directional domains are rectangles. -/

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

open Ear Pace Renewal Renewal.Layout Renewal.KeyEdit
variable {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {C : Set Site}
  {lab : Site → Site} {p q z : Point} {x y w : Site} {l m n j k i r h d a N M : ℕ}
  {P Q F G : Route} {v : Choice} {A B H U V : Finset Site} {u t b e : List Point}
  {g : Garden.Gauge} {L : Lattice k D} {σ : Site → Fin (k+1)}
  {z₀ : Point × Point} {R₀ R₁ : Event} {τ : Survey L}


open Real Filter
variable {d₀ j₀ l₀ R T : ℕ} {δ α β : ℝ} {S : Set Sample} {J : Finset Edge}

theorem common_set {ν : Measure Sample} (b : ν ≤ law s) (e : 1 ≤ i)
    (h : 1 ≤ ν.real univ + exp (-64*(i:ℝ))) :
    ∃ S : Set Sample, (law s).real Sᶜ ≤ exp (-32*i) ∧ ∀ A ⊆ S, law s A ≤ 2 * ν A := by
  let _ : IsFiniteMeasure ν := ⟨(b _).trans_lt (measure_lt_top _ _)⟩
  obtain ⟨S,a⟩ := exists_isHahnDecomposition (law s) (ν+ν)
  have v : ν Sᶜ + ν Sᶜ ≤ law s Sᶜ := by
    simpa using a.ge_on_compl univ
  have d := ENNReal.toReal_mono (measure_ne_top _ _) v
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at d
  have y := ENNReal.toReal_mono (measure_ne_top _ _) (b S)
  have u := congrArg ENNReal.toReal (measure_add_measure_compl (μ := ν) a.measurableSet)
  have w := congrArg ENNReal.toReal (measure_add_measure_compl (μ := law s) a.measurableSet)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at u w
  rw [measure_univ,ENNReal.toReal_one] at w
  refine ⟨S,?_,?_⟩
  · have e' : 1 ≤ (i:ℝ) := by exact_mod_cast e
    have t : 2 * exp (-64*(i:ℝ)) ≤ exp (-32*i) := by
      calc
        _ ≤ exp (32*i) * exp (-64*(i:ℝ)) := mul_le_mul_of_nonneg_right
          (by linarith [add_one_le_exp (32*i)]) (exp_pos _).le
        _ = _ := by rw [← exp_add];ring_nf
    unfold Measure.real at *
    linarith only [d,y,u,w,h,t]
  intro A e
  have h := a.le_on A
  rwa [Measure.restrict_apply' a.measurableSet,Measure.restrict_apply' a.measurableSet,
    inter_eq_self_of_subset_left e,add_apply,← two_mul] at h

theorem court_box (v : Choice) (h : 324*k+2 ≤ n) : WideBox k (court v n) := by
  let c := level v n
  have u : 0 ≤ c ∧ c ≤ (n:ℤ) := by unfold c level;split <;> omega
  let a := if v.1.1 then c+1 else -(c+(n:ℤ))+1
  let b := if v.1.1 then c+n-1 else -c-1
  let d := 3*(n:ℤ)
  refine ⟨if v.1.2 then (-d,a) else (a,-d),if v.1.2 then (d,b) else (b,d),?_,?_,?_⟩
  · unfold a b d;split_ifs <;> dsimp <;> omega
  · unfold a b d;split_ifs <;> dsimp <;> omega
  ext x
  rw [on_court,square_mem,square_iff]
  change _ ∧ c < coord v.1 x ∧ coord v.1 x < c + n ↔ _
  simp only [coord,axis,d,a,b]
  split_ifs <;> dsimp <;> omega

theorem by_pair (F : Ticket → ℝ≥0∞) :
    ∑' t, F t = ∑' u : Site × Site, ∑' p : Point, F (p,u) := by
  rw [tsum_prod (f := fun p u => F (p,u)),tsum_comm]

theorem court_paid (v : Layout.Family s g a k N 4) (L : Lattice k D) (e : 56*k ≤ m)
    (z : i ≤ l) (f : ∀ A ⊆ S, law s A ≤ 2 * granted L g s (100*i) A) (n j R : ℕ) :
    Totals s D m n l j R (timeFactor g k R) (exp ((a:ℝ)^53)) S := by
  intro h α sub hn r d t b h₀
  rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * exp ((a:ℝ)^53))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (bill_total s sub hn (timeFactor g k R*l) (timeFactor g k R*(j+l))) bot_le)
  rw [by_pair,by_pair (fun t => law s (bill _ _ _ _ _ t)),← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  rintro ⟨x,y⟩
  dsimp only
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (summed_riders v e r d z t b j n x y L) bot_le)
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun p => (f (competing s D m n l j S α (p,x,y)) (fun _ h => h.1)).trans (mul_le_mul_of_nonneg_left
    (measure_mono fun _ h => ⟨mem_univ _,h.2⟩) bot_le)

theorem total_prices (s : ℝ) (hs : 0 < s) : TotalPrices s := by
  intro R _ B _
  obtain ⟨a,v⟩ := (family_eventually s hs 4).exists
  let k := a^48
  let g := patternGauge a
  refine ⟨timeFactor g k R,exp ((a:ℝ)^53),timeFactor_pos ..,(exp_pos _).le,?_⟩
  filter_upwards [eventually_ge_atTop (324*k+7),eventually_ge_atTop g.b,active_length 1]
    with i t r b
  intro m l c _ d _ o
  have u : i ≤ l := by exact_mod_cast (show (i:ℝ) ≤ l by simpa using b l d)
  have y : 56*k ≤ 2^m := (show 56*k ≤ m by omega).trans Nat.lt_two_pow_self.le
  have w := court_box o ((show 324*k+2 ≤ i by omega).trans Nat.lt_two_pow_self.le)
  obtain ⟨L⟩ := w.grid (by have := v.big;unfold k;positivity)
  obtain ⟨S,x,f⟩ := common_set (granted_le L g s (100*i)) (by omega : 1 ≤ i)
    (grant_bound (h := 3) L v (by omega) (r.trans (by omega)) (Finset.filter_subset ..))
  exact ⟨S,x,court_paid v L y u f _ _ _⟩

end Sprint
end Tube
end Account
end Room
end Trace
end Toth
