module

public import Toth.AnnularRoutes

/-! An annular closing inequality from the measured window abundances, with no assumptions on exchange prices. -/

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

open Ear Seal
variable {A C W : Set Site} {x y : Site} {S : Set Sample} {lab : Site → Site}
  {T T' : PairTest} {R₀ R₁ : Event} {p q : Point} {sw : Bool}
  {F G : Route} {z : Point × Point} {H : Finset Site}

variable {U V : Survey L → Set Sample} {E : Survey L → Event} {d : ℝ}

open Course.Bars
variable {r₀ m₀ b₀ l j : ℕ} {l₀ : List Point} {U₀ : Set Site}


open Toth.Dyadic

variable {L₀ : Lattice k (arena (2^i))} {u v : ℕ}

def shortage (s : ℝ) (n h : ℕ) :=
  {ω | abundance s (arena n) cut (64*n) (600*n) (4096*n) (700*n) ω ≤ (4*h:ℝ)/4}

def intermediate (s : ℝ) (L : Lattice k D) (n : ℕ) (τ : Survey L) :=
  midway s D (owner L (Layout.extend τ)) n

def firstChange (s : ℝ) (L : Lattice k D) (g : Garden.Gauge) (n : ℕ) (τ : Survey L) :=
  let σ := Layout.extend τ
  standard L σ g s cut (centerBand L n) (pivot D (owner L σ) n)

def lastChange (s : ℝ) (L : Lattice k D) (g : Garden.Gauge) (n : ℕ) (τ : Survey L) :=
  standard L (Layout.extend τ) g s cut (outerBand L n) (arriving 0 0)

theorem arena_sub (i : ℕ) : arena (2^i) ⊆ square (2^(i+14)-1) := by
  have f : arena (2^i) = square (2^(i+14)-1) := by
    rw [arena,pow_add,Nat.mul_comm]
    rfl
  exact f.subset

theorem move_first (w : Setup s g a k N i) (L : Lattice k (arena (2^i))) (h : ℕ) :
    Moves s L g i cut (centerBand L (2^i)) (origin 0) (firstChange s L g (2^i))
      (fun _ => reaches s (2^(i+14))) (shortage s (2^i) h) h := by
  intro τ ω y r u
  let n := (2:ℕ)^i
  let σ := Layout.extend τ
  have pos : 0 < n := by unfold n;positivity
  have j := fine (L := L) w.room σ
  have sub : square (600*n) ⊆ arena n := square_mono (by unfold extent;omega)
  obtain ⟨F,f⟩ := (initial (s := s) (ω := ω) (sub (by simp [square_iff]))).start (owner L σ)
  let A := entrants s (arena n) cut (64*n) (600*n) (4096*n) (700*n) ω
  refine ⟨A.image (fun p => (Seal.origin,p)),?_,?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)]
    apply Nat.cast_le (α := ℝ) |>.mp
    unfold A
    rw [entrants_card]
    apply le_of_not_gt
    intro d
    exact r (show abundance s (arena n) cut (64*n) (600*n) (4096*n) (700*n) ω ≤ (4*h:ℝ)/4 by
      linarith only [d])
  intro z t
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp t
  exact pivot_input w.room w.reach (arena_sub _) sub u y f
    (widen_turns (j.narrow (by omega : 600*n+n ≤ 700*n)) le_rfl hp)
    (widen_turns (j.narrow (by omega : 630*n+n ≤ 700*n)) (by omega) hp)

theorem move_last (w : Setup s g a k N i) (L : Lattice k (arena (2^i))) :
    Moves s L g i cut (outerBand L (2^i)) (arriving 0 0) (lastChange s L g (2^i))
      (intermediate s L (2^i)) ∅ 1 := by
  rintro τ ω ⟨G,q,y,t⟩ _ u
  obtain ⟨p,F,f,e,z⟩ := returning q y
  refine ⟨{(p,Seal.origin)},by simp,?_⟩
  intro a b
  obtain rfl := Finset.mem_singleton.mp b
  have h : 0 < (2:ℕ)^i := by positivity
  exact close_input w.room w.reach (square_mono (by unfold extent;omega)) u f e z q t

theorem pay_first (w : Setup s g a k N i) (L : Lattice k (arena (2^i)))
    (p : 8 * (scale s i / charge a) ≤ Course.Bars.support s (2^i) cut) :
    Step (surveyLaw s L g) (fun _ => reaches s (2^(i+14))) (intermediate s L (2^i))
      (Seal.left (charge a) (scale s i)) (traffic s (arena (2^i)) (2^i))
      (charge a) (tolerance g) (charge a * scale s i) := by
  have e := ((Seal.left_bounds (one_charge a) w.mean).2.2.trans p)
  have y τ : MeasurableSet (intermediate s L (2^i) τ) := midway_meas ..
  refine begin_step w (area_bound _) (fun _ => cut_few _) (fun _ => inset_disc w.room _)
    (center_allowed _ _) y ?_ (((abundance_concentrated ..).lower e).trans w.few) (move_first w L _)
  intro τ
  exact fund w.rates (cut_few _) (pivot_inv _ _ _)
    (register_cap _ _ _ _ (inset_disc w.room _) (y τ)).1 (pivot_settles _ _ _ _ _)

theorem pay_last (w : Setup s g a k N i) (L : Lattice k (arena (2^i))) :
    Step (surveyLaw s L g) (intermediate s L (2^i)) (fun _ => stops s (2^i) (2^(i+14)))
      1 (traffic s (arena (2^i)) (2^i)) (charge a) (tolerance g) 1 := by
  refine end_step w (area_bound _) (fun _ => cut_few _) (W := disc (2^i))
    (fun _ => inset_disc w.room _) (fun _ => stops_meas ..) ?_ (move_last w L)
  intro τ
  exact fund w.rates (cut_few _) (arriving_inv _ _)
    (register_cap _ _ _ _ (inset_disc w.room _) (stops_meas ..)).1
    (close_settles _ _ _ _ w.room (arena_sub _))

theorem linear_arm (w : Setup s g a k N i)
    (p : 8 * (scale s i / charge a) ≤ Course.Bars.support s (2^i) cut) :
    arm s (i+14) ≤ loss (charge a) (tolerance g) +
      fee (charge a)^2 * scale s i * (law s).real (stops s (2^i) (2^(i+14))) := by
  obtain ⟨L⟩ := w.grid (square_wide (by positivity))
  have t := w.compare (area_bound _) (pay_first w L p) (pay_last w L)
  rwa [total_const (survey_sum ..),total_const (survey_sum ..)] at t

theorem closing (hs : 0 < s) (ht : 0 < theta s) (t : ReturnsMany s u v) :
    Dyadic.Closing s u v := by
  obtain ⟨α,h,f⟩ := t
  obtain ⟨a,r,j,y⟩ := choose_rates s hs 4 (max (Grid.factor 16384) (8/α)) (half_pos ht)
  have m := one_charge a
  have b := fee_pos m
  refine ⟨14,fee (charge a)^2,by positivity,?_⟩
  have q := growing s hs ht
  filter_upwards [arranged q r ((le_max_left ..).trans j),f] with i w p
  intro v
  have n : 8 ≤ α * charge a := (div_le_iff₀' h).mp ((le_max_right ..).trans j)
  have e : 8 * (scale s i / charge a) ≤ Course.Bars.support s (2^i) cut := by
    refine le_trans ?_ (p v cut (by simp [cut,square_iff]))
    rw [← mul_div_assoc,div_le_iff₀ (zero_lt_one.trans_le m)]
    linarith only [mul_le_mul_of_nonneg_right n (q.scale_pos i).le]
  have z := linear_arm w e
  unfold stops at z
  linarith only [z,theta_le_arm s hs (i+14),y,tolerance_pos (patternGauge a)]

end Balance
end Tube
end Account
end Room
end Trace
end Toth
