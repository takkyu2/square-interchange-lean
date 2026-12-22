module

public import Toth.WindowBudget

/-! A lower bound on the probability of connecting the two cuts with a short path, summed over surveys. -/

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

open Course.Bars (post_wide)
variable {r₀ m₀ b₀ l j : ℕ} {l₀ : List Point} {U₀ : Set Site}


open Course.Bars.Post
variable {L₁ : Lattice k (arena n)} {R' : Route} {x₁ y₁ w : Site} {d₀ : ℕ}


variable {L₂ : Lattice k (arena (2^i))}

open Pace Toth.Dyadic
variable {α β : ℝ} {u₀ v₀ : ℕ}


def volumeUnit (k : ℕ) := (28*k+1)^2

theorem volumeUnit_pos (k : ℕ) : 0 < volumeUnit k := by unfold volumeUnit;positivity

theorem zone_bound (L : Lattice k D) (σ : Site → Fin (k+1)) (p : Point) :
    (zone D (owner L σ) p).card ≤ volumeUnit k := Layout.upper L σ _

theorem survey_regular (hs : 0 < s) (L : Lattice k D) (g : Garden.Gauge) (τ : Survey L) :
    ∀ᵐ ω ∂surveyLaw s L g τ, ∀ i, Regular (ω i) := by
  refine Measure.ae_sum_iff.mp ?_ τ
  rw [survey_sum]
  exact ae_regular s hs

theorem total_real [Countable I] (e : Measure.sum μ = law s)
    (u : ∀ j, X j ≤ᵐ[μ j] Y j) :
    (total μ X).toReal ≤ (total μ Y).toReal :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (total_le e Y))
    (tsum_le_tsum fun j => measure_mono_ae (u j))

theorem initial_cases (L : Lattice k (arena n)) (g : Garden.Gauge) (hs : 0 < s)
    (w : Windows n x y) (r : 56*k ≤ n) (p : 1 ≤ α) (t : 0 < β)
    (l : ((arena n).card:ℝ) ≤ β*h) (b : α*(β+3+n) ≤ j) :
    (law s).real (event s n x y α β h) ≤
      (total (surveyLaw s L g) (arrived s n L x y j)).toReal +
      (total (surveyLaw s L g) (active s n L x y j h)).toReal := by
  have y₀ := survey_sum s L g
  have z₀ (A : Survey L → Set Sample) := ne_top_of_le_ne_top ENNReal.one_ne_top (total_le y₀ A)
  have a : 0 < n := by have := L.pos;omega
  rw [Measure.real,← total_const y₀,← ENNReal.toReal_add (z₀ _) (z₀ _)]
  refine le_trans (total_real (Y := fun τ => arrived s n L x y j τ ∪ active s n L x y j h τ)
      y₀ ?_) (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨z₀ _,z₀ _⟩) (total_union ..))
  intro τ
  filter_upwards [survey_regular hs L g τ] with ω hw
  rintro ⟨v,e,u,z,m⟩
  exact (inputs v hw a w p b e u z (stations L τ)).imp_right
    fun r' => ⟨r',selected_helpers w (post_fine (L := L) r (Layout.extend τ)) p t l b e m⟩

theorem time_conversion (L : Lattice k (arena n)) (g : Garden.Gauge) (hs : 0 < s)
    (w : Windows n x y) (e : 0 < n) (b : 3*j*volumeUnit k ≤ d₀) :
    (total (surveyLaw s L g) (arrived s n L x y j)).toReal ≤
      (law s).real (connection s (arena n) d₀ x y) := by
  rw [Measure.real,← total_const (survey_sum s L g)]
  refine total_real (survey_sum ..) ?_
  intro τ
  filter_upwards [survey_regular hs L g τ] with ω hw
  rintro ⟨P,q,y',l⟩
  exact q.connects y' (w.inside e).2 (w.ne e) hw (zone_bound L (Layout.extend τ))
    ((Nat.mul_le_mul_right _ l).trans b)

theorem between_windows (hs : 0 < s) (w : Setup s g a k N i) (win : Windows (2^i) x y)
    (p : 1 ≤ α) (t : 0 < β)
    (l : ((arena (2^i)).card:ℝ) ≤ β*Seal.left (charge a) (scale s i))
    (b : α*(β+3+↑((2:ℕ)^i)) ≤ j)
    (u : theta s^2/2 ≤ (law s).real
      (event s (2^i) x y α β (Seal.left (charge a) (scale s i))) + 4*tolerance g)
    (r : loss (charge a) (tolerance g) + 4*tolerance g ≤ theta s^2/4)
    (o : 3*j*volumeUnit k ≤ d₀) :
    theta s^2/4 / (1 + fee (charge a)^2) / scale s i ≤
      (law s).real (connection s (arena (2^i)) d₀ x y) := by
  have v : 0 < (2:ℕ)^i := by positivity
  obtain ⟨L⟩ := w.grid (post_wide v)
  have c := w.compare (area_bound _) (enter_pay L w win j _) (exit_pay L w win j)
  have d := initial_cases L g hs win w.room p t l b
  have h : 1 ≤ scale s i := (one_charge _).trans w.mean
  have sub := time_conversion L g hs win v o
  have z := sub.trans (le_mul_of_one_le_right measureReal_nonneg h)
  rw [div_le_iff₀ (zero_lt_one.trans_le h),div_le_iff₀ (by positivity)]
  linarith only [c,d,u,r,z,mul_le_mul_of_nonneg_left sub
    (show 0 ≤ fee (charge a)^2 * scale s i by positivity)]

theorem internal (hs : 0 < s) (ht : 0 < theta s)
    (q : Course.Bars.Post.Plenty s u₀ v₀) (p : Divider.ShortVisits s u₀ v₀) :
    Internal s u₀ v₀ := by
  have g := growing s hs ht
  obtain ⟨α,a,b⟩ := q
  obtain ⟨t₀,v,j,w⟩ := choose_rates s hs 4 (max (Grid.factor 16384) (16/α))
    (show 0 < theta s^2/4 by positivity)
  let M := charge t₀
  let ε := tolerance (patternGauge t₀)
  let k := volumeUnit (t₀^48)
  have u : 1 ≤ M := one_charge _
  have e : 0 < ε := tolerance_pos _
  have k₀ : 0 < k := volumeUnit_pos _
  have r := arranged g v ((le_max_left ..).trans j)
  have high : 16 ≤ α*M := (div_le_iff₀' a).mp ((le_max_right _ _).trans j)
  obtain ⟨L₀,t,x⟩ := p ε e
  obtain ⟨N,h₁,y⟩ := Pace.simultaneous s hs
  let B := L₀ + volumeFactor*M
  have d : 0 < B := by unfold B volumeFactor; positivity
  have n₀ : Tendsto (fun i : ℕ => (2:ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine ⟨theta s^2/4 / (1 + fee M^2),3*(N*(B+4*s)+s)*k,by positivity,by positivity,?_⟩
  filter_upwards [b,x,r,n₀.eventually (live_lower hs ht),n₀.eventually (temp_rare h₁ e)]
    with i m z o i' l'
  intro good X Y win
  let n := (2:ℕ)^i
  let Z := scale s i
  have z₀ : 0 < n := by unfold n; positivity
  have z₁ : 0 < Z := g.scale_pos i
  have r₀ : 0 < epoch s i := div_pos (by positivity) z₁
  obtain ⟨j₀,b₀,o₀⟩ := time_enough hs z₀ r₀ h₁ d (by simpa [n] using epoch_bound hs g i) k
  have y₀ := volume_enough u o.mean t z₀ (show epoch s i = _ by simp [epoch,n])
  have m₀ (x₀ : Site) (m : x₀ ∈ arena n) :
      (law s).real {ω | B*epoch s i ≤ Divider.loadAt s (arena n) x₀ ω} ≤ ε := by
    apply (measureReal_mono ?_).trans (z good _ (in_arena _) x₀ m)
    intro ω h
    have u : L₀ ≤ B := le_add_of_nonneg_right (by unfold volumeFactor; positivity)
    exact (mul_le_mul_of_nonneg_right u r₀.le).trans h
  have b₁ : 8*(Seal.left M Z:ℝ) ≤ Tally.avg (law s) (runners s n) := by
    apply le_trans _ (m good)
    have r := (Seal.left_bounds u o.mean).2.2
    apply le_trans (b := 16*(Z/M))
    · linarith only [r]
    have a' := mul_le_mul_of_nonneg_right high (div_pos z₁ (zero_lt_one.trans_le u)).le
    exact a'.trans (le_of_eq (by unfold Z;field_simp))
  have h₃ : exp (-(4*Seal.left M Z:ℝ)/64) ≤ ε :=
    o.few.trans (by unfold ε tolerance;linarith [exp_pos (-((patternGauge t₀).b:ℝ))])
  exact between_windows hs o win h₁ (mul_pos d r₀) y₀ b₀
    (event_lower (i' X Y win) ((y n (by positivity) _).trans l')
      (m₀ _ (win.inside z₀).1) (m₀ _ (win.inside z₀).2) b₁ h₃) w o₀

end Balance
end Tube
end Account
end Room
end Trace
end Toth
