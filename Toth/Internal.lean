module

public import Toth.EntryCost

/-! Uniform short internal connections in a rectangle. The dyadic constants do not depend on the two chosen points. -/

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


open Real
variable {N t L₀ : ℝ}

def Pricing (s : ℝ) :=
  ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ (k : ℕ) (M ε : ℝ), 0 < k ∧ A ≤ M ∧ 0 < ε ∧
    error M ε + 4*ε ≤ δ ∧
    ∀ᶠ i : ℕ in atTop, ∀ X Y, Windows (2^i) X Y → Nonempty (Policy s (2^i) X Y k M ε)

def epoch (s : ℝ) (i : ℕ) := ((2:ℕ)^i:ℝ)^2 / scale s i

def Internal (s : ℝ) (u w : ℕ) :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ i : ℕ in atTop, good s u w i →
    ∀ X Y, Windows (2^i) X Y → a / scale s i ≤
      (law s).real (connection s (arena (2^i)) ⌊C * epoch s i⌋₊ X Y)

theorem epoch_bound (hs : 0 < s) (g : Growing s) (i : ℕ) : ((2:ℕ)^i:ℝ) ≤ s * epoch s i := by
  rw [epoch,← mul_div_assoc,le_div_iff₀ (g.scale_pos _)]
  push_cast
  apply (mul_le_mul_of_nonneg_left (Transit.scale_le _ hs _) (by positivity : 0 ≤ (2:ℝ)^i)).trans
  exact le_of_eq (by ring)

theorem volume_enough (m : 1 ≤ M) (z : M ≤ Z) (a : 0 < L₀)
    (g : 0 < n) (e : t = (n:ℝ)^2/Z) :
    ((arena n).card:ℝ) ≤ (L₀ + volumeFactor*M)*t * left M Z := by
  have u := zero_lt_one.trans_le m
  have v := u.trans_le z
  have l : volumeFactor * M ≤ L₀ + volumeFactor*M := by linarith
  have j := (left_bounds m z).2.1
  have w := (volume_bound g)
  have f : 0 < volumeFactor := by unfold volumeFactor; positivity
  subst t
  apply w.trans
  calc
    _ = volumeFactor * ((n:ℝ)^2/Z) * Z := by field_simp
    _ ≤ volumeFactor * ((n:ℝ)^2/Z) * (M * left M Z) :=
      mul_le_mul_of_nonneg_left j (by positivity)
    _ = volumeFactor * M * ((n:ℝ)^2/Z) * left M Z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right l (by positivity)) (by positivity)

theorem time_enough (_hs : 0 < s) (g : 0 < n) (r : 0 < t)
    (p : 1 ≤ N) (l : 0 < L₀) (d : (n:ℝ) ≤ s*t) (k : ℕ) :
    ∃ j : ℕ, N*(L₀*t+3+n) ≤ j ∧ 3*j*k ≤ ⌊(3*(N*(L₀+4*s)+s)*k)*t⌋₊ := by
  let b := N*(L₀*t+3+n)
  refine ⟨⌈b⌉₊,Nat.le_ceil b,Nat.le_floor ?_⟩
  have a : (1:ℝ) ≤ n := by exact_mod_cast g
  have e : b ≤ N*((L₀+4*s)*t) := mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans p)
  have u : (⌈b⌉₊:ℝ) ≤ (N*(L₀+4*s)+s)*t := by
    have h : 0 ≤ b := by unfold b; positivity
    linarith [Nat.ceil_lt_add_one h]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) k)]

theorem Pricing.internal (f : Pricing s) (hs : 0 < s) (ht : 0 < theta s)
    (q : Plenty s u₀ v₀) (p : Divider.ShortVisits s u₀ v₀) :
    Internal s u₀ v₀ := by
  have g := growing s hs ht
  obtain ⟨α,a,b⟩ := q
  let A := max (max 1 (Grid.factor 16384)) (16/α)
  have m : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨k,M,ε,h,l,e,w,r⟩ := f A m (theta s^2/4) (by positivity)
  have u := m.trans l
  have j : Grid.factor 16384 ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans l
  have fee : 16 ≤ α*M := (div_le_iff₀' a).mp ((le_max_right _ _).trans l)
  obtain ⟨L₀,t,x⟩ := p ε e
  obtain ⟨N,h₁,y⟩ := Pace.simultaneous s hs
  let B := L₀ + volumeFactor*M
  have d : 0 < B := by unfold B volumeFactor; positivity
  have n₀ : Tendsto (fun i : ℕ => (2:ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine ⟨theta s^2/4 / (1 + cost M^2),3*(N*(B+4*s)+s)*k,by positivity,by positivity,?_⟩
  filter_upwards [b,x,r,g.top.eventually (eventually_ge_atTop M),expense_small g u e,
    n₀.eventually (live_lower hs ht),n₀.eventually (temp_rare h₁ e)] with i v z o v' o' i' l'
  intro good X Y win
  let n := (2:ℕ)^i
  let Z := scale s i
  have z₀ : 0 < n := by unfold n; positivity
  have z₁ : 0 < Z := g.scale_pos i
  have r₀ : 0 < epoch s i := div_pos (by positivity) z₁
  obtain ⟨f⟩ := o X Y win
  obtain ⟨j₀,b₀,o₀⟩ := time_enough hs z₀ r₀ h₁ d (by simpa [n] using epoch_bound hs g i) k
  have y₀ := volume_enough u v' t z₀ (show epoch s i = _ by simp [epoch,n])
  have m₀ (x₀ : Site) (m : x₀ ∈ arena n) :
      (law s).real {ω | B*epoch s i ≤ Divider.loadAt s (arena n) x₀ ω} ≤ ε := by
    apply (measureReal_mono ?_).trans (z good _ (in_arena _) x₀ m)
    intro ω h
    have u : L₀ ≤ B := le_add_of_nonneg_right (by unfold volumeFactor; positivity)
    exact (mul_le_mul_of_nonneg_right u r₀.le).trans h
  have b₁ : 8*(left M Z:ℝ) ≤ Tally.avg (law s) (runners s n) := by
    apply le_trans _ (v good)
    have r := (left_bounds u v').2.2
    apply le_trans (b := 16*(Z/M))
    · linarith only [r]
    have a' := mul_le_mul_of_nonneg_right fee (div_pos z₁ (zero_lt_one.trans_le u)).le
    exact a'.trans (le_of_eq (by unfold Z;field_simp))
  have h₂ := (le_add_of_nonneg_left (exp_pos _).le).trans o'
  have h₃ := (le_add_of_nonneg_right (exp_pos _).le).trans o'
  exact connection_lower f hs z₀ win u e.le j v' h₂ h₁ (mul_pos d r₀) y₀ b₀
    (event_lower (i' X Y win) ((y n (by positivity) _).trans l')
      (m₀ _ (win.inside z₀).1) (m₀ _ (win.inside z₀).2) b₁ h₃) w o₀

end Post
end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
