module

public import Toth.Receive

/-! AG1 from the ordinary and exceptional local prices. The loss is uniform even for a pair at distance one. -/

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

namespace Divider

open Course Course.Bars

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {K : ℝ≥0∞} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {a b x y z : Site} {i j k h : ℕ} {f : ℕ → Site}

open Ear Seal

variable {V : Finset Point → I → Bool} {G : Set Sample} {J : Finset Edge}
  {F R' : Route} {M : ℝ}

open Real Filter Toth.Dyadic
variable {δ r Z α : ℝ}

theorem small_exp {r : ℝ} : r * exp (-r/64) ≤ 64 := by
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (r/64)]

/-- The input needed for the loss estimate after summation over the second entrance. -/
structure Collected (s : ℝ) (D : Finset Site) (U W : Set Site) (x y : Site) (M δ : ℝ) where
  G : Set Sample
  rare : (law s).real Gᶜ ≤ δ
  total : x ∈ U → U ⊆ D →
    (∑' q, law s (instances s D U W x y G q)) ≤ ENNReal.ofReal M + ENNReal.ofReal M

def Paid.collect (b : Paid s D U W x y M δ) : Collected s D U W x y M δ :=
  ⟨b.G,b.rare,b.total⟩

theorem Collected.estimate (b : Collected s D U W x y M δ) (a : x ∈ U) (k : U ⊆ D)
    (l : 0 ≤ M) (u : 0 ≤ r) (f : r ≤ supply s W D x y) :
    r * ((law s).real (linked s U x y) - δ) ≤ 76 + 8*M := by
  let h := ⌊r/4⌋₊-2
  let F := {ω | dividers s W D x y ω ≤ r/4}
  let X := (linked s U x y ∩ b.G) \ F
  have loss : (law s).real (linked s U x y) ≤ (law s).real X + (δ+exp (-r/64)) := by
    apply (measureReal_mono (μ := law s) (show linked s U x y ⊆ X ∪ (b.Gᶜ ∪ F) from by
      intro w e
      simp [X];tauto)).trans
    exact (measureReal_union_le ..).trans (add_le_add le_rfl ((measureReal_union_le ..).trans
      (add_le_add b.rare ((concentrated ..).lower f))))
  have bound : (h:ℝ≥0∞) * law s X ≤ ENNReal.ofReal M + ENNReal.ofReal M := by
    apply le_trans _ (b.total a k)
    refine Many.charge _ fun ω e => ⟨spare s W D x y ω,?_,fun q t => ⟨e.1,t⟩⟩
    have v : r/4 ≤ dividers s W D x y ω := (lt_of_not_ge e.2).le
    rw [← size] at v
    have hx := Nat.floor_le_of_le v
    have := two s W D x y ω
    unfold h;omega
  have charge : h * (law s).real X ≤ M+M := by
    have t := ENNReal.toReal_mono (by finiteness) bound
    rwa [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_add (by finiteness)
      (by finiteness),ENNReal.toReal_ofReal l] at t
  have w : r ≤ 4*h+12 := by
    have p : (⌊r/4⌋₊:ℝ) ≤ h+2 := by exact_mod_cast (show ⌊r/4⌋₊ ≤ h+2 by unfold h;omega)
    linarith [Nat.lt_floor_add_one (r/4)]
  have p : (law s).real X ≤ 1 := by simp
  linarith only [p,small_exp (r := r),charge,mul_le_mul_of_nonneg_left loss u,
    mul_le_mul_of_nonneg_right w (measureReal_nonneg (μ := law s) (s := X))]

theorem Paid.estimate (b : Paid s D U W x y M δ) (a : x ∈ U) (k : U ⊆ D)
    (l : 0 ≤ M) (u : 0 ≤ r) (f : r ≤ supply s W D x y) :
    r * ((law s).real (linked s U x y) - δ) ≤ 76 + 8*M :=
  b.collect.estimate a k l u f

def Rates (s : ℝ) (n : ℕ) (M δ : ℝ) := ∀ x ∈ center n, ∀ y ∈ center n, x ≠ y →
  Nonempty (Collected s (plaza n) (inside n) (room n) x y M δ)

def cost (M α : ℝ) := 65536 + 65538 * (76 + 8*M) / α

theorem Rates.pair (a : Rates s n M Z⁻¹) (h : 0 < n) (m : 0 ≤ M) (z : 0 < Z)
    (t : 0 < α) (v : α * Z ≤ Fan.vertical s n (262144*n)) (d : x ≠ y)
    (u : span x y ≤ 65536*n) :
    span x y * (law s).real (linked s (radius n x) x y) ≤ cost M α * n / Z := by
  obtain ⟨p,f,q,g,o,pr,j⟩ := position s h d u
  obtain ⟨b⟩ := a p f q g o
  have e : (0:ℝ) < n := by positivity
  let r := (span x y:ℝ)*(α*Z)/(65538*n)
  have er : r ≤ supply s (room n) (plaza n) p q := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 65538*n),mul_comm _ (65538*_)]
    exact (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _)).trans j
  have b₀ := b.estimate (square_mono (by omega) f) (square_mono (by omega)) m
    (by unfold r;positivity) er
  have w : (span x y:ℝ) ≤ 65536*n := by exact_mod_cast u
  apply (mul_le_mul_of_nonneg_left pr (Nat.cast_nonneg _)).trans
  unfold r at b₀
  unfold cost
  field_simp at b₀ ⊢
  linarith only [b₀,mul_le_mul_of_nonneg_right w t.le]

end Divider
end Tube
end Account
end Room
end Trace
end Toth
