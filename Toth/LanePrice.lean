module

public import Toth.Shortfall

/-! Combine the finite-grid lower and upper counts before simplifying the two-scale coefficient. -/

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


def sizeFactor := Grid.factor (3*2^36)
def fare (K J F : ℝ) := 2*K*(J^2*((sizeFactor*F)*(sizeFactor*F+16)))
def drift (s N α : ℝ) (i m : ℕ) :=
  slack s N * exp (-16*i) + 14*exp ((i:ℝ)-m-α/128*scale s m)

theorem size_pos : 0 < sizeFactor := by
  unfold sizeFactor Grid.factor
  positivity

theorem fare_pos {F : ℝ} (z : 0 ≤ K) (l : 0 ≤ F) (J : ℝ) : 0 ≤ fare K J F := by
  have := size_pos
  unfold fare
  positivity

theorem split_scale (t : m+36 ≤ i) :
    (2:ℕ)^i = 2^m*(1048576*2^(i-m-20)) ∧ (2:ℕ)^i = 2^36*2^(i-36) ∧
      (2:ℕ)^(i-m) = 1048576*2^(i-m-20) := by
  have j : (2:ℕ)^(i-m) = 1048576*2^(i-m-20) := by
    rw [show 1048576 = (2:ℕ)^20 from rfl,← pow_add,show 20+(i-m-20) = i-m by omega]
  refine ⟨?_,?_,j⟩
  · rw [← j,← pow_add,show m+(i-m)=i by omega]
  rw [← pow_add,show 36+(i-36)=i by omega]

def limit (s N : ℝ) :=
  ∀ B : ℝ, 0 ≤ B → ∀ D : Finset Site,
    (law s).real {ω | ¬Pace.Temperate s N B D ω} ≤ N * D.card * exp (-B)

def Totals (s : ℝ) (D : Finset Site) (m k l j i T : ℕ) (K : ℝ) (S : Set Sample) :=
  ∀ {h : ℕ} {N : ℝ}, D ⊆ square (h*k) → 0 < k → 0 < m → 0 < l → 1 ≤ N → 8*N ≤ i → 0 ≤ K →
    ∑' t, law s (competing s D m k l j S N t) ≤ ENNReal.ofReal
      (2*K * ((T*(j+l)+1:ℕ)^2 * ((Grid.factor h * (k * fastFlux s k (T*l))) *
        (Grid.factor h * (k * fastFlux s k (T*l)) + 16))))

theorem Supported.totals (w : Supported s D m k l j i T K S) : Totals s D m k l j i T K S :=
  fun {_ _} => w.total

theorem lane_from_total (hs : 0 < s) (u : Growing s) (p : 1 ≤ N) (a : limit s N)
    (a₀ : 0 < α) (k₀ : 0 ≤ K) (t₀ : 0 < t) (h₁ : 8*N ≤ R)
    (g : m+36 ≤ i) (b : 0 < l) (d : 64*(i:ℝ) ≤ l) (e : (l:ℝ) ≤ t)
    (k : pieces s*(128*i) ≤ 2^m)
    (y : (law s).real (staffed s (2^m) (2^(i-m)) j t (α*scale s m))ᶜ ≤
      196*((2:ℕ)^(i-m):ℝ)^2 * exp (-(α*scale s m)/64))
    (w : Totals s (court v (2^i)) (2^m) (2^(i-36)) l j R T K S)
    (x : (law s).real Sᶜ ≤ exp (-32*i)) :
    (∫ ω, lane s v (2^i) l ω ∂law s) ≤
      fare K (T*(j+l)+1:ℕ) (fastCount s (i-36) (T*l)) /
        (((2:ℕ)^(i-m-20):ℝ) * (α*scale s m/8*t^2)) +
      (5*scale s i+8)*drift s N α i m := by
  let D := court v (2^i)
  let W := Sᶜ ∪ ({ω | ¬Pace.Temperate s N l D ω} ∪ {ω | ¬Calm s D (128*i) ω})
  let G := staffed s (2^m) (2^(i-m)) j t (α*scale s m)
  let U := W ∪ Gᶜ ∪ {ω | ¬∀ j, Regular (ω j)}
  have c := u.scale_pos m
  have l₀ : 0 ≤ slack s N := by unfold slack;positivity
  have d₀ : 0 ≤ drift s N α i m := by unfold drift;positivity
  have m₀ : (law s).real U ≤ drift s N α i m ^ 2 := by
    have n₀ : (law s).real {ω | ¬∀ j, Regular (ω j)} = 0 := by
      exact measureReal_eq_zero_iff (measure_ne_top _ _) |>.mpr (ae_iff.mp (ae_regular s hs))
    have h : (law s).real W ≤ _ := shortfall hs p a x d v
    refine (measureReal_union_le ..).trans ((add_le_add ((measureReal_union_le ..).trans
      (add_le_add h (staff_loss y (by omega)))) n₀.le).trans ?_)
    unfold drift
    nlinarith only [mul_nonneg (mul_nonneg l₀ (exp_pos (-16*(i:ℝ))).le)
      (exp_pos ((i:ℝ)-m-α/128*scale s m)).le]
  obtain ⟨r₁,r₂,r₃⟩ := split_scale g
  have t' : 64*2^(i-36) ≤ (2:ℕ)^i := by omega
  have sub : D ⊆ square (3*2^36*2^(i-36)) := by
    rw [mul_assoc,← r₂]
    exact Finset.filter_subset ..
  have o := w sub (by positivity) (by positivity) b p h₁ k₀
  have m' : 0 ≤ fastCount s (i-36) (T*l) := mul_nonneg (by positivity) (fastFlux_nonneg ..)
  have z : 0 < ((2:ℕ)^(i-m-20):ℝ) * (α*scale s m/8*t^2) := by positivity
  have r := weigh (lane_concentrated s v (2^i) l) d₀ m₀ z
    (fare_pos k₀ m' (T*(j+l)+1:ℕ)) (E := competing s D (2^m) (2^(i-36)) l j S N)
    (by
      intro ω h
      have a₁ : ω ∈ S := not_not.mp fun r => h (.inl (.inl (.inl r)))
      have a₂ : Pace.Temperate s N l D ω := by_contra fun r => h (.inl (.inl (.inr (.inl r))))
      have a₃ : Calm s D (128*i) ω := by_contra fun r => h (.inl (.inl (.inr (.inr r))))
      have a₄ : ω ∈ G := not_not.mp fun r => h (.inl (.inr r))
      have a₅ : ∀ j, Regular (ω j) := by_contra fun r => h (.inr r)
      unfold G at a₄
      rw [r₃] at a₄
      obtain ⟨A,hA,uA⟩ := offer_count (by positivity) r₁ (by positivity) t' a₃ k a₅ a₄ e t₀
      exact ⟨A,by simpa only [Nat.cast_pow] using hA,fun q v => ⟨a₁,a₂,uA q v⟩⟩)
    (by simpa only [fare,sizeFactor,fastCount,Nat.cast_pow,Nat.cast_ofNat] using o)
  have j₀ := (le_div_iff₀' z).mpr r
  have e₀ := lane_mean s v (by positivity : (0:ℕ) < 2^i) l
  change _ ≤ 5*scale s i at e₀
  linarith only [j₀,mul_le_mul_of_nonneg_right e₀ d₀]

theorem lane_price (hs : 0 < s) (u : Growing s) (p : 1 ≤ N) (a : limit s N)
    (a₀ : 0 < α) (k₀ : 0 ≤ K) (t₀ : 0 < t) (h₁ : 8*N ≤ R)
    (g : m+36 ≤ i) (b : 0 < l) (d : 64*(i:ℝ) ≤ l) (e : (l:ℝ) ≤ t)
    (k : pieces s*(128*i) ≤ 2^m)
    (y : (law s).real (staffed s (2^m) (2^(i-m)) j t (α*scale s m))ᶜ ≤
      196*((2:ℕ)^(i-m):ℝ)^2 * exp (-(α*scale s m)/64))
    (w : Supported s (court v (2^i)) (2^m) (2^(i-36)) l j R T K S)
    (x : (law s).real Sᶜ ≤ exp (-32*i)) :
    (∫ ω, lane s v (2^i) l ω ∂law s) ≤
      fare K (T*(j+l)+1:ℕ) (fastCount s (i-36) (T*l)) /
        (((2:ℕ)^(i-m-20):ℝ) * (α*scale s m/8*t^2)) +
      (5*scale s i+8)*drift s N α i m :=
  lane_from_total hs u p a a₀ k₀ t₀ h₁ g b d e k y w.totals x

end Sprint
end Tube
end Account
end Room
end Trace
end Toth
