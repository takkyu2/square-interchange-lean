module

public import Toth.Triples
public import Toth.Uniform

/-! The annular input now requires clock estimates only, in a single explicit square. -/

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

variable {I : Type*} {s : ℝ} {ω ζ ξ : Sample} {D : Finset Site} {A B C E : Set Site}
  {c : Site → I} {x y p q : Point} {R T : Log} {d n : ℕ} {P Q : Route}

  {U W H : Set Site} {L M : List (Set Site)} {l : List Point} {g : Pin}

  {D' : Finset Site} {A' B' : Set Site} {f : Site → Site} {i j k h : ℕ}

variable {a b r u : Bar} {Z : List Bar} {ξ η α β x y : Site} {pos : Bool}

open Filter Toth.Dyadic
variable {u₀ v₀ : ℕ}

variable {v w t : List Site} {R : ℕ} {B₀ : Bar} {P₀ Q₀ : List Bar}

open Seal

def Fine (n : ℕ) (c : Site → I) :=
  ∀ x ∈ arena n, ∀ y ∈ arena n, c x = c y → span x y ≤ n

theorem Fine.narrow {m r : ℕ} (f : Fine n c) (k : m+n ≤ r) :
    Narrow (arena n) c m r := by
  intro x y a b e d
  have t := f _ a _ b e
  unfold span at t
  rw [square_iff] at d ⊢
  omega

theorem Fine.depth (f : Fine n c) (k : 0 < n) :
    Depth (arena n) c (4096*n) (4097*n) n :=
  ⟨f.narrow (by omega),square_mono (by unfold extent;omega)⟩

structure Annular (s : ℝ) (n : ℕ) (M ε : ℝ) where
  c : Site → ℕ
  V₁ : Finset Point → ℕ → Bool
  V₂ : Finset Point → ℕ → Bool
  J₁ : Finset Edge
  J₂ : Finset Edge
  U₁ : Set Sample
  U₂ : Set Sample
  fine : Fine n c
  net : Network (region (arena n) c)
  one : OpenPrice s (arena n) cut c J₁ (maskOf c V₁) U₁ (ENNReal.ofReal M)
  two : OpenPrice s (arena n) cut c J₂ (maskOf c V₂) U₂ (ENNReal.ofReal M)
  near₁ : localizes (arena n) c (maskOf c V₁) (600*n)
  near₂ : localizes (arena n) c (maskOf c V₂) (4096*n)
  far : ∀ ω ∈ U₂, avoids s ω (arena n) c (maskOf c V₂) n
  prob₁ : (law s).real U₁ᶜ ≤ ε
  prob₂ : (law s).real U₂ᶜ ≤ ε
  fix₁ : InnerCover s (arena n) c V₁ U₁ (64*n) (600*n) (4096*n) (ENNReal.ofReal ε)
  fix₂ : OuterCover s (arena n) c V₂ U₂ (64*n) (4096*n) (ENNReal.ofReal ε)

def AnnularPrices (s : ℝ) :=
  ∀ c : ℝ, 0 < c → ∃ M ε : ℝ, 1 ≤ M ∧ Grid.factor 16384 ≤ M ∧ 8 ≤ c*M ∧
    0 < ε ∧ error M ε ≤ theta s/2 ∧ ∀ᶠ i : ℕ in atTop, Nonempty (Annular s (2^i) M ε)

theorem assemble {M ε : ℝ} (e : Annular s (2^i) M ε) (b : Grid.factor 16384 ≤ M)
    (r : 8*(scale s i/M) ≤ support s (2^i) cut) :
    Nonempty (Samples s (2^i) (2^(i+14)) M ε) := by
  let n := 2^i
  have a : 0 < n := by unfold n;positivity
  have f : arena n = square (2^(i+14)-1) := by
    rw [arena,pow_add,Nat.mul_comm]
    rfl
  exact ⟨⟨arena n,e.c,64*n,600*n,4096*n,700*n,4097*n,16384,e.V₁,e.V₂,e.J₁,e.J₂,
    e.U₁,e.U₂,f.subset,square_mono (by unfold extent;omega),area_bound _,b,by omega,
    e.fine.narrow (by omega),e.net,e.fine.depth a,r,e.one,e.two,e.near₁,e.near₂,e.far,
    e.prob₁,e.prob₂,e.fix₁,e.fix₂⟩⟩

theorem uniform (g : Growing s) (t : ReturnsMany s u₀ v₀) (k : AnnularPrices s) :
    Uniform s u₀ v₀ := by
  obtain ⟨α,a,l⟩ := t
  obtain ⟨M,ε,b,f,j,e,r,u⟩ := k α a
  refine ⟨14,M,ε,b,e,r,?_⟩
  filter_upwards [l,u] with i h p
  intro v
  obtain ⟨z⟩ := p
  refine assemble z f (le_trans ?_ (h v cut ?_))
  · rw [← mul_div_assoc,div_le_iff₀ (zero_lt_one.trans_le b)]
    linarith only [mul_le_mul_of_nonneg_right j (g.scale_pos i).le]
  simp [cut,square_iff]

def ClockBounds (s : ℝ) := (∃ u b, Prices s u b) ∧ AnnularPrices s

theorem ClockBounds.series (h : ClockBounds s) (hs : 0 < s) (ht : 0 < theta s) :
    Resistance (scale s) := by
  obtain ⟨⟨_,_,p⟩,a⟩ := h
  have g := growing s hs ht
  exact (((uniform g (p.many le_rfl g) a).annuli g).closing s hs).resistance hs ht

end Bars
end Course
end Tube
end Account
end Room
end Trace
end Toth
