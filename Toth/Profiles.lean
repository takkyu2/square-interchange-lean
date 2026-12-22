module

public import Toth.Model
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.PSeries

/-! Profiles in §§2–4. All quantifiers here concern just one physical time. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory Filter Topology Set

namespace Toth

def sqDist (x y : Site) : ℝ :=
  ((y.1 : ℝ) - x.1)^2 + ((y.2 : ℝ) - x.2)^2

/-- At a first return and thereafter the stopped displacement is zero. -/
def stoppedMoment (s : ℝ) (k n : ℕ) : ℝ :=
  ∫ ω, if Long (plane s ω) 0 n then sqDist 0 ((plane s ω)^[n] 0) ^ k else 0 ∂law s

/-- Positive geometric time of mean t, independent of the permutation.
k = 1 and k = 2 correspond to the second and fourth moments. -/
def moment (s : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑' i : ℕ, t⁻¹ * (1 - t⁻¹)^i * stoppedMoment s k (i + 1)

def diffusion (s t : ℝ) : ℝ := moment s 1 t / t

def fourth (s t : ℝ) : ℝ := 1 + Real.sqrt (moment s 2 t) / t

/-- Least upper bound formulation. No default for an unbounded supremum. -/
structure Envelope (D : ℝ → ℝ) (U : ℕ → ℝ) : Prop where
  one : ∀ j, 1 ≤ U j
  bound : ∀ j, ∀ t ∈ Icc 1 (2^j : ℝ), 1 + D t ≤ U j
  least : ∀ j b, 1 ≤ b → (∀ t ∈ Icc 1 (2^j : ℝ), 1 + D t ≤ b) → U j ≤ b

/-- §2. The entry K i corresponds to a strip of width 2^i. -/
structure Resistance (K : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < K i
  finite : Summable fun i => 1 / K i

/-- §3b. A single envelope bounds both observables. -/
def Speed (K : ℕ → ℝ) (D B : ℝ → ℝ) : Prop :=
  ∃ U : ℕ → ℝ, Envelope D U ∧ ∃ C : ℝ, 1 ≤ C ∧
    (∀ j i : ℕ, 2 * i ≤ j → K i ≤ C * U j) ∧
    ∀ j : ℕ, ∀ t ∈ Icc (2^j : ℝ) (2^(j+1)), B t ≤ C * U j

/-- §3a. Band j starts at 2^(j+1), avoiding differentiation at t = 1.
It suffices to sum through band 2*i-1. R may be any upper bound for
K 0 through K i. The additive constant absorbs the first finitely many bands. -/
def Variation (K : ℕ → ℝ) (D B : ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ j, 0 ≤ a j) ∧
    (∀ j, ∀ t ∈ Icc (2^(j+1) : ℝ) (2^(j+2)),
      DifferentiableAt ℝ D t ∧ |t * deriv D t| ≤ a j * B t) ∧
    ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, ∀ i : ℕ, ∀ R : ℝ, 1 ≤ R →
      (∀ k ≤ i, K k ≤ R) →
      ∑ j ∈ Finset.range (2*i), a j ≤ b + ε * (Real.log (i + 1) + Real.log R)

end Toth
