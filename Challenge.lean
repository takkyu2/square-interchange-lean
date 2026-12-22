module

public import Mathlib

/-!
# Random interchange on the square lattice

Fix s first. Subdivide [0,s] into M equal intervals and independently on
every undirected bond and interval take a Poisson count of mean s/M and
that many independent uniform relative times. Only their order is used.
The subdivision controls the construction of a single period. It is
independent of the torus size and the cycle cutoff.
-/

@[expose] public section
noncomputable section

open Classical MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Toth

/-- The square lattice with integer coordinates. -/
abbrev Site := ℤ × ℤ
/-- Base vertex and positive direction, once per undirected edge.
The direction is horizontal for false and vertical for true. -/
abbrev Edge := Site × Bool
/-- A ring count and an infinite list of relative times. Only the first count entries are used. -/
abbrev Clock := ℕ × (ℕ → unitInterval)
/-- One clock on every undirected edge for a single time interval. -/
abbrev Layer := Edge → Clock
/-- Independent time layers, of which only the first `pieces s` form the period at time s. -/
abbrev Sample := ℕ → Layer
/-- An edge and the index of a ring on that edge within one layer. -/
abbrev Tick := Edge × ℕ

/-- Number of equal time intervals. It depends only on the fixed time s. -/
def pieces (s : ℝ) : ℕ := ⌈8 * s⌉₊ + 1

/-- Poisson mean on one edge during one interval, s divided by `pieces s` for s > 0. -/
def rate (s : ℝ) : ℝ≥0 := (s / pieces s).toNNReal

/-- The Poisson count and the independent sequence of uniform times on the unit interval. -/
def clockLaw (s : ℝ) : Measure Clock :=
  (poissonMeasure (rate s)).prod (Measure.infinitePi fun _ : ℕ => volume)

/-- Independent copies of the same clock over all edges in one interval. -/
def layerLaw (s : ℝ) : Measure Layer := Measure.infinitePi fun _ => clockLaw s

/-- Product of the time layers, with no tilt by cycle counts or lengths. -/
def law (s : ℝ) : Measure Sample := Measure.infinitePi fun _ => layerLaw s

/-- Lower representative for the centered interval of L+3 consecutive integers. -/
def lo (L : ℕ) : ℤ := -(((L + 3) / 2 : ℕ) : ℤ)
/-- Last representative in one coordinate of a square torus, including both endpoints. -/
def hi (L : ℕ) : ℤ := lo L + L + 2

/-- One bond for each representative vertex and each of the two positive directions. -/
def bonds (L : ℕ) : Finset Edge :=
  let I := Finset.Icc (lo L) (hi L)
  (I ×ˢ I) ×ˢ Finset.univ

/-- One positive step in the cyclic interval of representatives. -/
def nextCoord (L : ℕ) (z : ℤ) : ℤ := if z = hi L then lo L else z + 1

/-- The other endpoint of a bond, with wraparound in the chosen coordinate. -/
def endpoint (L : ℕ) (e : Edge) : Site :=
  if e.2 then (e.1.1, nextCoord L e.1.2) else (nextCoord L e.1.1, e.1.2)

/-- All rings on F in one time layer. Each occurrence keeps its within-edge index. -/
def ticks (F : Finset Edge) (c : Layer) : Finset Tick :=
  F.biUnion fun e => (Finset.range (c e).1).image fun i => (e, i)

/-- Lexicographic tie rule, also defined on simultaneous rings. -/
def key (c : Layer) (t : Tick) : unitInterval ×ₗ ℤ ×ₗ ℤ ×ₗ Bool ×ₗ ℕ :=
  toLex ((c t.1).2 t.2, toLex (t.1.1.1, toLex (t.1.1.2, toLex (t.1.2, t.2))))

/-- The order on distinct ring labels induced by their time and the tie rule. -/
@[instance_reducible] def tickOrder (c : Layer) : LinearOrder Tick :=
  LinearOrder.lift' (key c) (by
    intro a b h
    let restore : unitInterval ×ₗ ℤ ×ₗ ℤ ×ₗ Bool ×ₗ ℕ → Tick := fun k =>
      let x := ofLex (ofLex k).2
      let y := ofLex x.2
      let z := ofLex y.2
      (((x.1, y.1), z.1), z.2)
    exact congrArg restore h)

/-- All ring labels on F, in increasing time order with deterministic tie breaking. -/
def word (F : Finset Edge) (c : Layer) : List Tick :=
  letI : LinearOrder Tick := tickOrder c
  (ticks F c).sort (fun a b => (tickOrder c).le a b)

/-- Track x through the transpositions in w from left to right, using endpoints given by f. -/
def run (f : Edge → Site) (w : List Tick) (x : Site) : Site :=
  w.foldl (fun y t => Equiv.swap t.1.1 (f t.1) y) x

/-- Compose the layers in chronological order on the torus of side L+3.
The permutation fixes all vertices outside the representatives. -/
def box (s : ℝ) (L : ℕ) (ω : Sample) (x : Site) : Site :=
  (List.range (pieces s)).foldl
    (fun y i => run (endpoint L) (word (bonds L) (ω i)) y) x

/-- Stabilized image, with an explicit fallback on non-stabilizing inputs.
The target includes almost sure stabilization and bijectivity. -/
def plane (s : ℝ) (ω : Sample) (x : Site) : Site :=
  if h : ∃ y, ∀ᶠ L in atTop, box s L ω x = y then h.choose else x

/-- The point x does not return in any of the first a positive iterates of the same map. -/
def Long (π : Site → Site) (x : Site) (a : ℕ) : Prop :=
  ∀ i < a, π^[i + 1] x ≠ x

/-- The point x does not return under any positive iterate. -/
def InfiniteAt (π : Site → Site) (x : Site) : Prop :=
  ∀ i : ℕ, π^[i + 1] x ≠ x

/-- Probability that the cycle of the origin on the torus of side L+3 has length above a. -/
def torusTail (s : ℝ) (a L : ℕ) : ℝ :=
  (law s).real {ω | Long (box s L ω) 0 a}

/-- Probability of no return to the origin in the first a steps of the plane permutation. -/
def planeTail (s : ℝ) (a : ℕ) : ℝ :=
  (law s).real {ω | Long (plane s ω) 0 a}

/-- Probability that the origin belongs to an infinite cycle of the plane permutation. -/
def theta (s : ℝ) : ℝ := (law s).real {ω | InfiniteAt (plane s ω) 0}

/-- Probability normalization, measurable coordinates, and almost sure bijectivity
with eventual agreement of all fixed iterates in the same sample. -/
def Construction (s : ℝ) : Prop :=
  IsProbabilityMeasure (law s) ∧
  (∀ x, Measurable (fun ω => plane s ω x)) ∧
  (∀ᵐ ω ∂law s, Function.Bijective (plane s ω) ∧
    ∀ x n, ∀ᶠ L in atTop, (box s L ω)^[n] x = (plane s ω)^[n] x)

/-- First let the side tend to infinity through all integers for each fixed cutoff a.
Next let a tend to infinity in the plane. -/
def Limits (s : ℝ) : Prop :=
  (∀ a, Tendsto (torusTail s a) atTop (𝓝 (planeTail s a))) ∧
  Tendsto (planeTail s) atTop (𝓝 (theta s))

/-- Construction and both limits, zero density of infinite cycles, and zero probability
that any vertex belongs to an infinite cycle. -/
def Absence (s : ℝ) : Prop :=
  Construction s ∧ Limits s ∧ theta s = 0 ∧
  (law s) {ω | InfiniteAt (plane s ω) 0} = 0 ∧
  (law s) {ω | ∃ x, InfiniteAt (plane s ω) x} = 0 ∧
  Tendsto (planeTail s) atTop (𝓝 0)

/-- For every fixed real time s > 0, almost surely every cycle is finite.
The event of probability one is allowed to depend on s. -/
def TothConjecture : Prop := ∀ s : ℝ, 0 < s → Absence s

theorem no_infinite_cycles : TothConjecture := by sorry

end Toth

namespace Toth

namespace Slots

def time (c : Layer) (t : Tick) : unitInterval := (c t.1).2 t.2

def edgeWord (F : Finset Edge) (c : Layer) := (word F c).map Prod.fst

end Slots

namespace Period

open Slots

/-- Read the first n time intervals, forgetting the within-edge serial numbers. -/
def ordered (F : Finset Edge) (n : ℕ) (ω : Sample) :=
  (List.range n).flatMap (fun i => edgeWord F (ω i))

/-- Apply the list of transpositions from left to right. -/
def transact (f : Edge → Site) (w : List Edge) (x : Site) :=
  w.foldl (fun y e => Equiv.swap e.1 (f e) y) x

end Period

namespace Torus

def sites (L : ℕ) : Finset Site :=
  Finset.Icc (lo L) (hi L) ×ˢ Finset.Icc (lo L) (hi L)

def adjacent (L : ℕ) (x y : Site) : Prop :=
  (x.1 = y.1 ∧ (|x.2-y.2| = 1 ∨ |x.2-y.2| = (L:ℤ)+2)) ∨
  (x.2 = y.2 ∧ (|x.1-y.1| = 1 ∨ |x.1-y.1| = (L:ℤ)+2))

def joins (L : ℕ) (e : Edge) (x y : Site) : Prop :=
  e ∈ bonds L ∧ ((e.1 = x ∧ endpoint L e = y) ∨ (e.1 = y ∧ endpoint L e = x))

/-- The orbit within the chosen torus representatives, including its initial site. -/
def cycleSet (L : ℕ) (f : Site → Site) (x : Site) : Finset Site :=
  (sites L).filter fun y => ∃ n : ℕ, f^[n] x = y

/-- The image removes duplicate orbits before taking their sizes. -/
def cycles (L : ℕ) (f : Site → Site) : Finset (Finset Site) :=
  (sites L).image (cycleSet L f)

/-- Nonincreasing lengths. Distinct cycles of the same size retain their multiplicity. -/
def rankedLengths (L : ℕ) (f : Site → Site) : List ℕ :=
  ((cycles L f).val.map Finset.card).sort (· ≥ ·)

/-- Rank one is the largest cycle. Extend the list by zero outside its range. -/
def lengthAt (L : ℕ) (f : Site → Site) (i : ℕ) : ℕ :=
  if i = 0 then 0 else ((rankedLengths L f)[i-1]?).getD 0

/-- The fraction of the torus in the cycle of rank i. -/
def rankedFraction (L : ℕ) (f : Site → Site) (i : ℕ) : ℝ :=
  (lengthAt L f i : ℝ) / (sites L).card

/-- Fraction of vertices that fail to return in the first a positive iterates. -/
def longFraction (L : ℕ) (f : Site → Site) (a : ℕ) : ℝ :=
  (((sites L).filter fun x => Long f x a).card : ℝ) / (sites L).card

end Torus

/-- Ioffe and Tóth, Conjecture 1(i), equation (10), in dimension two.
The torus has side L+3 and volume (L+3)². The initial permutation is the identity. -/
def IoffeTothEq10 : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ i : ℕ, 1 ≤ i → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L : ℕ => (law s).real
      {ω | ε ≤ Torus.rankedFraction L (box s L ω) i}) atTop (𝓝 0)

/-- The total fraction of vertices in cycles longer than a diverging cutoff
converges to zero in mean and in probability, at each fixed nonnegative time. -/
def VanishingLongCycleMass : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
    (∀ L, Integrable (fun ω => Torus.longFraction L (box s L ω) (a L)) (law s)) ∧
    Tendsto (fun L => ∫ ω, Torus.longFraction L (box s L ω) (a L) ∂law s) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun L => (law s).real
      {ω | ε ≤ Torus.longFraction L (box s L ω) (a L)}) atTop (𝓝 0)

/-- The finite graphs and clocks, the law and action of ordered swaps, the
normalization of the ranked partition, and the link to the plane model. -/
def ModelFaithfulness : Prop :=
  (∀ L : ℕ, (Torus.sites L).card = (L+3)^2 ∧ (bonds L).card = (L+3)^2 * 2 ∧
    (∀ x ∈ Torus.sites L, ∀ y ∈ Torus.sites L,
      Torus.adjacent L x y ↔ ∃! e, Torus.joins L e x y) ∧
    ∀ s ω, Function.Bijective (box s L ω) ∧ ∀ x ∉ Torus.sites L, box s L ω x = x) ∧
  (∀ L, law 0 {ω | box 0 L ω ≠ id} = 0) ∧
  (∀ s L ω, (Torus.rankedLengths L (box s L ω)).Pairwise (· ≥ ·) ∧
    (∀ k ∈ Torus.rankedLengths L (box s L ω), 0 < k) ∧
    (Torus.rankedLengths L (box s L ω)).sum = (L+3)^2 ∧
    ∀ x ∈ Torus.sites L, ∀ a, Long (box s L ω) x a ↔
      a < (Torus.cycleSet L (box s L ω) x).card) ∧
  (∀ s L (P : (Site → Site) → Prop), MeasurableSet {ω | P (box s L ω)}) ∧
  ∀ s : ℝ, 0 < s →
    MeasurePreserving (fun ω : Sample => fun e => ∑ i ∈ Finset.range (pieces s), (ω i e).1)
      (law s) (Measure.infinitePi fun _ : Edge => poissonMeasure s.toNNReal) ∧
    law s {ω | ¬ ∀ i, Function.Injective (Slots.time (ω i))} = 0 ∧
    (∀ L, (∀ ω e, e ∈ Period.ordered (bonds L) (pieces s) ω → e ∈ bonds L) ∧
      (∀ w : List Edge, (∀ e ∈ w, e ∈ bonds L) →
        (law s).real {ω | Period.ordered (bonds L) (pieces s) ω = w} =
          Real.exp (-((bonds L).card:ℝ)*s) * s^w.length / w.length.factorial) ∧
      ∀ ω x, box s L ω x =
        Period.transact (endpoint L) (Period.ordered (bonds L) (pieces s) ω) x) ∧
    Construction s ∧ Limits s

theorem ioffe_toth_eq10 : IoffeTothEq10 := by sorry

theorem vanishing_long_cycle_mass : VanishingLongCycleMass := by sorry

theorem model_faithfulness : ModelFaithfulness := by sorry

end Toth
