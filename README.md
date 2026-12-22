# Absence of Infinite and Macroscopic Cycles in Random Interchange on the Square Lattice

Consider the random interchange process (random stirring) on $\mathbb Z^2$,
where each undirected nearest-neighbor edge carries an independent rate-one
Poisson clock, and whenever a clock rings, the labels at its endpoints are
swapped. Fix a finite time $s > 0$ and let $\pi_s$ be the random permutation
obtained by applying the swaps in chronological order over $[0, s]$.

**Almost surely, every cycle of $\pi_s$ is finite** (the full-measure event
may depend on $s$). Here the cycle of a vertex $x$ is its orbit under
iterating the **same** realization of $\pi_s$, without resampling the clocks
between iterates.

For a permutation $\pi$, write $\ell_x = \inf\{m \ge 1 : \pi^m(x) = x\}$
(with $\inf\varnothing = \infty$). Let $\Pr_s$ denote the law of $\pi_s$ on
$\mathbb Z^2$, and let $\Pr_{s,n}$ denote the corresponding law at time $s$
on the $n \times n$ square torus, starting from the identity permutation. The
main theorem includes the iterated limit

$$
\theta(s) = \Pr_s(\ell_0 = \infty)
= \lim_{a \to \infty} \lim_{L \to \infty} \Pr_{s, L+3}(\ell_0 > a) = 0,
$$

where the inner limit runs over **all integer side lengths** $L + 3 \ge 3$
with the cutoff $a \in \mathbb N$ held fixed, and the outer limit then sends
$a \to \infty$.

[Statement](Challenge.lean#L154) · [Proof](Solution.lean#L1397) ·
[Verification](docs/Verification.md) · [Verification log](docs/verified.txt) ·
[Citation](CITATION.cff)

## Verified theorems

The main result is `Toth.no_infinite_cycles : Toth.TothConjecture`.
Altogether, [comparator.json](comparator.json) specifies four theorems in the
`Toth` namespace checked by Lake Comparator; each entry in the first column
links to an independent statement in `Challenge.lean`, and all four proofs
share the same rate-one interchange model.

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`no_infinite_cycles`](Challenge.lean#L154) | For each fixed $s > 0$, the infinite-volume permutation on $\mathbb Z^2$ almost surely has only finite cycles, and the iterated limit above holds. | [Plane theorem](Solution.lean#L1397) |
| [`ioffe_toth_eq10`](Challenge.lean#L262) | For each fixed $s \ge 0$, rank $i \ge 1$, and $\varepsilon > 0$, the probability that the $i$-th largest cycle occupies at least a fraction $\varepsilon$ of the torus vertices tends to zero as $L \to \infty$. | [Equation (10)](Toth/Publication.lean#L477) |
| [`vanishing_long_cycle_mass`](Challenge.lean#L264) | For each fixed $s \ge 0$ and every diverging sequence of cutoffs $a_L \to \infty$, the fraction of vertices in cycles longer than $a_L$ tends to zero in mean and in probability. | [Total fraction](Toth/Publication.lean#L459) |
| [`model_faithfulness`](Challenge.lean#L266) | Verifies that the torus graph, independent Poisson ring counts, chronologically ordered swaps, ranked cycle partition, infinite-volume construction, and thermodynamic limits satisfy the [model specification](Challenge.lean#L238). | [Model theorem](Toth/Publication.lean#L501) |

## Reading the specification

The [plane conjecture](Challenge.lean#L152) quantifies over all $s > 0$. In
particular, [`Absence`](Challenge.lean#L144) asserts that almost surely
**no** vertex lies on an infinite cycle (not merely the origin).

| Component | Meaning |
| --- | --- |
| [Sites, edges, and clocks](Challenge.lean#L24) | Each lattice site is paired with one horizontal and one vertical outgoing edge, giving a unique representative for every undirected nearest-neighbor bond. |
| [Time subdivision](Challenge.lean#L38) and [product law](Challenge.lean#L51) | The interval $[0, s]$ is divided into $M = \lceil 8s \rceil + 1$ equal layers. Independently across all edges and layers, each edge receives a Poisson ring count of mean $s/M$ together with independent uniform relative times on $[0, 1]$, with no reweighting by cycle counts (unit cycle weight). |
| [Bonds](Challenge.lean#L59) and [finite permutation](Challenge.lean#L100) | On a centered box of side length $L + 3$, each positive unit step wraps periodically across the boundary. Swaps on the torus bonds are applied in chronological order, while all sites outside the box are fixed. |
| [Plane permutation](Challenge.lean#L106) and [construction](Challenge.lean#L130) | Each site is mapped to its eventual image under the coupled finite-box permutations as $L \to \infty$, defaulting to the identity when stabilization fails so that `plane` is total. The proof establishes almost-sure stabilization, coordinatewise measurability, and almost-sure bijectivity. |
| [Return events](Challenge.lean#L110) and [limits](Challenge.lean#L138) | A cycle has length greater than $a$ if and only if none of the first $a$ positive iterates returns to its starting point. |

On a single probability-one event (depending on $s$), for every vertex
$x \in \mathbb Z^2$ and every $n \in \mathbb N$, the $n$-th iterates of the
torus and plane permutations agree for all sufficiently large $L$. The
required torus size may depend on the sample, the vertex $x$, and $n$, so
stabilization is pointwise rather than uniform.

The fourth target, `model_faithfulness`, combines
[`period_clocks`](Solution.lean#L218), [`torus_geometry`](Solution.lean#L238),
[`torus_word_law`](Solution.lean#L229), and
[`thermodynamic`](Solution.lean#L214), along with the $s = 0$ almost-sure
identity law, ranked-cycle partition properties, and measurability of
finite-volume events. Over one full period, the total ring counts on distinct
edges are independent Poisson random variables of mean $s$, and almost surely
all clock timestamps within each layer are distinct (so ties occur with
probability zero). The square torus has $(L+3)^2$ vertices, $2(L+3)^2$
undirected bonds, and a unique bond for each neighboring pair; its
permutation is bijective and fixes every site outside the box of torus
representatives.

## How the plane proof works

Suppose for contradiction that $\theta(s) > 0$. Consider two vertical walls
at horizontal distance $n$, and track rightward departures from a fixed site
on the left wall during one period $[0, s]$, counting those trajectories that
reach the right wall before returning to the left (continuing through
subsequent periods of the same ring configuration as needed). Writing $h_n$
for the expected number of such crossings and $K_i = 2^i h_{2^i}$ for the
dyadic conductances, the proof derives incompatible lower and upper bounds on
this **same** sequence $(K_i)$:

1. **Closing paths into cycles.** Local exchanges join crossings in opposite
   directions to form closed cycles. The resulting lower bounds on finite
   cycles across annuli, combined with bounded overlap across scales, imply
   that $K_i > 0$ for all $i$ and $\sum_i 1/K_i < \infty$.
2. **Stopping at the first return.** For $t \ge 1$, let $G_t$ be an
   independent geometric random variable on the positive integers with mean
   $t$, and set $X(t) = \pi_s^{\min(G_t, \ell_0)}(0)$ and
   $D(t) = \mathbb E\lVert X(t)\rVert^2 / t$. The fast-crossing estimate
   bounds both $K_i$ and a normalized fourth moment in terms of the running
   supremum of $1 + D$. Placing independent marks at lattice sites with
   probability $1/t$ then provides control over how $D(t)$ varies across
   successive dyadic time intervals.
3. **Contradiction.** Together, these moment estimates yield a linear upper
   bound $K_i \le A(i + 1)$ for a constant $A < \infty$ independent of $i$.
   Comparing reciprocals with the harmonic series contradicts
   $\sum_i 1/K_i < \infty$. Thus $\theta(s) = 0$, and translation invariance
   together with the countability of $\mathbb Z^2$ extends the almost-sure
   finiteness of cycles from the origin to all vertices simultaneously.

To see where the linear bound enters, let
$U_j = 1 + \sup_{1 \le t \le 2^j} D(t)$. The
[speed estimate](Toth/Profiles.lean#L44) provides a constant $C \ge 1$ such
that $R = C U_{2i+1}$ bounds $K_0, \ldots, K_i$. Combining the
[variation estimate](Toth/Profiles.lean#L52) with the
[logarithmic envelope bound](Toth/Critical.lean#L62) yields, for every
$\varepsilon > 0$,

$$
\log R \le b_\varepsilon + C\varepsilon\bigl(\log(i+1) + \log R\bigr),
$$

where $b_\varepsilon$ is independent of $i$. Setting $\varepsilon = 1/(2C)$,
moving the $\log R$ term to the left-hand side, and exponentiating produces
the required linear bound $K_i \le R \le A(i+1)$. The dyadic widths and
auxiliary times are internal to the proof and impose no restriction on the
sequence of torus side lengths in the theorem.

### Where to find each step

* [PeriodLaw](Toth/PeriodLaw.lean#L71) establishes the joint Poisson count
  law over one period, while [PeriodWords](Toth/PeriodWords.lean#L93) and
  [`torus_word_law`](Solution.lean#L229) identify the distribution of each
  ordered edge word and the permutation it generates (a specified word of
  length $k$ on an edge set $F$ has probability $e^{-|F|s} s^k / k!$).
  [TorusEdges](Toth/TorusEdges.lean#L108) verifies that every neighboring
  pair on the torus is represented by a unique bond.
* [Stabilization](Toth/Stabilization.lean#L166) constructs the plane
  permutation layer by layer; [`volume_limit`](Toth/Limits.lean#L32) and
  [`cutoff_limit`](Toth/Limits.lean#L51) prove the two limits in order, and
  [Translation](Toth/Translation.lean#L146) passes from the origin to the
  countable union over all sites.
* [Flux](Toth/Flux.lean#L151) defines the direction-averaged flux,
  [Frame](Toth/Frame.lean#L229) identifies it with the crossing intensity in
  each lattice direction, and [`crossing_lower`](Solution.lean#L265) proves
  positivity of the flux and divergence of the conductance $n h_n \to \infty$.
  [`annular_closing`](Solution.lean#L1192) and
  [`Closing.resistance`](Toth/Annulus.lean#L111) then deduce reciprocal
  summability $\sum_i 1/K_i < \infty$.
* [Profiles](Toth/Profiles.lean#L28) defines the stopped moments and the
  three main estimates (`Resistance`, `Speed`, and `Variation`), while
  [`full_speed_bridge`](Solution.lean#L1234),
  [`Bridge.rapid`](Toth/Bridge.lean#L125), and
  [`speed_of_fast`](Solution.lean#L275) supply the speed estimate.
* [`marked_displacements`](Solution.lean#L305) links independent site marking
  to the geometric stopping rule, [UniformFees](Toth/UniformFees.lean#L107)
  bounds the cost of repairing multiple paths simultaneously, and
  [RankLevels](Toth/RankLevels.lean#L63) and
  [ArcLevels](Toth/ArcLevels.lean#L39) compare tail events above each level;
  [FeeTotal](Toth/FeeTotal.lean#L74) and
  [PairIntegrals](Toth/PairIntegrals.lean#L33) then integrate these bounds.
* [`uniform_pairs`](Toth/UniformPairs.lean#L33) provides a common set of
  constants for both comparisons,
  [`via_uniform_pairs`](Solution.lean#L1292) combines them with the
  marked-pair access estimate, [`incompatible`](Toth/Critical.lean#L88)
  derives the contradiction, and the [final theorem](Solution.lean#L1397)
  assembles the unconditional proof of `Toth.no_infinite_cycles`.

## From the plane to ranked cycles on the torus

Write $V = (L + 3)^2$ for the number of torus vertices. The
[cycle sets](Challenge.lean#L195) are the distinct orbits of the finite
permutation, each counted once, and we
[sort their lengths](Challenge.lean#L203) in nonincreasing order, counting
repeated lengths with multiplicity. The
[partition proof](Toth/Publication.lean#L103) verifies that these lengths are
positive and sum to $V$. For each rank $i \ge 1$, the
[ranked fraction](Challenge.lean#L211) $p_i$ divides the $i$-th largest cycle
length by $V$, with $p_i = 0$ whenever $i$ exceeds the number of cycles.

Let $Y_{L,a}$ denote the [fraction of vertices](Challenge.lean#L215) in cycles
longer than $a$, which are detected precisely by the
[return test](Toth/Publication.lean#L154). Translating the torus
[preserves the ordered word law](Toth/Publication.lean#L319) and
[conjugates the permutation](Toth/Publication.lean#L251), so every vertex has
the [same return-time tail as the origin](Toth/Publication.lean#L330).
Averaging the indicator functions over all $V$ vertices gives the
[finite-volume identity](Toth/Publication.lean#L355)

$$
\mathbb E_s[Y_{L,a}] = \Pr_{s,L+3}(\ell_0 > a).
$$

For $s > 0$, choose a fixed cutoff $a$ at which the limiting plane tail
$\Pr_s(\ell_0 > a)$ is arbitrarily small; by the fixed-cutoff volume limit,
the torus tail $\Pr_{s,L+3}(\ell_0 > a)$ is also small for all sufficiently
large $L$. Because any diverging sequence $a_L \to \infty$ eventually
satisfies $a_L \ge a$, monotonicity in the cutoff yields
[convergence at the moving cutoff](Toth/Publication.lean#L396) without
interchanging the two limits. At $s = 0$, the torus permutation is almost
surely the [identity](Toth/Publication.lean#L372), whose cycles are all
singletons. Consequently, $\mathbb E_s[Y_{L, a_L}] \to 0$ for every fixed
$s \ge 0$, and Markov's inequality implies convergence in probability.

For any $\varepsilon > 0$, choose $a_L = \lfloor \varepsilon V / 2 \rfloor$.
Whenever $p_i \ge \varepsilon$, the $i$-th largest cycle has length at least
$\varepsilon V > a_L$, so
[every vertex in that cycle contributes](Toth/Publication.lean#L141) to
$Y_{L, a_L}$, giving $Y_{L, a_L} \ge p_i \ge \varepsilon$. Hence, for every
fixed $i \ge 1$ and $s \ge 0$,

$$
\Pr_{s,L+3}(p_i \ge \varepsilon)
\le \Pr_{s,L+3}(Y_{L,a_L} \ge \varepsilon) \longrightarrow 0.
$$

This proves [equation (10)](Challenge.lean#L222), while the
[total-fraction theorem](Challenge.lean#L229) also covers diverging cutoffs
that grow more slowly than the volume.

## Scope and background

The plane theorem holds for each fixed $s \in (0, \infty)$ individually. It
does not assert a single probability-one event valid simultaneously for all
$s > 0$, nor does it establish exponential tail bounds for cycle lengths or
treat weighted loop models.

* **B. Tóth (1993)**, *Improved lower bound on the thermodynamic pressure of
  the spin 1/2 Heisenberg ferromagnet*, Lett. Math. Phys. **28**, 75–84
  ([DOI](https://doi.org/10.1007/BF00739568),
  [mp_arc 93-62](https://web.ma.utexas.edu/mp_arc-bin/mpa?yn=93-62)):
  introduces the random-stirring representation for the Heisenberg
  ferromagnet (cited here for historical context).
* **D. Ioffe and B. Tóth (2019)**, *Split-and-Merge in Stationary Random
  Stirring on Lattice Torus* ([arXiv:1909.06188](https://arxiv.org/abs/1909.06188)):
  formulates [Section 1.6, Conjecture 1(i), equation (10)](https://arxiv.org/pdf/1909.06188#page=7)
  for the [ranked cycle fractions](https://arxiv.org/pdf/1909.06188#page=3)
  (normalized by the number of vertices, denoted $N$ there and $V$ here),
  starting from the identity permutation with unit rate per edge. Theorem
  [`ioffe_toth_eq10`](Challenge.lean#L262) proves part (i) of this conjecture
  in two dimensions.

Neither reference is assumed as an external dependency: every mathematical
claim above is proved directly in Lean 4, while
[docs/Verification.md](docs/Verification.md) records the local build and
replay checks.

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0. From the
repository root, with Git, `elan`, and Python 3.10 or newer installed, run:

```sh
python3 -B scripts/check.py --manifest
LEAN_NUM_THREADS=1 lake exe cache get
./scripts/compare.sh
./scripts/verify.sh
```

[Challenge.lean](Challenge.lean) imports only Mathlib, and each of its four
target theorem statements contains a single intentional `by sorry`
placeholder. The proof entry point [Toth.Publication](Toth/Publication.lean)
imports [Solution](Solution.lean), which is built on an independent
[model](Toth/Model.lean); neither `Toth.Publication` nor any of its
dependencies imports `Challenge.lean`. All proofs are complete and depend
only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
To build just the proof and its dependencies, run
`LEAN_NUM_THREADS=1 lake build Toth.Publication`.

`scripts/verify.sh` performs a single clean build and audits all
declarations, while `scripts/compare.sh` runs Lake Comparator with both the
Lean default kernel and `con-ron --jobs=2 --verified`. See
[docs/Verification.md](docs/Verification.md) for platform requirements,
macOS isolation settings, and measured results.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou
Misaki (Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, the formal proofs and verification
scripts were developed with OpenAI Codex on Lean 4.36.0 and Mathlib v4.36.0.
The checks reported here are a local self-assessment and do not constitute
independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout
(written in the JSON subset of YAML so both YAML parsers and
`scripts/check.py` read it directly), listing the four comparison targets,
sources, and scope. The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight prior to registry submission (requiring the repository
to be public).
