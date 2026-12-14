# dyadic-directions-lean

**A dyadic-direction alternative for sum-free sets of reals.** [Solution.lean](Solution.lean) proves `E949.avoidance_or_dyadic_cover` in Lean 4.36.0. For every sum-free subset $S$ of the reals, at least one of the following holds:

1. There is a set $A$ of cardinality continuum such that $A$ and $A+A$ are both disjoint from $S$.
2. There is a single subfield $H$ of cardinality less than the continuum such that each additive coset $x+H$ contains a direction supporting continuum many dyadic segments in $S\cap(-S)$.

The second alternative is a necessary condition for failure of the first. This is **not** a proof or refutation of [Erdős Problem 949](https://www.erdosproblems.com/949) itself.

## What the alternative tests

Write $\kappa=2^{\aleph_0}$, $R=S\cap(-S)$, and let $D$ consist of the real numbers $d$ for which $\kappa$ different points $z$ satisfy

```math
z+td\in R\qquad(t\in[0,1]\cap\mathbb{Z}[1/2])
```

A set $A$ is **good** if both $A$ and $A+A$ miss $S$, with repeated summands permitted. The theorem says that if there is no good set of size $\kappa$, then $D+H=\mathbb{R}$ for a single subfield $H$ of size less than $\kappa$. Equivalently, $D$ maps onto the entire additive quotient $\mathbb{R}/H$. The sign, every interpolation depth, and both endpoints use the same starting point. The family of starting points may vary with $d$. The zero coset allows $d=0$; every other coset requires a nonzero direction. No interpolation beyond dyadic parameters and no exclusivity of the two alternatives is claimed.

This yields a test in infinitary additive combinatorics. To rule out a counterexample, it suffices to find, for each such $H$, a coset containing no direction of this kind. Even $\kappa$ many qualifying directions could in principle be confined to a subspace of codimension $\kappa$; the conclusion rules that out. In fact, if $U$ is any rational subspace containing $H$ and $|U|>|H|$, then **every** coset of $U$ has $|U|$ qualifying directions. It splits into $|U|$ different cosets of $H$, each contributing a direction. This last observation is a consequence of the displayed covering, not an additional declaration submitted for comparison.

## Where the argument differs from earlier results

The first branch is the [avoidance question of Erdős](https://www.erdosproblems.com/949), without the separate Sidon condition. [Dominik-O22](https://github.com/Dominik-O22/erdos949-regular/blob/5af72c59bdfd7ffc9d4456bb90699fb93e0ef9c6/docs/zfc.md) and [Davis and GPT-6.2 Astra](https://github.com/1337isnot1337/solved-conjectures/blob/d4cdca6f6bc931bab1eb0ff5ad406ff65bf37253/research/bounty-continuation-2026-11-21/erdos949/regular-cardinal.md) give prior regular-cardinal results. The Lean proof here implements a separate regular-case argument and uses no regularity assumption in its final statement.

Two earlier results in that collection identify different aspects of a possible obstruction:

* [The symmetric-part theorem](https://github.com/1337isnot1337/solved-conjectures/blob/d4cdca6f6bc931bab1eb0ff5ad406ff65bf37253/research/erdos-949-sum-free-avoidance/SYMMETRIC-PART.md) covers by the points of $R$ up to small shifts. It does not state the covering by directions $D$.
* [Repeated differences, Theorem 2](https://github.com/1337isnot1337/solved-conjectures/blob/41ef8c2e70b8465a9bf38cce8c6920c17c0c809c/research/erdos-949-sum-free-avoidance/RECURRENT-DIFFERENCES.md) gives an endpoint set that survives a repeated deletion test. Its interpolated points need only be in $S$. The theorem compared here asks instead for directions in every coset, with all interpolated points in $R$. It does not assert that deletion theorem or claim to subsume all its conclusions.

The proof combines bounded-rank hitting, two reflected incidence conditions and a two-coordinate counting argument. It adapts the [singular block](https://github.com/1337isnot1337/solved-conjectures/blob/d4cdca6f6bc931bab1eb0ff5ad406ff65bf37253/research/erdos-949-sum-free-avoidance/SINGULAR-BLOCKS.md), [scale comparison](https://github.com/1337isnot1337/solved-conjectures/blob/d4cdca6f6bc931bab1eb0ff5ad406ff65bf37253/research/erdos-949-sum-free-avoidance/PAIR-DIFFERENCES.md) and [bounded-section](https://github.com/1337isnot1337/solved-conjectures/blob/d4cdca6f6bc931bab1eb0ff5ad406ff65bf37253/research/erdos-949-sum-free-avoidance/GRID.md) methods in those investigations. [Neroli's earlier preprint](https://doi.org/10.5281/zenodo.25158089) addresses relative independence of the original question. No forcing construction, consistency argument or external mathematical result is assumed by the Lean proof of this alternative. It does not settle the first branch alone, prove its negation or formalize the independence claim. Historical priority for this structural formulation is unknown.

## Proof outline keyed to Solution.lean

**Regular continuum.** Assume no good set has size $\kappa$. Call $y$ safe when $y,2y\notin S$. In a set of $\kappa$ safe points, some point has $\kappa$ neighbors under the relation $y+y'\in S$: otherwise a maximal good set and all its neighborhoods together have size below $\kappa$ by regularity. On a domain of size $\kappa$, for a positive slope $p$, applying this observation to $p(x+m)$ allows one to restrict to a domain of the same size where either $p(x+m)$, $2p(x+m)$, or $p(x+2m+z)$ lies in $S$, the last for one fixed earlier $z$.

Equal-slope constraints exclude dyadic fractions of their directed displacement from $S$: otherwise the fixed-direction midpoint argument below contradicts sum-freeness. Thus comparing two constraints whose slopes have dyadic ratio at most one forces a midpoint offset at the larger slope or its double. Comparing three equally spaced offsets with a sufficiently large common power of two gives three new constraints at just two possible slopes. Two agree, excluding any prescribed positive integral multiple of the original displacement. These steps (`Regular.dyadic_center`, `Regular.amplify`, `Regular.cross_difference`) exclude a safe positive integral dilation of a continuum-sized subset of $S$. But the branch argument gives $|S|=\kappa$, and for each $s\in S$ at least one of $2s,3s,5s$ is safe. If the first two fail, $4s,6s\in S$ and both $5s=s+4s$ and $10s=4s+6s$ miss $S$. Finite thinning gives the contradiction.

**Singular continuum.** Continue to assume nonattainment. A domain is *bounded* when one cardinal below $\kappa$ bounds all its good subsets; this says nothing by itself about the size of the domain. The key point of `uniform_hitting` is to control the number of chosen centers, their prescribed ranks and the sizes of good subsets left unhit by **one common bound** below $\kappa$. It calls a point $y$ hit by a center $c$ when $c+y\in S$, and builds a maximal chain of good stages where each enlarged stage has size at least the preceding ranks. The union is good, hence small, and the ranks remain bounded. If unhit good subsets were still unbounded, one could append a larger good stage of bounded rank. This would contradict maximality. Taking the supremum of arbitrary small-cardinal bounds over a small set of centers would be invalid at a singular cardinal.

For $a,b\in\mathbb{R}$, consider the cross

```math
C(a,b)=\{u:a+u\in S,\ b-u\in S\}
```

Except for fewer than $\kappa$ points, its translate by $(a-b)/2$ lies in $R$: these translated points lie in the symmetric slice $\{v:h\pm v\in S\}$ with $h=(a+b)/2$, and the part of that slice outside $S$ is good. Reflect to handle the other sign. By `Beta.bad_small`, outside a **bounded** subdomain of $C(a,b)$ each $y$ has an unbounded neighborhood $\{u\in C(a,b):u+y\in S\}$. Such a neighborhood has size $\kappa$ and lies in both $C(a,b)$ and $C(y,b)$. Subtracting the two small exceptional sets leaves $\kappa$ witnesses to

```math
u+(a-b)/2,\quad u+(y-b)/2\in R
```

Thus $(y-a)/2$ is a *popular* direction: it occurs as an endpoint difference in $R$ in $\kappa$ ways (`popular_of_cross_core`).

The local shifts must work globally. Say a set is pair-safe when its sums and their negatives all miss $S$. In `paired_cover`, two applications of ranked hitting, one after reflection, turn cross-by-cross controls into one small family of shifts with uniformly bounded exceptions on the relevant tests. Applied to the symmetric points, the tests are pair-safe sets; applied to twice the popular directions, they are pair-safe sets outside $S$. First, maximality gives a small-shift cover by $S$ (`syndetic_of_counter`), and the symmetric-slice estimate transfers this to $R$ (`both_syndetic`).

Finally, after small shifts of any two coordinates we have $u+v,u-v\in R$. At least one of $u,v$ lies outside $S$ by sum-freeness. That coordinate belongs to the symmetric slice centered at the other coordinate, and the slice is pair-safe. If both original coordinates miss the enlarged family of shifts into twice the popular directions, one lies in a bounded exceptional section of the other. The uniform bound survives taking the union over the small shift choices. For some infinite $\rho<\kappa$ we therefore have a residual set $M$ and sections $F(y)$ of size at most $\rho$, with $x\in F(y)$ or $y\in F(x)$ for any two elements of $M$. Then $|M|\le \rho^+$: if there are $\rho^+$ selected elements of $M$, their sections cover $M$, since otherwise one section contains all the selected elements. Singularity gives $\rho^+<\kappa$. Absorbing these misses into a small subfield and dividing by two gives the direction covering (`plane_transfer`, `popular_both_syndetic`).

**Simultaneous interpolation.** For each fixed $h$, the set $\{v\notin S:v-h,v+h\in S\}$ is good. The analogous defect set for $R$ is contained in the union of this set and its negative. For a fixed direction, the missing-midpoint obstructions at all dyadic depths are covered by countably many translates of such sets. Their union has size less than $\kappa$ because the continuum has uncountable cofinality. Hence a popular direction supports $\kappa$ starting points at every depth simultaneously (`DyadicCover.popular_iff`).

## Reproducing the proof

The toolchain and dependencies are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). With Git and Elan installed, run from the project root:

```sh
lake exe cache get --cache-from=master Mathlib.Analysis.Real.Cardinality Mathlib.SetTheory.Cardinal.Regular Mathlib.SetTheory.Cardinal.Subfield Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build Challenge Solution
printf '%s\n' 'import Solution' '#print axioms E949.avoidance_or_dyadic_cover' | lake env lean --stdin
```

[Challenge.lean](Challenge.lean) states the target with one deliberate `sorry`. The proof in [Solution.lean](Solution.lean) does not import the challenge and has no admissions. The local build reported only `propext`, `Classical.choice` and `Quot.sound` for the theorem. The two fully elaborated type printouts matched. [comparator.json](comparator.json) specifies the comparison target; these local checks are not an external Comparator run or a registry endorsement.

## Credits and methods

Evyavan Choudhary is the project author and responsible maintainer. He chose the objective and directed the work. OpenAI research agents (configured model `gpt-6.3-astra`) developed the arguments, wrote the Lean implementation and explanatory text, investigated prior work and performed internal checks. This is a source-based, AI-assisted formalization. No manual line-by-line verification or external peer review is claimed.

The reference formulation is due to the [Formal Conjectures Authors (2025)](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/949.lean#L40). See also [Solitude1312’s R3 and H1, crediting @jangsa](https://github.com/lefttosolve2/open-math-agents/pull/180209) and [MBimrose’s H2](https://github.com/lefttosolve2/open-math-agents/pull/237884). The attribution to Cinna Davis and GPT-6.2 Astra follows the [collection’s preferred citation](https://github.com/1337isnot1337/solved-conjectures/blob/d4cdca6f6bc931bab1eb0ff5ad406ff65bf37253/CITATION.cff), not a claim about the authorship of each individual note. References to Codex in the Lean comments concern repository curation. [formalization.yaml](formalization.yaml) records the sources, related formalizations, scope and review status.

## License

These project files are released under the [Apache License 2.0](LICENSE). External sources and dependencies retain their own terms.
