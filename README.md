# GoldenToralCoding

Let F(x, y) = (x + y, x) on the torus ℝ/ℤ × ℝ/ℤ. This Lean library describes the points fixed by the iterate Fᵏ, for every k ≥ 1, by the k-periodic two-sided sequences of zeros and ones without two adjacent ones. We call any two-sided binary sequence without adjacent ones a code. The map to the torus is given by explicit series in the golden ratio. Every nonzero point fixed by Fᵏ has a unique code, which can be read from its orbit using two rectangles. The origin has one k-periodic code for odd k and three for even k. Periods need not be least periods.

## What is proved

A sequence is a function `d : ℤ → Bool`. The golden mean shift `goldenMeanShift` is the set of sequences with d(i+1) = 0 whenever d(i) = 1, and `periodicCodes k` is its subset of sequences with d(i+k) = d(i). Periodicity is Mathlib's `Function.Periodic`, the shift is Mathlib's `SymbolicDynamics.FullShift.shift`, and the set of points fixed by Fᵏ is Mathlib's `Function.ptsOfPeriod fibMap k`. Write φ for `Real.goldenRatio` and ψ for `Real.goldenConj`.

**The map.** For a sequence d put

$$
u = \sum_{n\ge 0} d(n)\,\varphi^{-(n+1)},\qquad
s = \sum_{n\ge 0} d(-1-n)\,(-\varphi^{-1})^{n},\qquad
y = \frac{u+s}{\sqrt5},\qquad x = u-\varphi^{-1}y .
$$

`toralPoint d` is the class of (x, y) in the torus. The numbers u = x + φ⁻¹y and s = φy − x are the coordinates `unstable` and `stable`, which F multiplies by φ and by −φ⁻¹.

| Statement | Declaration |
| --- | --- |
| The shift corresponds to F: `toralPoint (shift 1 d) = fibMap (toralPoint d)`, for every sequence d. | `toralPoint_shift`, `toralPoint_shift_natCast` |
| Every k-periodic sequence goes to a point fixed by Fᵏ, even if it has adjacent ones. | `isPeriodicPt_toralPoint`, `mapsTo_toralPoint` |
| For k ≥ 1 every point fixed by Fᵏ comes from a k-periodic sequence without two adjacent ones. | `surjOn_toralPoint` |
| A sequence d without two adjacent ones goes to the origin if and only if d(i+2) = d(i) for all i. | `toralPoint_eq_zero_iff` |
| There are exactly three such sequences: the zero sequence and the two alternating ones. | `periodic_two_iff` |
| Let k ≥ 1, let d be in `periodicCodes k` and e in `goldenMeanShift`. They go to the same point if and only if d = e or both have period two. | `toralPoint_eq_toralPoint_iff` |
| For k ≥ 1 the sequences in `periodicCodes k` which do not have period two correspond bijectively to the points ≠ 0 fixed by Fᵏ. | `bijOn_toralPoint` |
| For odd k the map from `periodicCodes k` to the points fixed by Fᵏ is bijective. | `bijOn_toralPoint_of_odd` |
| For even k the fibre over the origin consists of the three sequences above, for odd k only of the zero sequence. | `periodicCodes_fiber_zero_of_even`, `periodicCodes_fiber_zero_of_odd` |

For a k-periodic sequence with k ≥ 1, both series can be evaluated from a single period (`future_eq_div_of_periodic`, `past_eq_div_of_periodic`).

$$
(\varphi^k-1)u = \sum_{i=0}^{k-1} d(i)\,\varphi^{k-1-i},\qquad
(1-\psi^k)s = \sum_{i=0}^{k-1} d(i)\,\psi^{k-1-i}.
$$

**Numbers.** Let L₀ = 2, L₁ = 1, Lₙ₊₂ = Lₙ + Lₙ₊₁ be the Lucas numbers (`lucas`). Let A be the matrix with rows (1, 1) and (1, 0), which is the matrix of F (`toMatrixAlgEquiv_fibLinear`). For k ≥ 1:

- `periodicCodes k` is finite and has Lₖ elements (`finite_and_ncard_periodicCodes`).
- The number of points fixed by Fᵏ is finite and equal to |det(Aᵏ − 1)| (`finite_ptsOfPeriod`, `ncard_ptsOfPeriod_eq_natAbs_det`). This is Lₖ − 1 − (−1)ᵏ (`ncard_ptsOfPeriod`), that is Lₖ for odd k and Lₖ − 2 for even k (`ncard_ptsOfPeriod_of_odd`, `ncard_ptsOfPeriod_of_even`).

Moreover Lₖ is the trace of Aᵏ, Lₖ = φᵏ + ψᵏ, and Lₙ₊₁ = fib n + fib (n+2) (`trace_fibMatrix_pow`, `coe_lucas_eq`, `lucas_succ_eq_fib`).

**Two rectangles.** In the coordinates (u, s) consider

- the rectangle with label 0: 0 ≤ u < φ⁻¹ and −1 ≤ s < φ,
- the rectangle with label 1: φ⁻¹ ≤ u < 1 and −1 ≤ s < φ⁻¹.

Every point of the torus has exactly one lift in their union (`existsUnique_mem_domain`, `bijOn_proj_domain`). The digit `digitAt x` is the label of the rectangle that contains this lift, and `itinerary x` is the sequence i ↦ `digitAt (Fⁱ x)`.

- *Reading rule.* If d is a sequence without two adjacent ones and `toralPoint d` ≠ 0 is fixed by Fᵏ for some k ≥ 1, then d is the itinerary of `toralPoint d` (`eq_itinerary_of_isPeriodicPt`). Conversely, if x ≠ 0 is fixed by Fᵏ for k ≥ 1, its itinerary is k-periodic, has no two adjacent ones, and goes to x (`periodic_itinerary`, `itinerary_mem_goldenMeanShift`, `toralPoint_itinerary`).
- *The map on rectangles.* If the lift z of x lies in the open rectangle with label b, the lift of F(x) is F(z) − (b, 0) (`domainLift_fibMap`). The image of the open rectangle with label 0 is 0 < u < 1, −1 < s < φ⁻¹. The translated image of the one with label 1 is 0 < u < φ⁻¹, φ⁻¹ < s < φ (`mem_openRectangle_false_iff`, `mem_openRectangle_true_iff`).

**All points of the torus.** The map `toralPoint` is continuous for the product topology (`continuous_toralPoint`), and its restriction to the closed set `goldenMeanShift` is onto the torus (`surjOn_toralPoint_goldenMeanShift`). So F is a topological factor of the golden mean shift.

**Order and arithmetic.** Suppose d has no adjacent ones and e is any sequence. If they agree at indices 0, …, m − 1 and d(m) = 0, e(m) = 1, then u(d) ≤ u(e), with strict inequality if e has a positive period (`future_le_future_of_first_difference`, `future_lt_future_of_first_difference_of_periodic`). The injectivity also has a purely arithmetic form: for d in `periodicCodes k`, k ≥ 1, and e in `goldenMeanShift`, a bounded integral sequence with x(i+2) = x(i+1) + x(i) − d(i) + e(i) for all i exists only if d = e or both have period two (`eq_or_periodic_two_of_carry`).

## The proof

*Bounds.* If d has no two adjacent ones, then 0 ≤ u ≤ 1 and −1 ≤ s ≤ φ, and the lift (x, y) lies in the closed rectangle with label d(0). The lifts of the shifted sequences are the only bounded solution of z(i+1) = F(z(i)) − (d(i), 0) (`eq_lift_of_bounded`).

*The boundary is avoided.* The sides of the rectangles lie on lines u = c or s = c through integral vectors. Let z be a lift of a point fixed by Fᵏ with k ≥ 1, and suppose that z and an integral vector w have the same coordinate u. Then Fᵏ(z − w) − (z − w) is an integral vector with u = 0. It vanishes since φ is irrational. Since neither eigenvalue of Fᵏ is one, z = w. The same argument applies to s. Hence any lift of a nonzero periodic point that lies in one of the closed rectangles lies in its interior. This applies both to the lift in the fundamental domain and to the lift from a code without adjacent ones.

*Bijectivity.* For a nonzero periodic point x, uniqueness of the lift in the fundamental domain forces d(i) to equal the label of the rectangle of Fⁱ(x). This gives the reading rule and the injectivity. In the other direction the lifts of the orbit of x form a bounded solution of the recursion for the itinerary of x, which gives surjectivity.

*The origin.* The closed rectangles contain only the three integral vectors (0, 0), (1, 0), (0, 1). Following the recursion through them leaves the sequences of period two.

*Counting.* The points fixed by Fᵏ are counted as the cokernel of Aᵏ − 1 on ℤ², with Mathlib's `Submodule.natAbs_det_equiv`. The number of sequences then follows from the bijection.

## Module guide

- [Basic](GoldenToralCoding/Basic.lean): the automorphism, the projection, the eigen-coordinates and the consequences of irrationality.
- [Coding](GoldenToralCoding/Coding.lean): the golden mean shift, the two series, the map to the torus, bounds and the uniqueness of bounded solutions.
- [FundamentalDomain](GoldenToralCoding/FundamentalDomain.lean): the two rectangles and the action of F on them.
- [Periodic](GoldenToralCoding/Periodic.lean): the sequences over the origin and the reading rule for periodic points.
- [Counting](GoldenToralCoding/Counting.lean): Lucas numbers, the determinant and the number of fixed points.
- [Order](GoldenToralCoding/Order.lean): comparison of sequences at the first different digit.
- [Factor](GoldenToralCoding/Factor.lean): continuity and surjectivity on the whole torus.
- [The main module](GoldenToralCoding.lean): the correspondence, the numbers and an example.

## Example

```lean
import GoldenToralCoding

open GoldenToralCoding Function Set

/-- The cube of the automorphism has four fixed points, and different codes give different points. -/
example : (ptsOfPeriod (fibMap : Torus → Torus) 3).ncard = 4 ∧
    InjOn toralPoint (periodicCodes 3) :=
  ⟨ncard_ptsOfPeriod_of_odd (k := 3) (by decide), (bijOn_toralPoint_of_odd (by decide)).injOn⟩

/-- The fourth power has five fixed points, but there are seven codes. -/
example : (ptsOfPeriod (fibMap : Torus → Torus) 4).ncard = 5 ∧ (periodicCodes 4).ncard = 7 :=
  ⟨ncard_ptsOfPeriod_of_even (k := 4) (by decide) (by decide),
    ncard_periodicCodes (k := 4) (by decide)⟩

/-- The sequence with ones at the multiples of three is the code of the point `(1/2, 1/2)`. -/
example : toralPoint (fun i ↦ decide (3 ∣ i)) =
    (((1 / 2 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)) :=
  toralPoint_three
```

## Boundary cases

- For k = 1 and k = 2 the origin is the only fixed point of Fᵏ. There is one code for k = 1 and there are three for k = 2.
- The finiteness statements require k ≥ 1. For k = 0 every point is fixed, and `periodicCodes 0` is the whole golden mean shift.
- In `toralPoint_eq_toralPoint_iff` only one of the two sequences is assumed to be periodic.
- `toralPoint` is defined for all sequences, and it is compatible with the shift for all of them. The statements on fibres need the condition on adjacent ones.
- The reduction rule uses open rectangles. To see what can go wrong on the boundary, take z with (u, s) = (φ/2, −1). The proposed image F(z) − (1, 0) has stable coordinate φ, outside the half-open domain. The actual lift F(z) − (0, 1) has coordinates ((3 − φ)/2, −1). Both z and this lift have label 1, so the itinerary has adjacent ones. Among periodic points only the origin has its domain lift on the boundary.
- The period k need not be the least period, neither for points nor for sequences.

## What is not proved

- Uniqueness of the code is proved for nonzero periodic points. The library does not determine the sizes of the fibres over nonperiodic points.
- No measure appears. In particular the library does not claim that `toralPoint` is an isomorphism of measure-preserving systems, and it does not compute the entropy.
- The notion of a Markov partition is not defined. The statements on the images of the rectangles are the ones listed above.
- Only the matrix with rows (1, 1) and (1, 0) is treated, not general hyperbolic automorphisms of the torus.
- The number of codes is deduced from the number of fixed points. There is no separate proof by counting closed walks in a graph.

## Related work

Adler and Weiss studied symbolic coding for torus automorphisms in *Similarity of automorphisms of the torus*, Memoirs of the AMS 98 (1970). For the Fibonacci automorphism and a series formula modulo one, see Sidorov, [*Arithmetic Dynamics*, §4.1, equation (4.24)](https://arxiv.org/abs/math/0203024). Theorem 4.6 there gives almost-everywhere injectivity. Here we determine the fibre over every periodic point.

Several public Lean developments overlap with parts of the argument.

- [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/Dynamics/PeriodicPts/ToralEndomorphism.lean) proves the determinant count for iterates of general integer toral endomorphisms. Its [two-dimensional trace formula](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/Dynamics/PeriodicPts/ToralEndomorphism/Zeta.lean) gives tr(Aᵏ) − 1 − (−1)ᵏ for our matrix.
- [DucciTorus](https://github.com/karlesmarin/formalizations/blob/cc42f0df18a568dd091f4ab934d72c5fc61d61ab/Formalizations/Dynamics/Ducci/DucciTorus.lean) proves the corresponding kernel count for integer matrices.
- The Arnold cat map is F². [lean4-ergodic-theory](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Examples/CatMap/AdlerWeiss/Factor.lean) codes the cat map by the Adler–Weiss partition. Its two-sided itinerary map, from the torus to sequences on five symbols, intertwines the cat map with the shift at every point, is injective everywhere, and takes values in the subshift of finite type given by the 5 × 5 Adler–Weiss transition matrix. It is a measure-theoretic factor map, and a measure-preserving isomorphism onto its range (`awSymbFull_equivariant`, `injective_awSymbFull`, `awSymbFull_mem_biSFTCarrier`, `isFactorMap_awSymbFull`, `measurePreserving_awSymbEquivRange`). [csd-lean4](https://github.com/zblore/csd-lean4/blob/a66c31672f5780d6675c5fd6fab7f230e88ffa68/CsdLean4/Mathlib/Dynamics/CatMapPeriodicPoints.lean) proves the count L₂ₜ − 2 for the t-th iterate of the cat map, the even case k = 2t here for t ≥ 1.

Here the map runs in the opposite direction, from binary codes without adjacent ones to the torus, and it intertwines the shift with F itself rather than F². For k ≥ 1 every point fixed by Fᵏ has a k-periodic code. The fibre over every periodic point is determined: one code over each nonzero periodic point, odd periods included, and over the origin three codes for even k and one for odd k. None of the projects above is a dependency.

## Build and verification

Use Git, Python 3.9 or later, and elan with the pinned Lean 4.36.0 toolchain. Mathlib is locked at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lake-manifest.json](lake-manifest.json). Run these commands at the root of a fresh checkout.

```sh
lake exe cache get
python3 scripts/audit.py
lake env python3 scripts/audit.py --negative
```

For ordinary development run `lake build`. The audit builds the project itself. Start with no project directory at `.lake/build/lib/lean`. A populated dependency cache is allowed. The Mathlib cache is optional and building from source may take substantially longer.

[The audit](scripts/audit.py) checks the Lean version and commit, compares the sources, build inputs, audit scripts, README, workflow, license, citation and Git metadata files with [reviewed hashes](scripts/reviewed.json), checks dependency revisions and Git status, and requires all three object parts for each module. The hashes detect changes relative to this revision. Review intentional edits and update the corresponding hashes before repeating the checks.

[Inspection](scripts/Inspect.lean.in) loads the package root at the private level. It compares actual module membership with the [inventory](scripts/declarations.json), rejects local axioms and unsafe or partial constants, then visits dependencies of all local constants, including generated and private ones. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The script also prints explicit types and individual axiom reports for 88 named declarations and compiles the Lean example above.

The pinned toolchain's `replayFromImports` in `$(lean --print-prefix)/src/lean/LeanChecker.lean` runs in a separate process for each project module. It uses Lean's kernel and trusts the imported environments. The underlying replay skips unsafe and partial constants, hence the separate check. The optional `--fresh` requests a larger replay including imports. It can be expensive and is outside the default checks. Neither replay authenticates the compiler or the dependency cache.

The negative tests distinguish several checks. Removing a name from the pinned list triggers a digest mismatch. Requesting a nonexistent declaration separately exercises membership in the compiled project. Disposable source mutations cover unlisted modules, incomplete proofs, extra axioms, compilation errors, native evaluation, partial definitions and failed subprocesses. The source guard includes comments. Separate compiled controls test the object checker on native evaluation, a partial definition and a nonrecursive unsafe definition without the source guard. The two declaration flags have distinct diagnostics. Additional controls delete a private object part, add a stray object and change the citation and workflow files on disposable copies. The review hash file itself must be checked against the intended Git commit.

## Author, license and citation

This library grew out of earlier Lean proofs and was adapted for independent use with Mathlib. Many proofs were rewritten and further results were added on the way. The novelty of this formalization has not yet been established.

Claude (Anthropic) carried out the extraction, the rewritten and added Lean proofs, the documentation and the local verification. Astra (OpenAI Codex) assisted with independent review and revisions. The earlier project was developed with the assistance of other AI agents; its records mention Astra and Gemini-based agents. The contribution of each tool to individual proofs has not been determined. Local verification is described above. Human mathematical review and a hosted CI run require separate confirmation.

Copyright (c) 2026 Dingchuan Zheng. [Apache License 2.0](LICENSE). Dependencies retain their respective licenses.

Please cite Dingchuan Zheng, **GoldenToralCoding**, together with the commit and Lean declaration used. See [CITATION.cff](CITATION.cff).
