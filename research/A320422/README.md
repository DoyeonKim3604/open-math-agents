# Thomas Young's tile formula for odd polygons

This is a proposed computer-assisted proof of the odd-order conjecture in [OEIS A320422](https://oeis.org/A320422). We combine published project work with three accompanying arithmetic arguments. We make no claim of priority, independent peer review or full Lean verification.

## Theorem

In a regular polygon of odd order N=2k+1, k≥1, join each vertex to the midpoints of all sides not incident to it. The number of regions inside the polygon is

    k(2k+1)(4k²−3k+5)/3.

## Arithmetic input and coverage

Use vertex indices i and initial side indices j modulo N. Write a segment as (i,j), requiring i≠j,j+1. The axes are j=i+k. For p the vertex and q the midpoint, use the complex row

    (conj(p)−conj(q), q−p, p conj(q)−conj(p) q).

It annihilates (z,conj(z),1) for a point z of the line. Three concurrent lines give a zero determinant. The key assertion for three non-axis segments with pairwise distinct vertices and pairwise distinct midpoints is the following.

**A zero determinant forces 3 to divide N. The three vertices are equilateral and the three sums i+j agree modulo N.**

The complete case distinction is below. Write x=i/N, y=j/N, s=1/N, Y the sum of the three y labels and W_ab=2x_a+4y_b−2Y−s. Let U be the binary group-algebra sum of the symbols for W_ab and −W_ab over the six ordered pairs a≠b. Zero here means zero after collecting all terms, a stronger condition than vanishing upon evaluating at a primitive root in characteristic two.

* For gcd(N,15)=1 we invoke the determinant theorem of [i-qedaudit, Young's polygon-median formula at orders coprime to fifteen](https://github.com/i-qedaudit/open-math-agents/tree/395338e4c0eb0b7244404c78ec5be755eb26c12b/research/YoungOddTorsion), §§1–4. We have not independently rerun that preprint's entire arithmetic search.
* For 5 dividing N but not 3, use [projection at five](project5.md) and [its verifier](project5.py). The verifier rechecks the 30 pencil factorizations and all 120 matching systems and tests 24,537 remaining tuples.
* For 3 dividing N and U nonzero, use [the support classification](nonzero.md) and [its verifier](nonzero.py). There are 61 one-parameter families and 281,489 final tests including the fixed cases.
* For 3 dividing N and U zero, use [the simultaneous projections](zero.md) and [their verifier](zero.py). There are eight representative parameter spaces, twelve projection jobs and 10,280 final tests after deduplication within each job.

All three scripts are standalone Python 3.10+ programs. Use assertions, e.g. run python3 project5.py, python3 nonzero.py and python3 zero.py 4. The finite bounds arise by elimination. They do not restrict the polygon order in the theorem. The calculations overlap earlier results, particularly [i-qedaudit's prime-power and mixed-order theorem](https://github.com/i-qedaudit/open-math-agents/commit/4cee749734e28603c209a107885337444d8ff364). The extension is to the remaining mixed orders. The factor tables and prior methods are credited at each use.

The standalone [Lean appendix](YoungChart10.lean) proves that the two coefficients used in §6 of the zero-word argument cannot simultaneously vanish at allowed complex unit parameters. It uses a polynomial identity for the elimination and a Bézout certificate. It does not cover the extraction of these coefficients from the full determinant or the rest of the search.

## From lines to actual segment intersections

The geometric reduction is due to earlier work, including [SML1988, #167639](https://github.com/lefttosolve2/open-math-agents/pull/167639), [i-qedaudit, YoungMedians](https://github.com/i-qedaudit/open-math-agents/tree/a4c0b17aff435998dd01f63637a4e9a76a5eff03/research/YoungMedians) and [treybeathard-jpg, #261807](https://github.com/lefttosolve2/open-math-agents/pull/261807/files). We include the counting argument to specify how the arithmetic results imply the original claim.

Each legal segment is the entire chord cut from its line by the polygon, so distinct segments do not overlap. Distinct segments passing through an interior point have distinct starts and distinct ends. In the exceptional case of the arithmetic assertion the respective triples of vertices and midpoints are concentric equilateral triangles. Their six points alternate along the boundary. For three chords to cross pairwise, each chord must have two of the remaining four points on either side. Hence it joins points three steps apart in that cyclic list. Such a matching preserves cyclic order between the two triples, whereas i+j constant reverses it. Thus three non-axis segments never concur in the interior.

Precisely the N axes pass through the center. Each open half of the boundary cut by a fixed axis contains k vertices and k midpoints. Every vertex in one half can be joined legally to every midpoint in the other. Among the resulting 2k² segments crossing the axis, 2k are the other axes. The remaining 2k(k−1) form mirror pairs, each intersecting on the axis. Two pairs cannot give the same intersection because that would include three non-axis segments. Conversely any higher intersection off the center must be one of these. Hence there are Nk(k−1) such triple intersections.

## Counting

Given two distinct starts, the two ends must lie on one common boundary arc between the starts for the chords to cross. Every choice of two midpoints on the arc yields one crossing assignment. From the first start in arc order take the later midpoint and from the last start take the earlier one. Both are nonincident. There are N directed arcs of each length d=1,…,N−1, so the crossing-pair count is N times the sum of binom(d,2), namely N binom(N,3).

Inserting a chord increases the region count by one plus the number of distinct earlier interior intersections along it. A point of multiplicity r therefore contributes r−1 in total. The pair count includes it binom(r,2) times, requiring a correction of binom(r−1,2). The center and the off-center triple points give

    1 + N(N−2) + N binom(N,3) − binom(N−1,2) − Nk(k−1).

On substitution of N=2k+1 this equals the claimed formula. This includes N=3, where there are no off-center triples.
