# The nonzero binary word in Young's polygon-median problem

## 1. Statement and prior work

Let N=2k+1 be odd and divisible by three. For three different starting vertices and three different edges take the projective lines from the vertices to the corresponding edge midpoints, excluding incident edges and axes. If their incidence determinant vanishes and the binary word U defined below is nonzero, then the starting vertices are an equilateral triple and the three vertex-plus-edge labels coincide. In particular this proves the nonzero-word part of H2 in [PR 261807, reductions/oeis-a320422.R1.H2.R1.lean](https://github.com/lefttosolve2/open-math-agents/pull/261807/files). It leaves the zero-word part of H2 separate.

Young's original conjecture is [OEIS A320422](https://oeis.org/A320422). The geometric reduction is due to SML1988 in [PR 167639](https://github.com/lefttosolve2/open-math-agents/pull/167639). We use the binary determinant reduction and the prime-power slice argument of i-qedaudit, [Young's polygon-median formula for prime powers and mixed orders](https://github.com/i-qedaudit/open-math-agents/commit/4cee749734e28603c209a107885337444d8ff364), and [Young's polygon-median formula at orders coprime to fifteen, §§1–2 and §4](https://github.com/i-qedaudit/open-math-agents/tree/395338e4c0eb0b7244404c78ec5be755eb26c12b/research/YoungOddTorsion). We also use the squaring-conjugate elimination principle from §4, here applied to the centered step variable c. In particular 3^a M with every prime divisor of M above 100 is included in the earlier mixed-order work. Here we deal uniformly with the nonzero-word case, even with several small prime divisors. The new calculation uses the alternating relation to reduce all angular configurations to fixed points or one-parameter families, and the squaring automorphism to eliminate the step.

This is a computer-assisted mathematical proof. It does not assert a Lean check. Its self-contained verifier [nonzero.py](nonzero.py) uses Python 3.10 or later with assertions enabled and no external libraries. The output and bounds are given in §7.

## 2. Coordinates and the binary word

Write angles additively in the odd torsion of Q/Z. Put H_n=(1/n)Z/Z and [v]=exp(2πiv), or the corresponding group-algebra symbol before evaluation. The edge step is s=1/N initially. Since the coefficients in the determinant are rational, simultaneous Galois powers allow any generating step of H_N. Denote the starts by x_i and the edges by y_i,y_i+s, with x_1=0 after rotation. For each i require

    x_i ≠ y_i,   x_i ≠ y_i+s,   2(x_i−y_i) ≠ s.

The last condition excludes exactly the axes. Put b_i=y_i+s/2 where division by two is in odd torsion, z=[s/2], c=(z+z⁻¹)/2, A_i=[x_i], B_i=[b_i]. The midpoint is cB_i and c≠0 since z has odd order. Divide the last column in the incidence determinant by c. Its rows become

    (A_i⁻¹−cB_i⁻¹, cB_i−A_i, A_i/B_i−B_i/A_i).               (1)

The determinant is quadratic or lower in c. In the new coordinates, an axis means x_i=b_i, an incident edge means x_i−b_i=±s/2, and the claimed conclusion is

    3x_2=3x_3=0,   x_2+b_2=x_3+b_3=b_1.                      (2)

Since the starts are distinct, the first two nonzero starts must be ±1/3 in either order. Thus with s=1/N and m=N/3 the differences of vertex labels are m and 2m, precisely the two alternatives in H2 of PR 261807.

For clarity, return momentarily to the original determinant and multiply each row by two. Its entries are

    2[−x]−[−y]−[−y−s],   [y]+[y+s]−2[x],
    [x−y]+[x−y−s]−[y−x]−[y+s−x].

If it vanishes at a primitive complex root, its integral univariate polynomial representative is divisible over Z by Φ_N. Thus it vanishes at every primitive evaluation in characteristic two. At those evaluations cancel the nonzero factors 1+[−s], 1+[s], 1+[−s] respectively from the three columns. Expanding leaves the sum of [r_ij]+[s−r_ij] over i≠j, with r_ij=x_i+2y_j−∑ y_l. Square this word and divide by [s]. The result is

    U = ∑_{i≠j} ([W_ij]+[−W_ij]),
    W_ij = 2r_ij−s = 2x_i+4b_j−2∑ b_l.

It vanishes at every primitive binary evaluation. Its support has even size at most twelve, contains no zero, and is invariant under negation. Throughout what follows assume U is nonzero as a binary group-algebra element. In addition we have

    W_12+W_23+W_31−W_13−W_21−W_32 = 0.                      (3)

## 3. Reduction to cosets of H_105

We give the details since working only with the six surviving signs without checking all cancellations could incorrectly omit solutions.

For a prime power p^a exactly dividing N, write H_N as H_(p^a) × H_(N/p^a). At a fixed primitive evaluation on the second factor, the polynomial of degree less than p^a in the first variable is divisible by Φ_(p^a). The coefficient slices with indices congruent modulo p^(a−1) thus have identical evaluations. Indeed Φ_(p^a) is the sum of the p monomials with exponents jp^(a−1), and the quotient has degree below p^(a−1). This statement holds at every primitive cofactor evaluation. In particular every block having an empty slice breaks up into separate primitive-kernel words on the cofactor.

When p≥13 a block has an empty slice since the whole weight is at most twelve. For p=11 the same holds unless a block has eleven occupied slices. Suppose there is such a full block. At least ten slices are singletons, all equal as words since any nonzero primitive-kernel word on an odd group has weight at least three. The latter observation follows from evaluating a singleton or pair at one faithful character. A possible two-element slice differs from the common singleton by a three-element kernel word, necessarily a coset of H_3 by the short support lemma of the cited §§1–2. The cofactor contains 3 here. A block of exactly eleven singletons is impossible because the total weight is even and a lone remaining term cannot be a kernel word. The only option is then the symmetric difference of an 11-line and a 3-line intersecting in one point.

Negation fixes both lines individually. Indeed the symmetric difference of one line with its negative has size 0 or 22, and that of the other has size 0 or 6. These two differences must agree by symmetry of U. The only fixed coset of either subgroup in odd torsion is the subgroup itself. This would use all six sign orbits, five from H_11 and one from H_3, with no leftover labels. Projecting (3) to the 3-part leaves exactly one nonzero term, a contradiction.

For p=3,5,7 keep all p slices of each block together. They are a kernel word on H_p times the cofactor after translating the block to that subgroup. This follows by multiplying the p equal evaluations by the p powers of any primitive p-th root and summing. Iterate these reductions over the distinct primes. Thus the restriction to each coset of H_g, g=gcd(N,105), is separately a primitive-kernel word on H_g after translation. Equivalently we may view it on H_105 after translation since any primitive character restricts to a primitive character. Cosets of H_105 intersect H_N in single cosets of H_g when nonempty.

## 4. Enumeration in the six positions

The negation-invariant coset is H_105 itself, using odd torsion. In it the nonzero support is a union of pairs ±j/105, 1≤j≤52. In a pair of other cosets take one side and translate one selected point to zero. Its points then have the form t+j/105, with j in a subset of {0,…,104} containing zero, and the opposite coset supplies their negatives.

The verifier computes Φ_105 modulo two by exact polynomial division for all divisors in increasing order. Its routine groups enumerates the subsets having zero remainder. For the fixed coset use the remainders of X^j+X^(105−j). For the other kind use the remainders of X^j, including the constant one from the selected base point. A sorted subset is split at its middle and the two XOR values are matched. Thus the enumeration is exhaustive. There are no solutions with fewer than three sign orbits. There is space for at most two occupied coset groups, and if two then each has size three.

Choose one W position representing each surviving sign orbit. Among the remaining at most three positions, each nonzero orbit has even multiplicity. Thus these positions are all zero or consist of an equal pair up to sign and possible zeros. The routine protos generates exactly these options, allowing harmless repetitions. Every position is now a constant j/105 plus a coefficient times a first unknown angle and a coefficient times a second unknown angle. Use all relative sign choices for the six oriented positions in (3), fixing the first sign by simultaneous negation. Position assignments can be made later because the oriented positions simply sum to zero.

In sol the sum constraint reads h/105+aU₁+bU₂=0. If a=b=0 there is at most one effective variable, checked in the code. Otherwise a unimodular change using Bezout coefficients turns this into gV=−h/105 for g=gcd(a,b). Explicitly if aA+bB=g put U₁=AV−(b/g)T and U₂=BV+(a/g)T. This has determinant one. For g=2^j n with n odd, choose d₀ congruent to −h times the inverse of 2^j modulo 105. Then V runs over (d₀+105i)/(105n) for 0≤i<n in odd torsion. Thus only one free angle T remains.

For a nonzero slope vector w the code checks it is primitive, selects an integral vector e with e·w=1, and subtracts the slope vector times e applied to the constant angle vector. This just translates T. It also makes both T and the constants combinations of the original oriented labels, so that their orders divide N for a valid tuple. Cancel common denominators. Under simultaneous Galois powering the constants can be scaled by any unit of their common order while T still ranges over the whole torsion group. Indeed units modulo a divisor lift to units of N by the Chinese remainder theorem. Reversing the sign of the free parameter is also harmless. These are the equivalences used in reps on unordered oriented multisets.

Now use every permutation of the six entries, with a minimum among the first three in the first position by cyclic row permutation, undoing the three minus signs in (3). Rotating to restore x_1=0 leaves all W values unchanged. In the order 12,23,31,13,21,32 we recover

    4x_3 = 2(W_32−W_12),
    4x_2 = 4x_3+2(W_21−W_31),
    4b_1 = −W_12−W_13,
    4b_2 = 4b_1+W_32−W_31,
    4b_3 = 4b_1+W_23−W_21.

All six forward identities are verified by the program. Keeping this factor of four means applying a simultaneous Galois power, and z may still range over the primitive N-th roots. Remove repeated starts, repeated ends and axes whenever these already hold identically. The nonconstant families that remain all have constant terms in H_3, checked by canonical. Normalize these under arbitrary row permutations followed by rotation, simultaneous negation, shifts of T by multiples of 1/3, and reversal of the free parameter. Each family now has five entries a/3+hT.

## 5. Eliminating the step in one-parameter families

Here write t=[T] and ω=[1/3]. Expand (1) formally as H(t,c), with coefficients in Z[ω] and possibly negative powers of t. The routine forms reduces via ω²=−1−ω. The one identically zero family is checked directly to satisfy (2). In all other cases remove exact factors

    2c−[v]−[−v],   v=0, 1/3, b_1, b_2−x_2, b_3−x_3.

Division uses exact arithmetic after scaling by four to avoid fractions. Such a factor cannot vanish on a tuple of interest. If it does, z=[v] or [−v]. The first two values of v mean N=1 or N=3, and for N=3 every nonincident segment is an axis. The three remaining possibilities give incidence with an endpoint.

Let P=a+bc+dc² denote the remaining Laurent polynomial. Use the squaring automorphism on the roots of unity. Thus if P is zero, so is Q(2c²−1) where Q(C)=u+vC+wC² has the same coefficient expressions evaluated at ω²,t². In the quadratic case X=c² is a common root of

    r+sX+hX² = (a+dX)²−b²X,
    l+mX+nX² = u+v(2X−1)+w(2X−1)².

Consequently R=(rn−hl)²−(rm−sl)(sn−hm) vanishes. For a polynomial of degree one in c use R=b²(u−v)+2a²v, and in degree zero use R=a. These are necessary equations even at values of t where a leading coefficient vanishes.

Let δ be the largest exponent of t minus the smallest among all terms of P. The Laurent width of R is at most 8δ, 4δ or δ respectively, by the displayed expressions and the doubling of exponents in Q. Each R is certified nonzero as a formal Laurent polynomial by a nonzero evaluation at a primitive cube root and a nonzero t in the prime field of order 2017. Its width is at most 224 in the search. If t has order m, its degree over Q(ω) is at least φ(m)/2 by the tower law. Hence φ(m)≤448, or more sharply at most twice the individual width bound.

The routine orders enumerates all odd m within that bound recursively, using the costs φ(p^a)=p^(a−1)(p−1) of successive prime powers. Each prime is at most the bound plus one. For D=lcm(3,m) use a primitive D-th root w. Up to simultaneous powering we may take ω=w^(D/3), t=w^(D/m) if 3 does not divide m, and t=w^(±D/m) if 3 divides m. Indeed the relative sign is determined by the residue of the exponent of t modulo three, and any exponent prime to m can be normalized to the corresponding sign while keeping ω fixed.

For these possibilities evaluate R in a prime field at one primitive D-th root. Complex vanishing implies modular vanishing for every such root by monic cyclotomic divisibility, after clearing negative powers. Thus only candidates passing this necessary modular test need to be considered. They give fixed angular tuples.

## 6. Fixed tuples

For every fixed tuple from §§4–5 let m be its actual common angular order. Again discard repetitions, axes and (2). The routine testfixed first verifies that (1) is a nonzero polynomial in c by finding a coefficient nonzero at one primitive modular m-th root. Since c=(z+z⁻¹)/2 and z has order N, vanishing would give

    [Q(z) : Q(ζ_m)] = φ(N)/φ(m) ≤ 4.

Indeed m divides N and multiplying through by z² gives a nonzero polynomial of degree at most four in z. When 3 divides m the only possible N are m,3m and, if 5 does not divide m, 5m. A prime already in m costs a factor p per additional power, and a new one costs p−1 initially. When 3 does not divide m we must add the prime three, so the only option is 3m.

Test each primitive z up to inversion, as (1) depends only on c. Skip endpoint coincidences. For each remaining entry a nonzero evaluation of (1) at a primitive modular N-th root or a successive unit power suffices to rule it out. This again follows by monic cyclotomic divisibility, clearing powers of two in the denominators. All prime fields are certified by trial division, and orders are checked against every proper divisor. There are no unexcluded tuples.

## 7. Reproduction

Run python3 nonzero.py with assertions enabled. Counts include deliberate overenumeration.

    fixed kernel counts [0, 0, 18, 3, 14, 204]
    paired kernel counts [0, 1, 0, 1, 40]
    templates 38 assignments 6286
    angular charts 4706 line charts 61
    constraints Counter({2: 53, 1: 5, 0: 2, -1: 1}) max degree 224
    tests 281489 max 2595 issues 0 []
    PASS all odd orders divisible by 3 with nonzero binary word

The first line is indexed by the number of sign orbits from one through six, the second from two through six. The value −1 in the constraints summary denotes the family satisfying (2) identically. The maximum order 2595 in the last numerical line is an output of the elimination, not an assumed bound on the polygon order.
