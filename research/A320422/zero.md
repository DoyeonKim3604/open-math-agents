# Young's polygon-median problem at multiples of three with zero binary word

## 1. Statement, coordinates and sources

Let N=2k+1 be odd with 3 dividing N. Work in H_N=(1/N)Z/Z. Let s generate H_N. Write [a] for the complex root exp(2πia) or the corresponding formal symbol in a group algebra. The line from vertex [x_i] to the midpoint of the edge with labels y_i,y_i+s has projective row, after multiplication by two,

    (2[−x_i]−[−y_i]−[−y_i−s], [y_i]+[y_i+s]−2[x_i],
     [x_i−y_i]+[x_i−y_i−s]−[y_i−x_i]−[y_i+s−x_i]).

Let P be the determinant of three such rows. Require distinct x_i and distinct y_i. For each i exclude x_i=y_i, x_i=y_i+s and 2(x_i−y_i)=s. This last condition excludes axes. Translating all labels together allows x_1=0. Write

    Y = y_1+y_2+y_3,     W_ij = 2x_i + 4y_j − 2Y − s,
    U = ∑_{i≠j} ([W_ij]+[−W_ij]) in F₂[H_N].

**Theorem.** If P vanishes and U is zero as a group-algebra element, then

    3x_2=3x_3=0,     x_2+y_2=x_3+y_3=y_1.                    (1)

Indeed the nonzero distinct starts x_2,x_3 in (1) are exactly 1/3 and 2/3 in either order. For s=1/N this is the reverse-equilateral conclusion of H2 in [PR 261807](https://github.com/lefttosolve2/open-math-agents/pull/261807/files). Its other branch, U nonzero, is treated separately in the accompanying nonzero-word argument. This note is a computer-assisted proof for the zero-word branch. Its standalone verifier is [zero.py](zero.py). The finite searches have not been certified in Lean.

Young's conjecture appears at [OEIS A320422](https://oeis.org/A320422). For the geometric reduction see [SML1988, PR 167639](https://github.com/lefttosolve2/open-math-agents/pull/167639). The binary factorization, signed pairings and the short support lemma below follow i-qedaudit's [prime-power and mixed-order work](https://github.com/i-qedaudit/open-math-agents/commit/4cee749734e28603c209a107885337444d8ff364) and [Young's polygon-median formula at orders coprime to fifteen](https://github.com/i-qedaudit/open-math-agents/tree/395338e4c0eb0b7244404c78ec5be755eb26c12b/research/YoungOddTorsion). Those results already include, in particular, 3^a M with every prime factor of M above 100. We use the [30 factorization tables](https://github.com/i-qedaudit/open-math-agents/blob/395338e4c0eb0b7244404c78ec5be755eb26c12b/research/YoungOddTorsion/pencil-factors.json) as data and check them afresh. The new part of the argument uses simultaneous projections at small prime powers, exact cuts on the remaining torsion parameters, and two resultant identities for the exceptional grades on chart 10. The verifier also uses routines shared with the companion proof at five.

## 2. From the word to eight parameter spaces

For context, the integral determinant at a complex primitive root vanishes only if its polynomial in that root is divisible by Φ_N over Z. Reduction modulo two preserves vanishing at every primitive evaluation since N is odd. In the three columns cancel the nonzero factors 1+[−s], 1+[s], 1+[−s], respectively. Expanding then gives the sum over i≠j of [r_ij]+[s−r_ij] where r_ij=x_i+2y_j−Y. Squaring and dividing by [s] gives U. Here we assume U itself has empty support.

Among the six W_ij, each nonzero sign orbit occurs an even number of times. The zero orbit then has even multiplicity too. Thus some matching of the six positions into three pairs has each pair equal up to a sign. There are 15 matchings and 8 sign choices per matching. Each gives a homogeneous linear system in

    (x_2,x_3,y_1,y_2,y_3,s).                                  (2)

The routine canonical enumerates all 120 systems. In the current free coordinates a nontrivial equation has coefficient vector h. Unimodular integer operations reduce it to one coefficient gcd(h), checked each time to be a power of two. Consequently its variable is zero in H_N. This gives a saturated integer kernel basis, parametrizing the full solution group. The verifier discards systems identically forcing a forbidden equality or s=0.

For each surviving system the program finds a table matrix B whose rows satisfy the equations and are as numerous as the remaining free variables. It checks that the gcd of the maximal minors is a nonzero power of two. This gcd is the index of the row lattice in the saturated kernel by Smith normal form. Thus the change of basis has invertible determinant modulo N. In particular (2) can be written Bᵀθ for a vector θ in H_N. Substitution restricts P to an integral Laurent polynomial which the verifier reconstructs and compares with the product of the listed factors including its monomial unit and scalar.

For a two-term factor with equal coefficients, vanishing would require a ratio of odd-order roots to be −1. For opposite coefficients the exponent difference has content a power of two, and the verifier checks that its kernel forces a forbidden equality. Of the 24 tables used after the matching test, number 7 has only such factors. Each of the other 23 has just one remaining factor F. Permuting the three lines and translating their labels by the negative of the new first start preserves all hypotheses and (1). The routine reps checks inclusion of the transformed row spans by all minors of size one greater than their common rank. By the same power-of-two index test this is also inclusion on H_N. It therefore suffices to disprove exceptional zeros on representatives

    3, 4, 8, 10, 11, 12, 19, 28.

On each representative we must have F=0, since the other factors cannot vanish.

## 3. Projection and complete case split

The following notation specifies a job (D,E,p) of the verifier. Assume D divides N, E divides D, L=D/E, M=N/E, gcd(E,M)=1, and each prime of L divides M/L. Every prime of M is at least p. For M=1 that last condition is vacuous. Write every angle of the parameter vector uniquely as

    θ = u + β/E,       u in H_M,       β modulo E.

Let b be the last column of B, so s=b·θ. Define its grade vector α modulo D by

    α ≡ β mod E,       α ≡ M u mod L.

In this formula M u means the integer numerator vector for u in H_M, taken modulo L. This residue is well defined since L divides M. Both moduli are coprime. Since s is a generator, b·α is a unit modulo D. Simultaneous powering by a unit of N lets us assume b·α=1 modulo D. Every unit modulo D lifts to such a unit by the Chinese remainder theorem. All coefficients of F are rational, so F remains zero. The routine cases enumerates precisely these normalized grades by solving for one coordinate having a unit coefficient in b.

For a term c[e·θ] of F put c[e·u] in bucket j=e·α mod D, with bucket sum A_j. Then

    ∑_j A_j [j/E] = 0.

The multipliers 1+hM/L on H_M, 0≤h<L, are units since every prime of M divides M/L. Extend them to units acting trivially on H_E. Applying each automorphism to the equation multiplies bucket j by [hj/L]. Inverting this finite Fourier transform separates the sums for each fixed j modulo L.

In each such sum the coefficients A_j are in Q(ζ_M). Since gcd(E,M)=1, the primitive E-th root has degree φ(E) over this field, by the cyclotomic degree formula. If E=1 each separated bucket must vanish. For E a prime power r^a, the buckets whose indices differ by multiples of D/r have equal coefficients by divisibility by Φ_(r^a). This follows by taking all exponents modulo E and collecting ordinary polynomial coefficients. For E a product of two coprime prime powers, the two local cyclotomic bases multiply to give a basis over Q(ζ_M) by the same degree formula. Thus every mixed difference of the coefficients is zero. Explicitly, in each local block of r exponents spaced by r^(a−1) the only relation is the constant vector. Any pairwise difference annihilates that vector. Taking the tensor product of a difference on each factor gives the four-term alternating sums used in groups. In the only two-prime jobs D=E. The code fixes j modulo D/(r q) and uses rectangular differences in the two remaining digits modulo r and q. Multiplication by a unit in either digit merely permutes the differences.

Here is the full split. In the first seven jobs 3 divides N exactly once. For each least prime r among 5, 7, 11 dividing N we use the first job of its pair if r divides N exactly once, and the second if its square divides N. If no such prime occurs, use the seventh job.

    (15,15,7), (15,3,5), (21,21,11), (21,3,7),
    (33,33,13), (33,3,11), (3,3,13).

If 9 divides N exactly, use (9,9,5) on all representatives except 11. On 11 use (9,9,7) when 5 does not divide N, (45,45,7) when 5 divides N exactly once and (45,9,5) when 25 divides N. If 27 divides N, use (9,1,3) on every representative. These twelve jobs cover all orders in the theorem.

## 4. Cutting the remaining equations

At each node the vector u is an affine integer function of free torsion angles with rational offsets. Write d for the common denominator of the offsets. Their orders and the allowed parameter orders have no prime factor below p. The equations from §3 are sums with rational integer coefficients. Group terms with the same slope vector and offset modulo one. Discard a node if an excluded equality is forced, or if (1) is forced. For any such test the E-component must vanish too, so we check the equation on β separately.

An additional test is used for 27 dividing N. If the angle u_i or a difference u_i−u_j has order dividing three, its numerator at denominator N is divisible by nine. Thus its corresponding grade modulo nine must be zero. All later simultaneous unit powers preserve this necessary zero test.

### 4.1. Binary short supports

A nonzero binary word on an odd cyclic group of order greater than one with least prime ℓ, vanishing at every primitive binary character and of weight less than 2ℓ, is the indicator of a coset of a subgroup of prime order. To recall the proof, split off the full power ℓ^a of the least prime. The slices of the cofactor indexed by exponents in the same class mod ℓ^(a−1) have equal primitive cofactor evaluations. This follows by divisibility by Φ_(ℓ^a) after fixing each primitive cofactor character. If one slice is empty, each nonempty slice of its block is in the cofactor kernel and by induction is a prime coset of size at least ℓ+2. In a full block some slice is a singleton. Any different slice differs from that singleton by a nonzero cofactor kernel word, of size at least ℓ+2 by induction or the weight bound. It would therefore have at least ℓ+1 positions, impossible. With trivial cofactor the slices are simply equal scalars. Every occupied block costs at least ℓ, so only one is possible. For group order one only the zero word is in the kernel.

Divide each nonempty row by its integer content. If it vanishes over C it vanishes at all primitive binary evaluations by the cyclotomic argument of §2. Retain the m odd coefficients. If m=1, vanishing is impossible, also before collection whenever exactly one odd term is present. Suppose 0<m<2p. Pick one retained seed. If another retained term coincides with it, branch on all such possible equalities. Different fixed phases at the same slope cannot coincide. Otherwise the seed survives and the lemma forces m odd and a full prime line of order r with p≤r≤m. For that r there must be at least r−1 other retained terms with difference of order r from the seed.

Let h count those already at such an offset with the same slope. If h≥r−1 the routine skips this seed. Among the R terms of other slopes we need at least r−1−h witnesses. If that number exceeds R the prime case is impossible. Otherwise any subset of size R−(r−1−h)+1 meets the witnesses. For one such subset, cut on each difference j/r with 1≤j<r, with the unit-power simplification below. The routine splitlow uses a cheapest sufficient cut among those found. It considers all relevant primes since p≤13 and m<2p.

### 4.2. Short rational relations and constant rows

When no such cut is available, the routine fallback can use a row of at most eight terms. We include the elementary form of Mann's argument needed here. In a minimal vanishing rational relation between roots of unity, divide through by the first root and let n be the lcm of the orders of the resulting roots. If r^a exactly divides n, collect terms by their r^a-component. The sums of coefficients in each block of r indices congruent modulo r^(a−1) are equal over the cofactor cyclotomic field. Each block therefore vanishes separately. Minimality leaves just one block, the one containing the first root. Hence a=1, since otherwise the r-components all have order at most r. For a=1 at least two residues occur, and an empty residue would give a proper vanishing subsum. Thus r does not exceed the number of terms.

A vanishing row splits into minimal relations. Put R equal to the product of primes from p through the row length. Each class of angles whose mutual differences have orders dividing R must vanish separately. For a chosen seed, group all terms at the same slope with such offsets. If their sum is certified nonzero, some term at another slope must join this class. Cut on all differences j/r of exact order r dividing R, including zero difference for r=1. For a row with just one slope a nonzero coefficient sum excludes the node directly, regardless of row length.

### 4.3. Unit powers, integer cuts and termination

Let a difference be j/r of exact order r. We use one numerator per unit residue class modulo gcd(d,r), retaining only 1 when gcd(d,r)=1. Indeed, for numerators j and j′ with the same residue, a unit multiplier sending j to j′ modulo r and equal to 1 modulo d exists by the Chinese remainder theorem. We may also fix the E-th roots because the primes in r and d are at least p and all prime factors of E are smaller than p in these jobs. Lift the multiplier to a unit on the full torsion group concerned. This preserves all prior substitutions by fixing their offsets, and it preserves every projected rational zero equation. The L-component of the grade may change by a common unit factor. It still gives exactly the same partition of terms into L-buckets. The only further grade test on this component is the invariant zero test above. The normalized grade equation b·α=1 is required only at the initial enumeration.

Every cut has a nonzero slope h. Unimodular integer operations reduce its equation to g v=t, with g the positive content of h and t a fixed angle. Divide away all prime factors of g below p, applying the inverse multiplication to t. This is invertible in the permitted torsion group. For the remaining g the complete list is (t+j)/g for 0≤j<g. Substituting these choices eliminates one free variable. Temporary angles may have orders beyond those of a proposed solution, which enlarges the search. Any node still having free variables and lacking a sufficient test or cut is recorded as unresolved and causes failure. Each recursion is finite because its dimension strictly decreases.

## 5. Finite-field exclusions

The verifier finds a prime q congruent to 1 modulo a specified order d by trial division and chooses an element w of order d. It uses the (q−1)/d power of a nonzero element of the field, checks w≠1 for d>1 and checks all complementary pairs of proper divisors. For d=1 it uses 1 modulo the prime 1,000,003. This gives a homomorphism sending ζ_d to w. Thus a single nonzero reduction suffices to certify that a rational integer combination of d-th roots is nonzero.

On some lines, write the free root as T. The projected rows become Laurent polynomials in T over Z[ζ_d]. After clearing powers of T, reduce their coefficients by the homomorphism above, drop zero polynomials and strip monomials. If the gcd of the retained reductions is constant, there is no common torsion zero. Indeed, suppose a solution has total order n=lcm(d,ord T). Write n=q^a n′ with q not dividing n′. We have d dividing n′. A primitive n′-th root in the algebraic closure of the finite field can be chosen to send ζ_n^(n/d) to w, by lifting units from d to n′. This defines a homomorphism from Z[ζ_n], since for a>0 the reduction of Φ_n is Φ_(n′) raised to φ(q^a), and for a=0 it is simply Φ_(n′). The image of T would be a common nonzero root. The code may skip individual rows of large span, which only weakens the exclusion.

At an isolated point the verifier adds back β/E and forms the six coordinates (2). Their actual order must be N, since the step generates H_N. It checks necessary order conditions for the job and uses the inverse step multiplier to normalize s to 1/N. It removes forbidden tuples and those satisfying (1). For each remaining normalized tuple it tests the original determinant at a primitive root in a prime field and if necessary at up to five successive squares. Every square stays primitive because N is odd. A genuine complex zero would vanish at all these evaluations by cyclotomic divisibility. Any surviving tuple causes failure.

## 6. The two special grades on chart 10

For N divisible by 27 and chart 10 write x,t,y,z for the roots of the four parameters. The starts, edges and step are

    (1,x²,t),     (y,xy,z),     t/y².

The grades (0,1,0,0) and (0,8,8,8) modulo nine are handled by polynomial identities before any recursive cuts. The second becomes the first by replacing (x,t,y,z) with (x,t,t/y,tz/y²) and then taking simultaneous inverses. The substitution interchanges the two endpoints of each edge and inverts the step. The verifier checks that the substituted factor F is t⁴ y^(−8) F. Hence it suffices to treat (0,1,0,0).

The projection in §3 says that every coefficient in t vanishes separately, since the t degree is three, and the other three variables have grade zero. Define

    Q = y²+z²−2z,    Q′ = y^(−2)+z^(−2)−2/z,
    R = y²−2y⁴+2y²z−2yz²+z²,
    S = y⁵−2y⁴+2y²(z²+z)−4yz²+z²,
    a = x²Q−(x+1)z²(y−1),
    b = yz²Q′+x(x+1)(y−1),
    T = x³R+x(x+1)S+2y(y−1)z².

The coefficients of t⁰ and t¹ are respectively xy³a and yT. Also b=x²yz² conjugate(a). Hence a=b=T=0. Put

    H = −yz²Q′((y−1)z²R+QS)+2y(y−1)²z²Q.

The identity

    (y−1)QT = H + b((y−1)z²R+QS) + x(y−1)Ra

gives H=0. Consequently the following polynomials in y,z both vanish.

    P₁ = y² Res_x(a,b)/(y²−z)²,
    H₁ = yH/((y−z)(y²−z)²).

Indeed y=z would repeat an edge and y²=z would make the third vertex incident with the third edge. Both are excluded. The verifier computes the Sylvester determinants and checks exact polynomial divisions. They give

    Res_z(P₁,H₁) = 8y⁷(y−1)¹² J(y),
    J(y) = 8y⁸+56y⁷−193y⁶+92y⁵−76y⁴+136y³−128y²−48y−16.

The value y=1 is incident at the first vertex. As y has modulus one, a zero of J must also be a zero of y⁸J(1/y). These polynomials have gcd 1 modulo 101 with both leading coefficients nonzero there. Thus their resultant is nonzero over the integers, a contradiction. The chart10 function checks every displayed identity against the actual factor from chart 10, including the unit substitution and the reciprocal gcd.

## 7. Reproduction and totals

Run with Python 3.10 or later and assertions enabled. All code and numerical data are contained in the verifier. The last argument selects the number of worker processes.

    python3 -B zero.py 6

The verifier SHA-256 is 44304a6fdedd5c00a23ed749052beeccb494bd9ca15208125457dff93bb28e37. In each job the program deduplicates normalized tuples requiring the final finite-field test. A zero in the last column means there were no such tuples.

| D | E | p | Representatives | Tuples | Largest order |
|---|---|---|---|---|---|
| 15 | 15 | 7 | All | 2,154 | 1,995 |
| 15 | 3 | 5 | All | 5 | 75 |
| 21 | 21 | 11 | All | 764 | 1,113 |
| 21 | 3 | 7 | All | 1 | 147 |
| 33 | 33 | 13 | All | 0 | 0 |
| 33 | 3 | 11 | All | 0 | 0 |
| 3 | 3 | 13 | All | 5,405 | 14,079 |
| 9 | 9 | 5 | All except 11 | 1,754 | 5,985 |
| 9 | 9 | 7 | Only 11 | 194 | 819 |
| 45 | 45 | 7 | Only 11 | 3 | 45 |
| 45 | 9 | 5 | Only 11 | 0 | 0 |
| 9 | 1 | 3 | All | 0 | 0 |

The twelve jobs together require 10,280 final tests when counted with this per-job convention. None survives. No branch was unresolved. Together with §6, this proves (1) for all orders in the theorem.

