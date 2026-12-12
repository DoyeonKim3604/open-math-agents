# Counting vertices, edges and bounded faces of diameter circles

The same arrangement occurs in [A358746](https://oeis.org/A358746), [A358783](https://oeis.org/A358783) and [A358782](https://oeis.org/A358782). The vertices of a regular n-gon are on the unit circle. Each unordered pair gives a circle with that pair as diameter endpoints. Identical circles are drawn once. Let V,E,F denote the counts in that order, with F counting bounded faces.

The [earlier proposed proof of odd simplicity](https://github.com/lefttosolve2/open-math-agents/pull/268324) concerns the common conjecture in these three entries. This note addresses their further question about formulas. The formula specific to odd n uses that proposed result, explicitly as a hypothesis. The all-n structure theorem, the algorithms and the checks through n=42 do not rely on it.

## 1. Statement

Take n≥3, write D=1 if n is even and 0 otherwise, and write J=1 if 4 divides n and 0 otherwise. Put

    g = D n(n−2)(n−4)/8,    f(m) = m(m−1)/2−1,    h(m) = m(m−2).

Let I be the number of intersection points counted separately for each unordered pair of different circles. A tangency contributes one. Section 2 gives a two-index angular formula for I. Then

    V = I − n f(n−1) − J f(n) − 5g − Rv(n),
    E = 2I − n h(n−1) − J h(n) − 8g − Re(n),
    F = E − V + 1.

**Theorem.** Both residuals are nonnegative quasipolynomials of degree at most two. Each has the form

    R(n) = sum over d dividing n of (a_d n² + b_d n),

where the rational coefficients have finite support. The argument is effective but does not tabulate this support. Sections 3 and 6 specify how to evaluate the residuals exactly without knowing a period. Thus the formulas with residuals are structural, not a table of all coefficients.

**Odd corollary.** If all nonpolygon vertices are simple, both residuals vanish for odd n. In particular, assuming the odd simplicity claim, the following expressions contain no unknown parameters and use only the angular sum:

    V = I − n f(n−1),    E = 2V + n(n−3),    F = V + n(n−3) + 1.

The exceptional case n=2 has V=2,E=2,F=1, using two marked points on the single circle. No claim about the absence of two-sided faces follows from simplicity. In particular the [two-sided face at n=235](https://github.com/lefttosolve2/open-math-agents/pull/225166/files) is compatible with these statements.

## 2. The angular sum

Let M=floor((n−1)/2). Each noncentral circle is uniquely indexed by a short step i in 1,...,M and a starting label u modulo n. Its center has modulus c_i=cos(πi/n) and argument π(2u+i)/n, and its radius is s_i=sin(πi/n). For even n all opposite pairs also give one unit circle.

For each i,j in 1,...,M define

    L = (1−s_i²−s_j²−s_i s_j)/(c_i c_j),
    U = (1−s_i²−s_j²+s_i s_j)/(c_i c_j).

Let B_ij count the n angles θ=π(2v+j−i)/n, v modulo n, for which L<cos θ<U, with half weight for either equality. Omit the identical circle when i=j and v=0. Then

    I = n sum_{i,j} B_ij + 2 D n M.

Indeed the two strict circle inequalities are |s_i−s_j|<distance<s_i+s_j. Squaring gives the displayed cosine test. The two proper intersections per unordered pair cancel the factor two from ordered counting. A noncentral circle intersects the unit circle in its two endpoints.

For a floor implementation let H(t,δ) count integers modulo n with cos(2π(v+δ)/n)>t, using half weight at equality. Here δ=(j−i)/2. For −1<t<1 set r=n arccos(t)/(2π). Count integers strictly between −r−δ and r−δ, adding half for each integral boundary. The strict count is ceil(r−δ)−floor(−r−δ)−1. For t outside [−1,1] use n or zero. At 1 use half the indicator that δ is integral, and at −1 use n minus half the indicator that n/2−δ is integral. Thus

    B_ij = H(L,δ) − H(U,δ) − [i=j]/2.

The final subtraction removes the zero-distance self-pair. This uses O(n²) evaluations in exact real arithmetic. The algebraic verifier below instead enumerates the offsets to avoid any rounding at a boundary.

In fact two distinct circles cannot be tangent when n is odd. For endpoints a,b,c,d put W=|a+b−c−d|², X=|a−b|², Y=|c−d|². Tangency gives (W−X−Y)²=4XY. Reduce in the cyclotomic ring modulo a prime over 2. The n-th roots remain distinct, since T^n−1 is separable in characteristic two. Conjugation in these expressions is replaced by inversion before reduction. We obtain

    0 = W−X−Y = (a+b)(c+d)(ab+cd)/(abcd).

Thus ab=cd already over the complex numbers. Rotate by the inverse of their common square root in the odd-order group. Each pair is now conjugate and both centers are real. Tangency requires equality of two real-axis endpoints cos α ± sin α and cos β ± sin β. We may change signs of α and β to use plus in both. Equality implies α=β modulo 2π, giving identical pairs, or α+β=π/2 modulo 2π, impossible at odd order.

## 3. Incidence weights and the forced grid

At a vertex x let m be its number of incident distinct circles. It contributes m(m−1)/2 to I and m to E, since each circle is split into as many arcs as vertices on it. Subtract f(m) from I and h(m) from 2I to recover V and E. The arrangement is connected because every two polygon points share a circle. Euler's formula gives the bounded-face count.

At a polygon point m=n−1. There are no further intersections on the unit circle. The origin is present just when 4 divides n, then m=n by perpendicular endpoint radii. For all other x with m≥3 write Qv,Qe for the sums of f(m),h(m). We claim Rv=Qv−5g and Re=Qe−8g.

A grid is an unordered pair of perpendicular supporting lines through disjoint pairs of polygon vertices AA' and BC whose intersection is not the origin. In complex notation the condition is AA'=−BC. Its four circles AB, AC, A'B, A'C meet at the intersection. Conversely at x off the unit circle every incident diameter AB uses two perpendicular lines xA,xB. Each line carries at most two polygon points. Grouping by the unordered perpendicular lines therefore partitions the incident circles into complete bipartite graphs with parts of size one or two. Every group of size four is exactly one grid.

There is no grid for odd n. For n=2m, sort the chords by the sum of their endpoint indices modulo n. An odd class has m chords and an even class has m−1, missing two polygon vertices. Pair a class with its translate by m to get perpendicular directions. If m is odd each pair gives m(m−1)−(2m−2) disjoint chord pairs. No pair of diameters occurs. If m is even there are m/2 odd-odd and m/2 even-even pairs. The respective counts are m²−2m and (m−1)²−(2m−4)−1. In the latter case the two sets of missing vertices are disjoint and one subtracts the two diameters meeting at zero. In both cases the total is m(m−1)(m−2)=g. Lines are allowed to intersect outside the polygon.

If x supports r grids then 4r≤m. For m≥4, f(m)≥5m/4 and h(m)≥2m. At m=3 there is no grid. It follows that Rv and Re are nonnegative. An isolated grid contributes zero to both residuals.

## 4. Why only finitely many divisibility conditions occur

Fix x≠0 off the unit circle. An ordered pair a,b of roots of unity giving a circle through x satisfies

    2|x|² − conjugate(x)(a+b) − x(a⁻¹+b⁻¹) + a/b + b/a = 0.

Its Newton hexagon has area 3. By [Beukers and Smyth, Cyclotomic points on curves, §4.1](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf#page=7) there are at most 66 ordered pairs unless a family a=A t^p, b=B t^q, with A,B of modulus one and (p,q) nonzero, satisfies the equation identically. If p,q are nonzero and distinct the constant coefficient is 2|x|². If p=q≠0 the coefficient of t^p forces A+B=0, giving |x|=1. If p=0 and q≠0 then A⁻¹=conjugate(x), again impossible, and symmetrically for q=0. Thus m≤33.

For 3≤k≤33 count ordered lists of k different noncentral circles through a common x≠0 off the unit circle, orienting both endpoints of each circle. This counts each x with weight 2^k k! binom(m,k). To express the conditions use the centers u. The circle equation is

    |x|² − 2 Re(conjugate(u)x) + 2|u|² − 1 = 0.

Consequently all centers of circles through x lie on a circle centered at x/2. Three distinct centers are noncollinear. Subtracting equations gives two real linear equations that determine x uniquely. Substitute the solution into the circle tests. Conjugating an input root means inversion. After clearing denominators the result is finitely many rational Laurent equalities and nonvanishing tests, including the determinant, distinct endpoints and centers, and x≠0, |x|²≠1. No choice between interior and exterior by sign is needed.

Here are details of the torsion count. For each Laurent equality clear integer coefficients and absorb signs in roots of unity. Partition a vanishing sum into minimal relations. By [Poonen and Rubinstein, Lemma 1 on p. 7](https://arxiv.org/pdf/math/9508209#page=7), the ratios within each part have order dividing a product of distinct primes bounded by the weight. Enumerating all partitions and all these ratios that actually vanish expresses the torsion solutions as a finite union of monomial systems with torsion constants. Every resulting system forces the equality on its entire unitary locus. Simultaneous systems are treated by intersection. Inequalities are handled by removing the corresponding zero loci.

[Smith normal form](https://math.mit.edu/~rstan/papers/snf_survey.pdf) diagonalizes a monomial system by integer row operations and invertible monomial changes of variables. Splitting finite choices gives connected translated tori with torsion constants. A component of dimension s contributes n^s if the fixed constants in these coordinates are n-th roots and zero otherwise. This is n^s times a divisibility indicator. Intersections and exclusions use finite inclusion-exclusion. One may discard in advance components on which a required nonvanishing test vanishes identically. On every remaining component the allowed points are dense, since a nonzero trigonometric polynomial cannot vanish on an open patch.

## 5. The cubic terms

Projection of any such component onto the endpoints of its first two circles has finite fibers on the allowed locus. Those circles have at most two common points. For each point and each remaining pair the monomial-family argument in Section 4 excludes a varying one-parameter subgroup of the projection kernel. Indeed near an allowed tuple the common x varies continuously and must remain fixed in the finite intersection. A positive-dimensional kernel would give such a nonconstant monomial family. Thus the projection preserves dimension. The same argument works for any pair of the k circles.

The projection cannot have dimension four. It would then cover the entire four-torus, including an open set of disjoint circles. More precisely every projected pair intersects, even in the closure with zero-radius circles allowed. This is a closed condition by compactness or the pair of weak distance inequalities, and the allowed tuples are dense. Hence all dimensions are at most three.

We classify the projections of dimension three. They have a single primitive relation

    a^p b^q c^r d^s = ξ

for two diameters ab,cd. Put P=p+q and S=r+s. On setting a=b=A and c=d=C the two circles shrink to points, so every solution of A^P C^S=ξ has A=C. If (P,S) is nonzero this forces ξ=1 and (P,S)=±(1,−1), since the full solution set must lie in the diagonal. Now set c=d=C only. For generic a,b the point C on the unit circle must be a or b. Thus one of p,q is zero and the other is ±1. Collapsing the other pair gives the same conclusion for r,s. The relation is a shared endpoint.

If P=S=0 the relation is (a/b)^p(c/d)^r=ξ. Both exponents must be nonzero. For instance, if p=0 then a=b is freely variable, so the circle cd would contain the entire unit circle, an excluded central circle. Setting a=b forces every allowed ratio c/d in this projection to be −1. Hence |r|=1 and ξ=−1. Interchanging pairs gives |p|=1. The remaining type relates the two endpoint ratios by inversion if necessary and a minus sign.

On a three-dimensional component, among any three circles two must generically share an endpoint. Otherwise their three ratios would satisfy ρ_i=−ρ_j^±1 for all pairs. Combining these equations either contradicts the signs or forces a ratio to have square −1, lowering the dimension of that pair projection. Relabel the two circles as AB,AC, with A,B,C independent. The common point x is the perpendicular projection of A on line BC. Put A'=−BC/A. A third circle cannot be disjoint in endpoints from both pairs, since then its ratio would force B=C or A²=BC. A circle using A must use B or C. One using B or C must use A or A', by the perpendicular lines at x. This applies to every further circle. Thus only the grid AB,AC,A'B,A'C is possible, with no fifth circle. A tuple containing three of these forces the fourth whenever the tuple consists of n-th roots, because all four endpoints already occur.

It follows that non-grid triples and lists of at least five circles occur only on components of dimension at most two. To make the first exclusion explicit, a triple in a grid uses four distinct endpoints with three of the four bipartite edges and the perpendicular-chord product relation. This is a finite union of Laurent tests. On each cubic component it holds identically by density. Thus points other than exact single grids that contribute to either residual number O(n²), with bounded weight per point. In particular these residuals are O(n²).

The counts of points of each exact multiplicity m≥3 are obtained from the lists in Section 4 by triangular inversion starting at m=33. They are finite sums of powers of n times divisibility indicators. Before counting any lists one can rotate the first endpoint to 1 and restore a factor n, so no constant term is needed. Subtracting the grid terms and using O(n²) eliminates all cubic terms on each residue class. This proves the theorem.

## 6. Reproducible exact check

Run [the verifier](check.py) with Python 3 and assertions enabled. It computes the 41 rows n=2,...,42. To request additional rows, pass their indices as arguments. The method does not assume any bound on multiplicities and needs no external geometry package.

For a noncentral anchor circle with doubled center U set u=conjugate(U), Z=2z−U, W=2 conjugate(z)−u. Then ZW=4−Uu. A second doubled center V with v=conjugate(V) cuts out the quadratic

    (u−v) Z² + (2Vv−Uv−uV) Z + (U−V)(4−Uu) = 0.

On the anchor, |Z|²=4−Uu. The middle coefficient is real and the last is the conjugate of the first times 4−Uu. Dividing by Z shows that a negative, zero or positive discriminant gives respectively two, one or zero points. Signs are bounded using rational Taylor intervals, with zero verified by reduction modulo the cyclotomic polynomial. Machin's identity and the alternating arctangent remainders bound π. For the cosine polynomial through degree 56 the omitted even term bounds the error for arguments of magnitude at most π plus the stated rounding allowance.

To find repeated roots reduce the quadratic coefficients at one primitive n-th root in a prime field. Leading and constant coefficients remain nonzero and distinct quadratics remain nonproportional, all checked. A common root in characteristic zero forces vanishing resultant modulo the prime, hence a common root in that prime field itself since the reduced quadratics are not proportional. A repeated residue is only a candidate. For coefficients (a,b,c),(d,e,f), put H=ae−bd, J=af−cd. We check H nonzero modulo the prime and J²=H(bf−ce) exactly in the cyclotomic field. The unique common root is −J/H. Further members of the group must yield the same quotient exactly. Any spurious collision causes the verifier to stop. In that case another prime can be used. Distinct residue groups cannot describe the same lifted root because their denominators are units at the chosen prime.

Each anchor with m−1 matching cuts at one point contributes one incidence there. Multiply by n for rotation, include the unit circle separately when n is even, and divide the incidence counts of multiplicity m by m. This recovers the correction terms directly. The [Lean appendix](Incidence.lean) proves the restriction equation, resultant equivalence, unique-root formula, discriminant identity and arithmetic bookkeeping. The geometric argument, torsion counts and Python implementation have not been verified by Lean.

The SHA256 digest of the rows in the format n V F E separated by single spaces, including one LF per row, is

    e8bab336a55f8b48e605fd3a8ce1ea8701ed49fd2ebcd665d9cbb8169647cedf

It matches the independently combined [vertex](https://oeis.org/A358746/b358746.txt), [bounded-face](https://oeis.org/A358782/b358782.txt) and [edge](https://oeis.org/A358783/b358783.txt) tables exactly. At n=24, excluding the polygon vertices and the origin, there are 240 triple points, 1224 quadruple points, 48 sixfold points and 24 tenfold points. This example requires residuals beyond the forced grid count.

A further exact test at n=120 gives V=30,852,841, F=31,282,200, E=62,135,040. Outside the polygon vertices and origin the multiplicities at least three are 3,4,6,8,14 with respective counts 2160,204600,240,240,120. Thus if there is a best uniform bound for these multiplicities it lies between 14 and 33 inclusive. This is a computed example beyond the three cited tables, not a classification of the extremizers.
