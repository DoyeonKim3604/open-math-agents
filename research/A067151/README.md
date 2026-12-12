# A local criterion for the quadrilateral proportion in chord subdivisions

## 1. Results and status

Let A₄(n) count quadrilateral faces after drawing every diagonal of a regular n-gon. The question of Bill McEachen on [OEIS A067151](https://oeis.org/A067151) asks whether A₄(n) is asymptotic to n⁴/64. Equivalently, the fraction of faces would tend to 3/8, since the [Poonen–Rubinstein formula](https://arxiv.org/abs/math/9508209) gives n⁴/24+O(n³) faces. The same count divided by n appears at [A067163](https://oeis.org/A067163).

**This note leaves the regular-polygon conjecture open.** We prove three results.

1. For the regular polygon all subsequential local limits at an area-sampled center have, conditionally on the center, stationary line laws with the same first and second factorial measures as a specific anisotropic Poisson law. There are almost surely no parallel pairs. At the level of prelimit expectations, the fourth factorial measure has an additional concentration along the even subsequence, so the full method of moments cannot justify a Poisson limit.
2. If the joint local distributions have the Poisson limit of §2 along even one subsequence, then along that subsequence the fraction of quadrilateral faces has a limit strictly larger than 0.37518151. In particular this **would** rule out 3/8. A restricted version of the assumption on a compact subdisk already suffices for a lower bound.
3. Replace equally spaced vertices by n independent uniform vertices on the unit circle, still joining every pair. In this different model the joint Poisson limit holds, and the fraction of quadrilateral faces converges almost surely to the same constant, strictly larger than 0.37518151.

The numerical inequality uses the isotropic typical-cell probability of [Tanner (1983)](https://doi.org/10.2307/3213813), also quoted in [Hilhorst and Calka, §1.2](https://arxiv.org/pdf/0802.1869#page=3). An earlier application of the anisotropic local intensity to area shares of polygons cut by independent random chords appears in [Singh, iis:2612.00785](https://isitsolved.com/journal/2612.00785/random-chords-in-a-circle-a-limit-formula-for-the-area-share), following [MathOverflow 481060](https://mathoverflow.net/questions/481060). The incident lines in our random-vertex model share endpoints. We count cells with equal weight, as opposed to weighting by area.

## 2. The precise local assumption

Write D for the open unit disk. Represent an unoriented line by a normal v(θ)=(cos θ,sin θ) and signed distance h, so v(θ)·z=h. Use 0≤θ<π with the identification (θ+π,h)=(θ,−h). For each pair of distinct vertices take the entire supporting line, including those of polygon sides. Independently choose X uniformly in D. Let Ξ_n be the locally finite counting measure of the lines in coordinates z=n²(y−X). A line (θ,h) in the original coordinates contributes the atom

    (θ,n²(h−v(θ)·X)).

Our extra hypothesis (P) is convergence in distribution of the pair (X,Ξ_n), with local vague convergence for the line measures, to (X,Ξ). Given X=x, the law of Ξ is Poisson with intensity

    μ_x(dθ du) = dθ du / (2π² √(1−(x·v(θ))²)).              (2.1)

Here and below one may work along any specified subsequence tending to infinity. A deterministic fixed center alone is not the sampling rule. Local convergence can equivalently be tested by bounded continuous functions of X and Laplace functionals on compact line windows.

For two independent uniform endpoints the normal angle is uniform modulo π and the signed distance has arcsine density 1/(π√(1−h²)), independent of the normal. Indeed write the second angle as the first plus 2δ, where δ is uniform on [0,π) independently of the first angle. The oriented midpoint angle is the first angle plus δ and the corresponding offset is cos δ. Folding the normal into [0,π) preserves the symmetric offset law. Thus the deterministic empirical measures of regular-polygon lines, weighted by 1/n² per unordered pair, converge by Riemann sums to

    ν(dθ dh) = 1_{|h|<1} dθ dh / (2π² √(1−h²)).

The factor 1/2 accounts for unordered pairs. The diagonal of the two endpoint angles has limiting measure zero. Formula (2.1) is the local density suggested by ν. The macroscopic Riemann sums alone do not establish (P). For related macroscopic chord-intersection distributions see [Bortolotto and Souza](https://arxiv.org/abs/2504.12866).

## 3. Unconditional local information for the regular polygon

Use continuous compactly supported test functions of x in D and one or two lines. For the second factorial measure, sum over ordered pairs of different chords. We claim that for k=1,2 the joint factorial measures converge to

    (dx/π) μ_x^{⊗k}.                                         (3.1)

For k=1, change the component of x in the normal direction to u=n²(h−x·v), keeping the tangential coordinate. The factor n^(−2) gives exactly the Riemann sum for ν. Compact support and uniform continuity allow replacement of x by its projection onto the line before passing to the limit. Undoing the substitution in the continuous integral gives (3.1).

For k=2 first cut off angles close to parallel by a continuous angular cutoff. Change both components of x to the two scaled offsets u₁,u₂. The Jacobian for dx is n^(−4)/|sin(θ₁−θ₂)|. On the retained pairs x can be replaced uniformly by the intersection of the original lines, up to o(1) in the test function. The Riemann sum for ν⊗ν applies. Replacing the two macroscopic offsets by the intersection point gives the inverse sine cancellation and yields (3.1) with the cutoff.

To remove the cutoff take |x|≤r<1 and |u_i|≤H fixed. The normal directions of the regular chords lie on the grid of step π/n modulo π. For a fixed normal, offsets in the relevant compact interval are separated by at least c(r)/n. Indeed they are cosines of multiples of π/n, up to sign, and two distinct chords cannot lie on the same line. Parallel chords therefore cannot both hit the window for large n. For an angular difference kπ/n with 1≤k≤εn, choose consistent normal signs. For each first chord there are O(k) candidates for the other, since the offsets differ by O(k/n+n^(−2)). The area in x for each pair is O(n^(−3)/k) by the Jacobian. There are O(n²) first chords and two angular choices for each k, so the entire discarded mass is O(ε). This proves (3.1).

These bounds give tightness of (X,Ξ_n). Indeed first truncate X to a compact subdisk of arbitrarily high probability and apply the first-moment bounds on increasing compact line windows. Consider any weak subsequential limit. Conditionally on almost every x its line process is stationary. To see this, translating the rescaled lines by a fixed vector amounts to shifting the original center by that vector divided by n², with sign reversed. Lebesgue area is invariant and the shift costs o(1) for a continuous compactly supported test of x. Disintegrate first for a countable dense set of shifts and tests, then use continuity.

The first conditional measure is μ_x by uniform integrability from the second-moment bound on compact windows. The second conditional factorial measure ν₂,x satisfies ν₂,x≤μ_x⊗μ_x by truncation and (3.1), first for nonnegative continuous tests and then as measures. The functional summing such a test on ordered distinct atoms is continuous on counting measures if multiplicities are counted, since it is the product integral minus the diagonal single integral. In particular almost surely there are no parallel pairs, including multiplicities.

For nonparallel angles, translations act transitively on the two offsets. Consequently the density of ν₂,x relative to μ_x⊗μ_x depends only on the angles. One may apply translation invariance to its bounded measurable density first for rational translations. For almost every angle pair these induce a dense subgroup of offset translations, implying constancy almost everywhere by local L¹ continuity of translation. For the count in all directions with |u|≤R, its variance equals its mean plus the integral of ν₂,x−μ_x⊗μ_x on the corresponding product window. The first term is linear in R and the second a nonpositive constant times R². Nonnegativity for all R forces the constant to be zero. Thus ν₂,x=μ_x⊗μ_x.

At order four there is an important obstruction to proving (P) by all factorial moments. For even n the n/2 diameters simultaneously lie in |u|≤H whenever |X|≤H/n². This event has probability H²/n⁴, and the ordered fourth factorial count from those diameters alone contributes a limiting H²/16 concentrated at x=0. The putative Poisson fourth measure has no such atom in x. At orders greater than four the expectations in the same compact window diverge. These rare events need not obstruct weak convergence. Stationarity and an absence of parallel pairs alone do not characterize a Poisson law, as illustrated by [Kallenberg's counterexample to Davidson's conjecture](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/counterexample-to-r-davidsons-conjecture-on-line-processes/B6A83569974CC681D45D26526900089F).

## 4. From a local law to a proportion of cells

A related local-to-global strategy for tessellations made by random geodesics appears in [Athreya, Lalley, Sapir and Wroten, Theorem 3 and §9](https://arxiv.org/pdf/1708.09830#page=6). Here we use compact cell windows and a matching total count for the polygon. We count only polygons bounded by straight segments, so the circular caps outside the vertex hull never contribute.

For a positive continuous density f on unoriented normals let Λ_j(f) denote the intensity of centroids of j-sided cells in the stationary Poisson line process of intensity f(θ)dθ du. Let Λ(f) be the intensity for all cells. All cells are bounded almost surely. For any fixed rational point, lines cutting off four narrow angular sectors around the coordinate axes enclose the point in a bounded polygon almost surely, and all open cells contain rational points. Simplicity and general position hold by the continuous line measure.

The count-weighted typical cell means the Palm law of the centroid process. Its probability of j sides is Λ_j(f)/Λ(f), obtained by counting centroids in a unit-area window. The cell containing a uniformly sampled point is biased by area. Below X locates the observation window, while centroids count the cells in that window.

Assign each cell to its leftmost vertex, almost surely unique. Each simple intersection is assigned exactly one cell, the one whose two rays at that vertex have increasing first coordinate. The intensity is unchanged by replacing an anchor by a translation-covariant one. For example, partition the plane into half-open unit boxes and sum the expected transports from box 0 to box k over integer k. By stationarity this equals the expected transport into box 0 from all boxes. The change from the two offsets to the intersection point therefore gives

    Λ(f) = (1/2) ∫₀^π ∫₀^π |sin(θ−φ)| f(θ) f(φ) dθ dφ.

In particular Λ(1)=π. Write f_x for the angular density in (2.1). Then

    ∫_D Λ(f_x) dx = 1/24.                                     (4.1)

Indeed the integral is half the ν⊗ν mass of ordered pairs with intersection inside D. Two independent chords with four independent uniform endpoints cross with probability 1/3 by the three pairings in cyclic order. The mass of ν is 1/2.

Assume (P). For R>1 count the j-sided cells with centroid in the unit disk and closure inside the open radius-R disk in rescaled coordinates. This depends only on the lines meeting the latter disk, and is continuous at configurations in general position away from tangencies or anchor and vertex positions on the test circles. The conditional Poisson law gives these exceptions probability zero. Truncate the count at any fixed integer to apply weak convergence. The window is inside the original polygon with probability tending to one, because X is interior almost surely and the inscribed regular polygons exhaust each compact subdisk eventually. The same holds for independent uniform vertices by almost sure denseness. Inside such a window, supporting lines and actual chords give the same cuts.

For a given arrangement each face contributes to the integrated count with probability at most n^(−4), the ratio of the radius-n^(−2) disk area to π. Letting the truncation and R tend to infinity gives

    liminf E A_j(n)/n⁴ ≥ ∫_D Λ_j(f_x) dx.

For deterministic polygons the expectation is redundant. The total face count divided by n⁴ tends to 1/24, by Poonen–Rubinstein for regular polygons and the elementary simple intersection count for random vertices. Summing the lower bounds for every other j and using (4.1) forces equality for each j. Thus the limiting quadrilateral proportion under (P) is

    P₄ = 24 ∫_D Λ₄(f_x) dx.                                   (4.2)

Only weak convergence on the relevant compact subdisk is needed for the corresponding one-sided lower bound, by restricting X to that subdisk.

## 5. A lower bound for the anisotropic mixture

For a positive continuous angular function f, write G(f) for its geometric mean over [0,π) and M(f) for its arithmetic mean. The following useful bound compares quadrilateral intensities.

    Λ₄(f) ≥ Λ₄(1) G(f)^4 / M(f)^2.                           (5.1)

To prove it integrate over ordered quadruples of supporting lines with base measure ∏ dθ_i du_i. Sum over their bounded quadrilateral cells Q with centroid in the unit-area disk centered at the origin. The integrand for each such Q is

    (1/4!) (∏ f(θ_i)) exp(−∫₀^π width_Q(θ) f(θ) dθ),

where width is projection length onto v(θ). Indeed the four lines determine the candidate and the exponential is the probability that no further line meets its interior. This is the Poisson factorial integration formula, also obtained by first restricting Q and the lines to a bounded window and conditioning on the Poisson count there. Every actual quadrilateral is counted 4! times. Rotating the directions, offsets represented with the appropriate signs, and Q together preserves the base measure and the centroid condition. Jensen's inequality applied to the exponential of the logarithm averaged over rotations gives the lower integrand

    (1/4!) G(f)^4 exp(−M(f) ∫₀^π width_Q(θ) dθ).

Its integral is G(f)^4 Λ₄(M(f))/M(f)^4. Dilation gives Λ₄(c f)=c²Λ₄(f) for positive scalars c, proving (5.1).

The exact isotropic probability from Tanner is

    p₀ = Λ₄(1)/π = π² log 2 − 1/3 − 7π²/36 − (7/2)ζ(3).

At x of radius r rotate coordinates to put x on the first axis. Set t=(1−r²)^(1/6). Omitting the factor 1/(2π²), the angular density is

    f(θ) = (t⁶ cos²θ + sin²θ)^(−1/2).

Change local spatial coordinates by (z₁,z₂) ↦ (z₁,t z₂). In the new normal angle φ, tan θ=t tan φ, the angular Jacobian is t/(cos²φ+t²sin²φ) and the old offset is the new offset divided by √(cos²φ+t²sin²φ). Thus the transformed density equals

    g_t(φ) = 1/((cos²φ+t²sin²φ) √(t⁴cos²φ+sin²φ)).

Since areas are multiplied by t, the original intensity equals t times the transformed intensity. In particular Λ₄(f_x)=t Λ₄(g_t)/(4π⁴). The mean of log(a²cos²φ+b²sin²φ) is 2 log((a+b)/2) for a,b>0, by averaging the logarithm of the squared modulus of ((a+b)+(a−b)exp(2iφ))/2 and expanding log(1+z) in its convergent series. Hence

    G(g_t)=8/((1+t)²(1+t²)).

Applying (5.1) to (4.2) and substituting r dr=−3t⁵ dt gives

    P₄ ≥ (12 p₀/π²) I,
    I = ∫_{1/5}^1 3 t⁶ G(g_t)^4 / M(g_t)^2 dt.                (5.2)

We have discarded the positive contribution from t<1/5. The retained region is the compact disk r≤√(1−5^(−6)). In particular the entire lower bound uses only this disk.

## 6. Integer certificate

The companion [certificate.py](certificate.py) uses Python 3.10 or later with no external packages. Run it with assertions enabled. Its SHA-256 is 97b112c11eb18210221d0cbc284d53284771d87df9ae2085211548abcbc44c5e.

For fixed t the trapezoidal average on φ_j=jπ/(2m), 0≤j≤m, with endpoint half weights and total weight m, is an **upper** bound for M(g_t). To prove this, write g_t as the product of inverse first and inverse half powers of positive affine functions of cos(2φ). The gamma integral for each negative power represents the product as a positive mixture of functions exp(a cos(2φ)) with real a, including a positive constant factor in the mixing measure. The discrete average is the average on 2m equally spaced roots of unity in the angle 2φ. Both discrete and continuous averages kill odd powers of cosine. For even powers the exponential expansion of cosine powers has nonnegative coefficients. The discrete average retains all multiples of 2m whereas the continuous average retains only the constant term. Expanding each exponential, or its symmetrization cosh, proves the bound. The gamma integral can now be integrated by positivity.

Take m=100 and a t-grid with spacing 1/16000. Both G(g_t) and M(g_t) are decreasing, the latter by pointwise monotonicity. On each interval use the geometric mean at the right endpoint, the certified upper trapezoidal mean at the left endpoint, and the exact integral of 3t⁶. The script computes enclosures of sin²φ_j=(1−cos(jπ/m))/2 by Taylor bounds of degrees 40 and 42, with rational bounds on π from Machin's identity. At the two endpoints the values are exact. Lower bounds for the two denominator factors of g_t follow by directed integer rounding and integer square root, using the upper bound on sin²φ for the first and its lower bound for the second. Each angular summand is then rounded up and each t-interval contribution down, all at scale 10¹². A partial positive series for log 2 and the integral upper bound for the tail of ζ(3) give the required lower bound on p₀. The certified results rounded down are

    p₀ > 0.381466223059,
    I  > 0.808916767615,
    P₄ > 0.375181510713,
    P₄/24 > 0.015632562946 > 1/64.

These bounds apply to the Poisson mixture, with the transfer to the regular polygon conditional on the local convergence described above.

## 7. Independent uniform vertices

For the random inscribed n-gon, fix x in the open disk. The local process comes from all unordered pairs of n independent uniform vertices. Test its factorial moments on bounded line windows with boundary of μ_x-measure zero. For ordered lists of j different chords with disjoint endpoints, the contributions factor by independence and the number of lists is (n)_(2j)/2^j, where (n)_k is the falling factorial. By the single-chord law in §2 the probability of hitting a given rescaled line window B is 2μ_x(B)/n²+o(n^(−2)). These disjoint contributions therefore have the required Poisson limits.

For a pattern on v distinct endpoints with c connected components there are O_j(n^v) possible lists. Keep a spanning tree in each component and reveal the points from the roots outwards. Given a parent vertex, a new independent endpoint gives a chord direction uniform modulo π. The probability the line comes within H/n² of x is O_{x,H}(n^(−2)), uniformly in the parent since its distance from x is at least 1−|x|. The contribution is O_{j,x,H}(n^(2c−v)), tending to zero whenever any component contains more than two vertices. This proves joint factorial moment convergence for counts in any finite list of disjoint bounded continuity windows. For a general Poisson approximation theorem for images of tuples see [Decreusefond, Schulte and Thäle, Theorem 3.1](https://arxiv.org/pdf/1406.5484#page=13). The independent Poisson counts are moment determinate, so this proves convergence of the local point processes. Integration of bounded tests over x gives (P).

Almost surely there are no triple crossings in the interior, since a further independent endpoint would have to give a prescribed chord direction. Hence the total number of faces is 1+n(n−3)/2+binom(n,4). Sections 4–6 prove the claimed limiting ratio for expectations. To get almost sure convergence, count bounded faces of the full supporting lines inside the unit disk by first drawing the chords there. The outside of the convex polygon within the disk consists of n circular caps, so polygonal quadrilaterals are counted exactly inside the hull. Replacing one vertex deletes and inserts at most 2(n−1) chords. A single insertion crosses at most binom(n,2) existing chords and splits at most 1+binom(n,2) faces, altering the quadrilateral count by at most twice that number. The same bound holds for deletion. Bounded differences therefore give an exponentially small tail in n for each fixed positive deviation of A₄(n)/n⁴ from its expectation. Summability gives almost sure convergence along an infinite sequence of independent sampled vertices.

The proof here uses independent new endpoints in a spanning tree. It does not extend to the equally spaced vertices. The remaining arithmetic issue for A067151 is whether the regular chords have the requisite joint local distribution or whether higher-order dependencies change the limiting face counts.


## 8. A sufficient absolute-continuity test and what it would require

### 8.1. Precise criterion and prior work

Consider any subsequential joint limit from §3. Fix a center x outside the null set there, and write Q for the conditional law of its limiting configuration ξ. Write μ=μ_x for its first moment measure. The following proof uses exactly the three conclusions of §3 that Q is stationary under all translations, μ has a diffuse angular density, and the second factorial measure is μ⊗μ. Simplicity follows from the latter. The law Q concerns the full configuration of lines. It is different from the Palm law of cell centroids in §4.

Let ℒ be the unoriented line space of §2 and ℕₗ the space of locally finite counting measures on ℒ with its vague Borel structure. Both are standard Borel spaces. For nonnegative Borel tests H define the reduced Campbell measure by

    C!(H) = E_Q ∑_{ℓ∈ξ} H(ℓ,ξ−δ_ℓ).

Its first marginal is μ, finite on bounded offset windows. Disintegrating gives C!(dℓ,dη)=μ(dℓ)Q!_ℓ(dη). The law Q!_ℓ is the environment seen with a line sampled by intensity and that very line removed. It is a regular conditional law through this disintegration, without conditioning on a positive probability of containing a prescribed line.

**Criterion (AC).** Suppose C! is absolutely continuous with respect to μ⊗Q. Equivalently Q!_ℓ is absolutely continuous with respect to Q for μ-almost every ℓ. Then Q is Poisson of intensity μ.

The equivalence follows by Fubini in one direction, and in the other by taking a joint Radon–Nikodym derivative and using uniqueness of disintegration. The assertion is on the full configuration sigma-field. Having separate absolute continuity on each bounded window alone does not imply it.

This criterion belongs to the classical theory of stationary line processes. See [Papangelou, The conditional intensity of general point processes and an application to line processes, p. 207](https://doi.org/10.1007/BF00533242) and [Kallenberg, On the structure of stationary flat processes II, Theorem 4.2](https://doi.org/10.1007/BF00531602) for related and more general routes from Palm or conditional intensity regularity to Cox structure. In the present setting a Cox representation would already be Poisson. Indeed if Λ were the random directing measure, the variance of Λ(B) would be zero for every bounded B by the second factorial identity, whence Λ=μ almost surely by a countable generating family. We give a direct argument below so that the precise hypothesis and its use here are explicit.

### 8.2. Invariance of the reduced law

Write T_a for translation of lines or configurations by a∈ℝ². In (θ,u) coordinates T_a adds a·v(θ) to u. Both C! and μ⊗Q are invariant under the simultaneous action on the distinguished line and the residual configuration. The first assertion follows by changing ξ to T_aξ in the defining sum. Thus a measurable density g=dC!/d(μ⊗Q) satisfies

    g(θ,u+a·v(θ),T_aη) = g(θ,u,η)

almost everywhere for each fixed a. Intersect the full-measure sets for rational vectors a, and disintegrate in θ. For almost every θ the equalities hold in du⊗Q for every rational vector.

For such a fixed θ, truncate g at each positive integer. These bounded functions belong to L² on each compact u-window times configuration space. Translation acts continuously in this local L² topology. Indeed one can first use a cutoff in a slightly larger u-window, approximate there by bounded continuous functions of compact u-support, and use continuity of T_a in the vague topology and dominated convergence. The approximation errors are controlled by invariance of du⊗Q. By density of the rational vectors, the equalities for each truncation hold in local L² for all vectors a. This step permits choosing a direction that depends on θ. Now take a to be rational multiples of the tangent vector perpendicular to v(θ). Fubini and countability give, for almost every u and all truncations, invariance in L²(Q) along these multiples, hence along the entire tangent by strong continuity.

For clarity, almost every one-dimensional direction has the same invariant vectors in L²(Q) as the full translation group. Let V_e be the closed subspace fixed by translations along direction e, and V the full invariant subspace. The orthogonal projection onto V_e commutes with all translations because the group is abelian and acts unitarily. If e and f are different unoriented directions, the projection onto V_f maps V_e into V_e∩V_f=V. It therefore kills V_e ∩ V^⊥, since it fixes V. Thus the subspaces V_e ∩ V^⊥ for distinct e are mutually orthogonal. Only countably many can be nonzero in the separable Hilbert space L²(Q). The angular marginal on each bounded offset window has no atoms, so these exceptions have zero measure.

Consequently for μ-almost every ℓ, all truncated densities g(ℓ,·) are invariant under the full group in L²(Q). Passing to the limit by monotone convergence in integrals, Q!_ℓ itself is invariant under all translations of the environment, with ℓ held fixed.

### 8.3. Identifying the law by spatial averaging

Let B be a line set in |u|≤H₀, and F a bounded Borel function of the configuration restricted to |u|≤H₁. For R>0 write

    A_R F(η) = (πR²)^(−1) ∫_{|a|≤R} F(T_{−a}η) da.

By the invariance just proved,

    ∫_B Q!_ℓ(F) μ(dℓ) = E_Q ∑_{ℓ∈ξ∩B} A_R F(ξ−δ_ℓ).

Removing a line can affect this average only on a strip of width 2H₁ crossing the radius-R disk. Its area is at most 4RH₁. Uniformly in the line and the configuration the change is bounded by 8H₁‖F‖∞/(πR). The displayed right side therefore differs from E_Q[ξ(B)A_R F(ξ)] by at most that bound times μ(B).

By stationarity and Fubini,

    E_Q[ξ(B)A_R F(ξ)] = E_Q[F(ξ) ∫ w_R(ℓ) ξ(dℓ)],
    w_R(ℓ) = (πR²)^(−1) ∫_{|a|≤R} 1_B(T_aℓ) da.

Once more 0≤w_R≤4H₀/(πR), and ∫w_R dμ=μ(B). The second factorial identity gives

    Var_Q(∫ w_R dξ) = ∫ w_R² dμ ≤ 4H₀ μ(B)/(πR).

Hence the random integral converges to μ(B) in L². Letting R tend to infinity shows ∫_B Q!_ℓ(F) μ(dℓ)=μ(B)Q(F). These identities on bounded line sets and local cylinder events extend by a monotone class argument on increasing windows to C! = μ⊗Q.

This equality characterizes the Poisson process directly. For disjoint bounded line sets B_i, put G(z)=E_Q ∏ z_i^{ξ(B_i)} with all z_i in (0,1). Differentiating under the expectation is justified locally by the finite first moments. The reduced Campbell equality gives ∂G/∂z_i=μ(B_i)G. Together with the limit 1 at the all-ones vector this gives the generating function of independent Poisson counts of means μ(B_i). This proves the criterion.

### 8.4. A test formulated before taking the limit

There is a way to state a sufficient estimate using only regular polygons and fixed continuous tests. For a subsequence of n, let

    C_n(H) = E ∑_{ℓ∈Ξ_n} H(X,ℓ,Ξ_n−δ_ℓ),
    M_n(H) = E ∫ H(X,ℓ,Ξ_n) μ_X(dℓ).

Take bounded continuous real H depending on a bounded configuration window, supported in x in a compact subdisk K of D and in the distinguished line variable |u|≤L. For instance one may use bounded continuous functions of finitely many integrals against continuous compactly supported line tests, multiplied by continuous compactly supported functions of (x,ℓ). A sufficient condition is that for each K and L there be a common finite constant C(K,L) such that every fixed such H satisfies

    limsup_n ( |C_n(H)| − C(K,L) √M_n(H²) ) ≤ 0.               (8.1)

The constant must be independent of the size of the configuration window and of the test. The test must be fixed before n tends to infinity. On compact center sets all these expressions are finite.

To prove sufficiency, pass to any further joint weak limit as in §3. The M_n integrals converge by the continuity and local boundedness of (2.1). For C_n the sum on a bounded distinguished window is a continuous functional for the indicated continuous tests. Indeed the atoms on a slightly larger window with limit-null boundary can be matched with multiplicities under vague convergence, and subtraction of each matched atom preserves vague convergence. A continuous cutoff vanishing outside the original window avoids boundary terms. The sums are uniformly integrable by the second-moment bound in §3, using a slightly larger compact subdisk. Thus (8.1) passes to the limit.

On the interior of each K and each offset window this bounds the limiting reduced Campbell functional in L² of the limiting reference measure dx μ_x(dℓ)Q_x(dη)/π. The test algebra generates the Borel sigma-field and is dense in that L² space by bounded monotone classes and compact cutoffs. Riesz representation gives an L² density, and equality on the test algebra identifies the two measures with this density. Exhausting by compact windows and disintegrating in x gives (AC) for almost every x. By §§8.1–8.3 every joint limit is then the Poisson mixture (P). Tightness and uniqueness of subsequential limits give convergence. One may localize the same argument to open subdisks by using compact subsets there.

**What remains.** In the class of limits proved in §3, (AC) is equivalent to the Poisson conclusion. Conversely, given (P), the reduced Campbell formula and the convergence of these fixed tests give (8.1) with the constant equal to the square root of the reference mass of the distinguished compact window. Thus the sufficient estimate offers a different type of target, a uniform norm bound instead of evaluating all limiting distributions. We have no proof that this is easier for the regular grid. It is important that (8.1) takes a limit before varying the test. At fixed n, the distinguished direction under C_n is on a finite grid and under M_n is diffuse, so ordinary absolute continuity already fails. The unconditional second-moment calculation controls C_n on bounded tests by their supremum norm but does not supply the L² estimate in (8.1). The regular-polygon question remains open here.

## 9. Equivalence with a thin lattice strip

There is a further arithmetic reformulation of (P). For 0≤s<1 put

    β_x(s) = arccos(x·v(πs))/π,       F_x(s) = (β_x(s)−s)/2.

Use ⟨u⟩ = u − floor(u+1/2). Form the random point measure

    Z_n = sum over 0≤m<n of δ_(m/n, n⟨nF_X(m/n)⟩).

Then (P) is equivalent to joint local weak convergence of (X,Z_n) to (X,Z) with Z a unit intensity Poisson point process ds dy independent of X. This is a reformulation of the outstanding arithmetic question.

In fact the chords with normal angle πm/n have offsets cos(πd/n), where 1≤d<n and d has the same parity as m. Their endpoints have indices (m±d)/2 modulo n. This lists each unordered pair once. On every fixed compact subdisk the values of β stay bounded away from 0 and 1. A bounded rescaled offset requires |d−nβ|=O(1/n) uniformly by the derivative of the cosine in that range. There is only one possible d, the nearest integer to nβ of the correct parity. Writing y=n⟨nF_X(m/n)⟩ gives d−nβ=−2y/n. Conversely bounded y puts the chosen d in the allowed range for large n. Taylor expansion gives

    u = n²(cos(πd/n) − cos(πβ)) = 2π sin(πβ)y + O(n^(−2)).

The map (s,y) ↦ (θ,u)=(πs,2π sin(πβ_x(s))y) is continuous and locally invertible off the angular seam. On compact subdisks it and its inverse take bounded windows to bounded windows. Its Jacobian is 2π² sin(πβ), mapping ds dy exactly to μ_x. For bounded windows the expected counts in an angular seam strip of length ε are O(ε+1/n) on each compact subdisk, by summing the O(n^(−2)) areas of the corresponding chord strips. The same estimate for Z_n follows from the bounded-y implication. Thus continuous tests may first be cut off away from the seam, and the Taylor errors vanish using the bounded first moments. Exhausting D by compact subdisks proves the asserted equivalence in both directions.

For comparison, [Cheng, Lebowitz and Major](https://www.renyi.hu/~major/articles/latt.pdf) study moments for a randomly shifted thin region between enlarged ovals. [Major](https://static.renyi.hu/~major/articles/poiss.pdf) studies Poisson limits with a random strip and scale. Our family above is fixed by the two coordinates of X and the scale n is deterministic. We have not established the required joint limit for this family.

## Lean appendix

[Rotation.lean](Rotation.lean) checks the exponential Jensen bound for the product of k positive directional weights times an exponential cost on a probability space. It also verifies that the rational inputs p≥0.381466 and I≥0.808916 suffice for a gap exceeding 7/10⁶ in the coefficient of n⁴ above 1/64. Under a corresponding subsequential lower bound, even allowing an additive error of 7/10⁶, this excludes convergence to 1/64. The inputs to these lemmas, the geometric transfer and the unproved regular-polygon limit are outside the Lean appendix.
