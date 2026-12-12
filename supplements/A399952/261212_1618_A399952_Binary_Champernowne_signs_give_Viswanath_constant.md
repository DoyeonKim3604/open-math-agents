# Binary Champernowne signs give Viswanath's constant

## Statement

Let \(c_0c_1\cdots=0\,1\,10\,11\,100\,101\,\ldots\) be the concatenation of the ordinary binary expansions of all nonnegative integers, with no extra zeros. Set \(a_0=0,\ a_1=1\) and
\[
 a_{i+2}=a_{i+1}+(2c_i-1)a_i.
\]
Then
\[
 \lim_{n\to\infty}|a_n|^{1/n}=\rho,
\]
where \(\rho\) is Viswanath's constant for independent fair signs. In particular the limit is in \([1.1319882487943,1.1319882487944)\).

This answers the conjecture in [OEIS A399952](https://oeis.org/A399952). The identification with the independent-sign exponent is the mathematical conclusion. The last interval uses a numerical certificate from the preprint cited below. This manuscript gives a mathematical proof. Formal verification of the complete argument remains separate.

## 1. The matrices and a trivalent tree

Write \(s_b=2b-1\) for a bit \(b\) and set
\[
 B_b=\begin{pmatrix}0&s_b\\1&1\end{pmatrix},\quad
 A=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\quad
 J=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
 L=\begin{pmatrix}1&-1\\1&0\end{pmatrix},\quad
 K=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\]
The product of the \(B_b\)'s in reading order takes the row \((0,1)\) to \((a_n,a_{n+1})\) after \(n\) digits. We will use
\[
 G_b=A^{-1} B_b A=J^b L,\qquad
 G(w)=G_{w_1}\cdots G_{w_\ell}.
\]
Thus in the exact matrix product \(G(c_0\cdots c_{n-1})\) the top row is \((a_{n+1},-a_n)\). In the group calculations we identify matrices differing by a global sign. The norm \(\|g\|\) is the sum of the absolute values of the four entries. It is submultiplicative and \(\|g^{-1}\|=\|g\|\) on these unimodular matrices.

Let \(\Gamma=\langle A,L,K\rangle\) modulo sign and \(H=\langle L,K\rangle\). The relations \(L^3=K^2=A^2=1,\ KLK=L^{-1},\ AK=KA=J\) hold modulo sign. The six matrices \(L^iK^j\), \(0\le i<3,\ 0\le j<2\), are distinct and comprise \(H\).

Form the graph of left cosets \(gH\), with undirected edges \(\{gH,gAH\}\). Its basepoint is \(o=H\). A walk starting at \(o\) without immediate reversals, of length \(d\ge1\), has endpoint
\[
 h_0 A L^{e_1}A\cdots L^{e_{d-1}} A H,\quad h_0\in H,\quad e_j=\pm1.
\]
Indeed between crossings of \(A\) any factor \(K\) moves right by the displayed relations. An intervening \(1\) or \(K\) alone immediately reverses the last edge. To check that no walk of the displayed form closes, set
\[
 U=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
 V=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
\]
Modulo sign \(JALJ=V,\ JAL^{-1}J=U\). Closing would force the nonnegative product \(W=\prod_{j=1}^{d-1}JAL^{e_j}J\) to belong to \(JHAJ\) modulo sign. Each of those six matrices has entries of both signs, by direct multiplication. This also excludes a loop or the coincidence of two of \(AH,LAH,L^{-1}AH\) (the latter would give a closed expression of length two). The graph is connected by construction, hence is a trivalent tree. The action of \(H\) on its three neighbors is the faithful \(S_3\) action. In particular **an ordered path of two edges has trivial pointwise stabilizer**. Both \(G_b\) belong to \(\Gamma\) and each digit moves the current vertex by zero or one edge when multiplying on the right.

Write \(d(g)=\operatorname{dist}(o,go)\). For \(d(g)=d\ge1\) the calculation gives
\[
 g=h_0 J W J A h_1,\qquad h_0,h_1\in H .
\]
The word \(W\) consists of \(d-1\) positive unit shears (nonnegative matrices), one for each internal turn of the path in traversal order. Moving a factor \(K\) through the expression reverses all the exponents in sign without changing their order, thus interchanging \(U,V\). In detail, for a given initial edge the possible starting frames differ on the right by \(K\), after which the next turn fixes each exponent. A subpath read with the frame induced by the whole path therefore uses the corresponding consecutive subword of \(W\). An alternate frame interchanges the letters, which leaves the norm unchanged by conjugation by \(K\).

Each row of \(h_0J\) and each column of \(JAh_1\) has all its nonzero entries of the same sign and all entries have absolute value at most 1. This follows by substituting the six choices for \(h_0,h_1\). No cancellation occurs inside any resulting entry. By invertibility every entry of \(W\) contributes somewhere. Hence
\[
 \|W\|\le\|g\|\le4\|W\|,\qquad
 \log\|g\|\le C(d(g)+1)                                      \tag{1}
\]
for an absolute \(C\), including \(d=0\) for the log bound. If both shears occur then \(W\) has all entries positive. Its two row sums have ratio in either order at most \(d\). Starting from \((1,1)\), each of the \(d-1\) shears adds one component to the other, increasing the larger-to-smaller ratio by at most one. The same bound holds within each row. Starting with a coordinate vector, the first time both components become positive they are both 1. Thus the smaller row sum is at least the total sum divided by \(d+1\), and the smaller entry in that row is at least its sum divided by \(d+1\). Consequently
\[
 |g_{ij}|\ \ge\ \frac{\|g\|}{4(d+1)^2}\quad\text{for every entry}.                 \tag{2}
\]
If the two shears do not both occur then \(\|W\|=d+1\).

We also need a lower bound for joining paths. If a geodesic is partitioned into \(m\) nonempty consecutive segments, with lengths \(d_i\) and group increments \(g_i\) between chosen endpoint frames, then
\[
 \log\|g\|\ \ge\ \sum_{i=1}^m\log\|g_i\|
       -\sum_{i=1}^m\log(4(d_i+2)).                          \tag{3}
\]
Indeed the subwords \(W_i\) are separated in \(W\) by one shear at each junction, and a shear dominates the identity entrywise. For any nonnegative matrix \(X\), \(\|XW_i\|\ge\|X\|\|W_i\|/(d_i+2)\) by the row-sum bound. Combine this with (1). Any two frames at an endpoint differ by multiplication by an element of \(H\), which does not affect the subword norm.

## 2. Typical binary strings have no long repeated arcs

For an independent fair word of length \(\ell\), let \(P\) denote its product. With \(\lambda=\log\rho>0\), we have
\[
 \ell^{-1}\log\|P\|\ \longrightarrow\ \lambda,\qquad
 \ell^{-1}d(P)\ \longrightarrow\ v>0
 \quad\text{in probability}.                              \tag{4}
\]
For the first limit use Viswanath's independent-sign theorem. For completeness the row \((0,1)\) becomes \((1,1)\) in one step. The row \((1,0)\) becomes \(\pm(0,1)\) in one step, hence \(\pm(1,1)\) after two. Apply the theorem to the corresponding tails, for both consecutive coordinates. Conjugation by \(A\) preserves the norm. For the second limit, \(\mathbb E d(P)/\ell\) tends to its infimum \(v\) by subadditivity. Partitioning the word into disjoint blocks of any fixed length and a bounded remainder, the weak law of large numbers gives an upper bound in probability by the mean distance per letter for that block length, up to an arbitrarily small error. Taking the infimum gives \((d(P)/\ell-v)_+\to0\) in probability, hence in mean by boundedness. Convergence of the means gives the same for the negative part. Equation (1) forces \(v>0\).

Here congruence of two oriented arcs means that a single element of \(\Gamma\) carries their vertices to one another in the indicated order. We claim that for each fixed \(\epsilon>0\), with probability tending to 1 the geodesic \([o,Po]\) contains no two distinct forward intervals of length at least \(\epsilon\ell\) congruent in the forward direction and no two intervals of that length congruent in reverse direction, **even allowing the same interval in the reverse case**.

First, the largest point mass of a length-\(s\) product is \(O(\theta^s)\) for some \(\theta<1\). To see this, three steps have among their possible products \(1,J,LJL^{-1},L^{-1}JL\). Hence six steps give positive mass to
\[
 J L J L^{-1}=U^{-2},\qquad J L^{-1}J L=V^{-2}
\]
and their inverses. These two generators form a free group. Indeed, nonzero powers of \(U^2\) take \(|x|<|y|\) into \(|x|>|y|\), and those of \(V^2\) do the reverse. An alternating reduced word beginning and ending with the same type of power is therefore nonidentity. If its two ends differ, conjugate by a suitable power of its first type so the new end powers are of that type and both nonzero.

Uniform averaging over the four generators and their inverses has \(\ell^2(\Gamma)\) norm at most \(\sqrt3/2\). Its graph on each orbit is a 4-regular tree. Weight each vertex at distance \(j\) from a root by \(3^{-j/2}\). The sum of neighboring weights divided by the weight at that vertex is at most \(2\sqrt3\). The symmetric weighted Schur bound, or the edge inequality \(2|xy|\le (w_y/w_x)|x|^2+(w_x/w_y)|y|^2\), gives the assertion after division by four. The six-step convolution is a convex combination with positive weight on this average and a contraction for the remainder. Its norm is strictly less than 1. Apply successive convolutions to the point mass at the identity to obtain the stated bound.

For two intervals with disjoint interiors, the endpoint vertices in traversal order occur at some times \(i<j\le k<l\) of the walk. This follows because the walk on a tree visits all vertices of its final geodesic in order, possibly with detours. Fix these times, and condition on the walk through time \(k\). There are at most six possible maps taking the first chosen endpoint of the first interval (or its last in the reverse case) to the vertex at \(k\). Each fixes a required vertex at \(l\), specifying at most six possible elements for the remaining increment. The conditional probability is \(O(\theta^{l-k})\). The union bound over at most \((\ell+1)^4\) choices suffices for intervals of linear length.

Overlapping intervals of common length \(s\) reduce to disjoint interiors at a fixed fraction of that length. In reverse order, take the first third of the left interval and the last third of the right interval, also valid when they coincide. In forward order let the shift be \(p>0\), swapping the intervals if necessary. If \(p\ge s/3\), take their first thirds. Otherwise iterate the translating element until the shift first reaches \(s/3\), which happens before \(2s/3\). The first \(\lfloor s/3\rfloor\) edges then give two disjoint copies because each intermediate translate lies in the first interval. Integer roundings do not affect a linear bound. This proves the claim.

All these typicality statements remain true with probability tending to 1 conditional on the first bit being 1, since that event has probability \(1/2\).

## 3. Consecutive binary suffixes prevent long reverse matches

Fix \(r\ge5\), put \(B=2^r\), and let \(s_i\) be the \(r\)-bit binary word for \(i\) including leading zeros, \(0\le i<B\). Write \(g_i=G(s_i)\). For a matrix \(P\) consider
\[
 T(P)=P g_0 P g_1\cdots P g_{B-1}.
\]

**Suffix obstruction.** There are no fixed group elements \(\alpha,\beta\) and integer \(j\) for which
\[
 g_i=\alpha g_{j-i}^{-1}\beta                                      \tag{5}
\]
holds at eight consecutive indices in range, with all reflected indices also in range.

For each even \(i\) with \(i+1\) also in this run,
\[
 g_i^{-1}g_{i+1}=L^{-1}JL,\qquad
 g_i^{-1}g_{i+1}=\beta^{-1}(g_\nu g_{\nu-1}^{-1})\beta,\quad \nu=j-i .
\]
If \(j\) is even, one such \(\nu\) is 2 modulo 4. The adjacent binary words ending in \(10,01\) have the same number of ones. Thus the right side has positive determinant and the left negative, impossible even modulo sign. If \(j\) is odd, the available \(\nu\)'s include \(4p+3,4p+1\) with the same \(p\). Indeed the first seven indices contain at least three even indices, and the corresponding three consecutive odd numbers in decreasing order include such a pair. The two matrix quotients on the right are the conjugates of \(J\) by \(D G_1\) and \(D G_0\), where \(D\) is the common prefix product of length \(r-2\). Equality would make \(G_0^{-1}G_1=L^{-1}JL\) commute with \(J\). But \(L^{-1}JL\) is represented up to sign by \(\left(\begin{smallmatrix}1&0\\2&-1\end{smallmatrix}\right)\), and conjugating by \(J\) negates the 2. This proves the obstruction for eight consecutive indices.

**Tree estimate.** Let \(D,q\) be positive integers with \(D\ge 5000 q\) and \(r\le q\). Call a product \(P\) good at this scale if \(D-q\le d(P)\le D+q\) and its geodesic has no pair of congruent arcs as forbidden in Section 2 of length at least \(q\). For any two good products \(P,Q\), arbitrary left translates of the two geodesics from \(o\) to \(T(P)o,T(Q)o\) cannot share a segment of length \(30D\) traversed in opposite directions. The products need not be different.

To prove this, put \(a_i=(P g_0)\cdots(P g_{i-1})\), with \(a_0=1\). On reducing the concatenation of the individual geodesics, the subpath of \(a_i[o,Po]\) from position \(2q\) to \(d(P)-2q\) survives for every \(i\). We call it the core. Each intervening path \(g_i\) has length at most \(q\). To check survival inductively, appending it can remove at most \(q\) edges of the preceding \(P\). The next \(P\) can lose at most \(q\) edges against what is left of \(g_i\) and fewer than \(q\) more against the preceding \(P\), since a longer cancellation would be a forbidden reverse match of two subpaths of \([o,Po]\). This last cancellation cannot reach through the preceding copy, which had lost at most \(2q\) edges at its beginning. The trailing suffix is treated by the same length bound. These reductions occur at the actual vertices of the tree, so the surviving paths are the stated translates.

Core lengths lie in \([D-5q,D+q]\), and consecutive starts are spaced between \(D-5q\) and \(D+2q\). The lower bound is the core length. For the upper bound use the original unreduced distance along the concatenation from one core start to the next. Gaps between cores have length at most \(5q\) from the two removed end portions and the connector. End gaps are at most \(3q\). These bounds hold in reverse reading as well since all cores within a single product have the same length.

Suppose an oppositely traversed common segment of length \(30D\) exists, with the coordinate increasing in the \(P\) direction. In it choose a \(P\)-core start \(p_0\) between \(5D\) and \(7D\) from the beginning. Its next eight starts \(p_i,\ 1\le i\le8\), are also in the segment. Let the reversed \(Q\)-cores be numbered in order along the same coordinate. Choose one of
\[
 z_0=p_0+\lfloor D/4\rfloor,\qquad z_0=p_0+\lfloor3D/4\rfloor
\]
at distance at least \(D/8\) from every reversed \(Q\)-core start. The two candidates are separated by \(D/2\) up to rounding, while starts have spacing at least \(D-5q\), so at most one candidate can fail this test. The chosen point lies inside a reversed \(Q\)-core, since gaps are at most \(5q\). Call its start \(t_0\), and the next eight \(t_i\). All exist in the common segment by its margins and the spacing bounds. With \(z_i=p_i+(z_0-p_0)\),
\[
 |(z_i-t_i)-(z_0-t_0)|\le 8\cdot 7q.
\]
In particular each \(z_i\) has at least \(q\) edges of margin in the respective two cores. Indeed the initial right margin in the reversed core is at least \(D/8-5q\), and its length is the same in all nine copies.

The paths of radius \(q\) about the \(z_i\)'s are translates of the exact same oriented path in \(P\). Within \(Q\), read backwards, they must have the same offset too, by absence of congruent distinct subpaths in \(Q\). Let the two original whole-path translates use group elements \(u,w\), let \(b_j\) denote the products before the \(j\)-th copy of \(Q\), and restore the actual \(P\)-copy indices \(i\). There is an integer \(c\) such that the matched \(Q\)-copies have indices \(c-i\). Thus
\[
 a_i^{-1}u^{-1}w b_{c-i}
\]
maps one fixed ordered two-edge marker of \(Q\) onto one fixed marker of \(P\) for nine consecutive \(i\). Since the marker stabilizer is trivial, these elements equal a single element \(C_0\). Comparing consecutive occurrences gives
\[
 C_0=(P g_i)^{-1}C_0 (Q g_{c-i-1})^{-1}.
\]
This is (5) with \(j=c-1,\ \alpha=P^{-1}C_0,\ \beta=Q^{-1}C_0^{-1}\) for eight consecutive \(i\), a contradiction.

## 4. Global cancellation and log norms

A concatenation of geodesic segments in a tree reduces to the geodesic between its endpoints by deleting adjacent traversals of an edge in opposite directions. The matched pairs of deleted edges are noncrossing in the original order. No pair lies in a single original segment. For any two distinct original segments, the matches between them form a single possibly empty interval in each, traversed oppositely. One way to see this is to process the original segments in order with a stack of uncancelled edges. Each new geodesic deletes a suffix of the stack against its own prefix and appends its remaining suffix. Once an edge is appended, the rest of that segment is appended without further deletions because it has no backtrack. Every earlier segment occupies at most one interval on the stack. The simple graph joining segments that exchange at least one deleted pair has no crossing chords when drawn on a circle in order. Thus for \(M\) segments it has at most \(2M\) edges, by completing to a triangulation (also immediate for \(M\le2\)). The same bound applies to any subset of segments with its own cardinality.

Suppose \(M\) good products \(T(P)\) are interspersed with other words of total digit length \(E\). Reduce each good product to its geodesic, and use individual steps for the other words. The number of edges lost **from the good geodesics** during this further reduction is at most
\[
 120DM+E.                                                        \tag{6}
\]
Indeed good-good interactions remove fewer than \(30D\) edges from each side by Section 3 and there are at most \(2M\) interacting pairs. Good-other interactions use at least one other edge per deleted good edge.

There were \(MB\) original copies of \(P\) from good products. Inside each, the central part of length \(d(P)-4q\) survived the first reduction. The second reduction retains a single subsegment of it, possibly empty. Denote its length by \(l_i\) and the corresponding original product by \(P_i\). Therefore
\[
 \sum_i(d(P_i)-l_i)\ \le\ 4qMB+120DM+E.                        \tag{7}
\]
Let \(F\) be the whole product. Choose a group frame at each vertex of its geodesic, fixing the endpoints to be \(1,F\) if the length is positive. A retained segment has increment \(f_i\) in these frames. Comparing with the original copy and bounding its discarded initial and final paths by (1) gives
\[
 \log\|f_i\|\ \ge\ \log\|P_i\|-C_1(d(P_i)-l_i+1).
\]
Indeed after translating its starting frame back to that copy, one can write \(P_i=u_i f_i v_i\), with the distances of \(u_i,v_i\) exactly the two discarded lengths. For an empty retained segment the right side is nonpositive on taking \(C_1\) large enough, so it can be omitted. Partition the final geodesic into retained nonempty segments and the gaps between them, including exterior gaps. There are at most \(2MB+1\) parts, of total length at most the total digit length \(N\). Apply (3), using nonnegative log norms on gaps and Jensen's inequality on the logarithmic costs. With \(p=2MB+1\), this yields
\[
 \log\|F\|\ \ge\ \sum_{i=1}^{MB}\log\|P_i\|
 - C_1(4qMB+120DM+E+MB) -p\log(4(2+N/p)).                      \tag{8}
\]
Here \(x\log(4(2+N/x))\) is increasing for \(x>0\). If the final path has length zero, all retained parts are empty and the same bound follows directly from (1) and (7). This argument controls the change of log norm under cancellation without replacing it by a constant multiple of path length.

## 5. Every prefix of the binary concatenation

Take an arbitrary prefix of \(N\) digits. Let \(k\) be the binary length of the last integer touched. Thus \(k\to\infty\) and \(N\ge (k-1)2^{k-2}\) for large \(k\). Ignore for the moment lengths below \(k-\lfloor\sqrt{k}\rfloor\), contributing \(o(N)\) digits. For every remaining length \(j\), group the integers in runs of \(B=2^r\) starting at multiples of \(B\). The length class begins at such a multiple. There is at most one unfinished run in the prefix, of at most \(Bk\) digits. Each complete run has product \(T(P)\) for the \((j-r)\)-digit binary prefix shared by that run. In the complete class those prefixes run once over all binary words of length \(j-r\) beginning with 1.

Choose arbitrary \(\eta>0\), \(0<\delta<v/10000\), and put
\[
 D=\lfloor vk\rfloor,\qquad q=\lceil\delta k\rceil .
\]
For all sufficiently large \(k\) the size requirements in Section 3 hold. Keep runs whose prefix product is good at this scale and satisfies \(|\log\|P\|/k-\lambda|\le\eta\). By (4) and Section 2 the proportion excluded in each **complete** length class is \(o(1)\), uniformly over these lengths, because \((j-r)/k\to1\) uniformly. Even if the final class is only partially used, the sum of the lengths of the completed classes and the entire last class is \(O(k2^k)=O(N)\). Hence the total length of all excluded digits, including the earlier lengths and any unfinished run, is \(E=o(N)\). This argument needs no distribution estimate for an arbitrary initial fraction of a class.

Let \(M\) count retained runs. Since each contains \(B\) integers of length \(k(1+o(1))\), we have \(MBk/N\to1\). The last term of (8) is \(O(N\log k/k)=o(N)\). By (8) and submultiplicativity for the opposite inequality,
\[
 \lambda-\eta-C_1(4\delta+120v/B)
 \ \le\ \liminf_{N\to\infty}\frac{\log\|G(c_0\cdots c_{N-1})\|}{N}
 \ \le\ \limsup_{N\to\infty}\frac{\log\|G(c_0\cdots c_{N-1})\|}{N}
 \ \le\ \lambda+\eta .
\]
For the upper bound the \(MB\) suffixes cost at most \(rMB\log 3=o(N)\), and the excluded digits cost at most \(E\log 3\). The constants in (8) are absolute. Let \(\eta,\delta\) tend to zero and then let \(r\) tend to infinity. We have proved convergence to \(\lambda>0\) along **all** prefixes.

Finally \(d(G)\le N\). By exponential growth and (1), eventually \(d(G)>0\) and both types of shears must occur, or else the norm would be \(O(N+1)\). By (2) every coordinate is eventually nonzero and the logarithm of its absolute value differs from the log norm by \(O(\log N)\). In particular the entry \(-a_N\) has the same exponential rate. This proves the claimed limit.

## Sources and scope

- [OEIS A399952](https://oeis.org/A399952), [A030190](https://oeis.org/A030190), and [the formal problem](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a399952.lean) give the initial values, digit convention and target.
- [D. Viswanath, Random Fibonacci sequences and the number 1.13198824…, Math. Comp. 69 (2000)](https://doi.org/10.1090/S0025-5718-99-01145-X) gives the independent-sign theorem used in (4). See also [Janvresse, Rittaud and de la Rue, Theorem 1.1](https://doi.org/10.1007/s00440-007-0117-7).
- [N. Alibabaei, Constellations for Lyapunov exponents, Example 2.1, pp. 7–8](https://arxiv.org/pdf/2610.34306#page=8) reports a certified expansion beginning \(1.131988248794306149220\ldots\) for the very same independent-sign matrices \(B_b\). This supplies the numerical interval. The transference argument in Sections 2–5 does not use its decimal digits.
- Earlier [Left to Solve notes](https://lefttosolve.com/p/oeis-a399952) #442926, #694723, #2053741, #2067546 discuss the obstacle to a lower bound based only on normality. The critical extra input here is the ordered list of binary suffixes, used in (5).
- A second enclosure uses a [rational certificate](261212_1619_A399952_Viswanath_constant_rational_certificate.md) and [verification code](261212_1617_A399952_비슈와나트_상수_유리수_구간_인증.py).
