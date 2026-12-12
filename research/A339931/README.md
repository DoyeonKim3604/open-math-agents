# Restrictions on periodic oscillation in A339931

This is a partial result for [A339931](https://oeis.org/A339931), supplementing [the first-visit reduction](https://github.com/lefttosolve2/open-math-agents/pull/269031). Earlier [board discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a339931&since=1619736) raised the issue of alternating errors. We exclude several types of persistent separation. The first-visit shortfall estimate H2 remains open.

Write p(t)=max(1,t−4−a(t−1)²) for t≥5. Thus a(t)=1+a(p(t)). On an interval [A,B] of positive indices with a≤M put L=M²+4. At each t≥A+L in the interval the parent is in the interval, with no clamping.

## 1. Two neighboring residue classes

For every integer q≥2 and n≥A+3L with n+1≤B, at least one parent edge starting in the classes n or n+1 modulo q crosses to a different class. Both endpoints are in [A,n+1]. This is the [Lean theorem crossing_edge](Crossing.lean).

Suppose no such edge crosses. Put y=p(n) and z=p(y). The times n,y,z are congruent, so n+1,y+1,z+1 are congruent as well. The three lags starting at these latter times must be divisible by q. They are f(u+2), f(u+1), f(u), where f(x)=x²+4 and u=a(z). But

    (2u+1)f(u+1) − (u+1)f(u) − u f(u+2) = 1.

Thus no such q exists. In particular, two adjacent classes cannot both be separated in value by at least two from every other class throughout such a block. For q=2 this already rules out sustained alternating bands.

## 2. Repeated levels and a finite exclusion test

Color time residues by a nonconstant binary word C of period q. Suppose heights at times of different colors in the block always differ by at least two. Then every parent edge inside the block preserves color. The latter weaker condition alone suffices for the following test.

Initially let S_i contain all height residues modulo q. At each round replace every S_i simultaneously by retaining h in S_i only if both conditions hold, using the old sets. All arithmetic here is modulo q, and P(i,b)=i−4−b².

1. For j=i+1 and p=P(j,h), require C_p=C_j and some z in S_j with z−1 in S_p.
2. For some b in S_{i−1}, the time k=P(i,b) must satisfy C_k=C_i and h−1 in S_k.

After d rounds the height at each time t in [A+dL,B−d] belongs modulo q to S_{t mod q}. This follows by induction, applying condition 1 to the edge starting at t+1 and condition 2 to the edge starting at t. The endpoint margins ensure that the predecessor and both parent values were in the previous interval.

If the original length B−A+1 is at least

    (d+q−1)L+d+q,

then [A+(d+q−1)L,B−d] contains every time residue. No set may be empty. Starting at any such time, the next q−1 parent steps stay inside the d-round interval. These q heights are consecutive and have the same color, so the union of the sets in each color must contain every height residue.

The [exhaustive verifier](period.py) uses only finite residue sets. A global color swap makes the first bit zero. Run with Python 3 and assertions enabled. The table gives the count of rejected nonconstant words up to this swap and the maximum round needed.

| q | rejected | max d |
|---|---:|---:|
| 2 | 1 | 1 |
| 3 | 3 | 1 |
| 4 | 7 | 3 |
| 5 | 10 out of 15 | 1 |
| 6 | 31 | 3 |
| 7 | 63 | 2 |
| 8 | 127 | 4 |
| 9 | 255 | 8 |
| 12 | 2047 | 6 |

For q=5 the survivors have just one time class of one color. Rotate it to class 4. The stable sets in order are

    all, {0,1,4}, {2,3}, {1,4}, all.

No survival is an existence assertion. Merely lifting a word to a multiple Q of q cannot help this test. At every round the larger sets are inverse images under reduction modulo q. Indeed P commutes with reduction and both existential witnesses can be lifted using the inverse-image property from the preceding round.

## 3. Consequences for possible limiting profiles

Suppose all limits of a(t)/(3t)^(1/3) in the individual time classes modulo a fixed q are finite. Each is positive. Otherwise following the parents of a subsequence with zero limit would take at most a(t)=o(t^(1/3)) steps to reach the initial block, each of length O(t^(2/3)), which cannot cover t−O(1).

Since p(t)=t−O(t^(2/3)), every sufficiently late edge preserves the limiting coefficient. Indeed the heights differ by one, the normalized time scales have ratio tending to one, and the set of limiting coefficients is finite. A cut between any two successive distinct coefficients gives a color-preserving rule. We may apply Section 2 on [A,2A] for all large A since L=O(A^(2/3)).

It follows that for q in {2,3,4,6,7,8,9,12} the limiting profile must be constant. If its value is c, a descending chain starting at t with height H=a(t) has one step for each positive height h down to the initial block. The lag at large height h is asymptotic to h². Hence t is asymptotic to H³/3 and c=1.

At q=5, a nonconstant profile can only have one exceptional class. In fact, if three or more values occurred, the two extreme values would each occupy a single class by the binary test. A singleton must attain every height residue, by following its own parent chain. Once the first singleton is placed at class 4, the stable sets leave only class 0 for the second singleton. These two adjacent singleton classes contradict Section 1.

## 4. A quantitative constraint on the period-five exception

Write the four common limits as c, the limit at class 4 as d, with d distinct from c. Along a parent chain with starting height H in class 4, every sufficiently late time remains in class 4. At height h the predecessor in time has height asymptotic to (c/d)h. Summing the lags gives

    1/d³ = c²/d²,     d c² = 1.

For a chain starting in the common band define λ_H to be the fraction of the weight h² located in time class 0, among the steps of that chain. The lag at large height h is asymptotic to (d/c)²h² in time class 0 and h² elsewhere. As the starting time tends to infinity,

    1/c³ = 1 + ((d/c)²−1) λ_H + o(1).

The errors in these weighted sums are o(H³) since the relative errors tend uniformly to zero above a fixed large height and the bounded initial portion contributes O(1). It follows that λ_H tends to c³/(1+c³).

For each sufficiently large multiple h of 5 with h+2≤H, one of the heights h,h+1,h+2 occurs in time class 0. To see this, write a state as (time residue, height residue). At h the stable sets allow only (0,0) or (1,0). In the latter case the previous state towards the start of the chain must be (0,1) or (1,1). The other candidate (3,1) always has parent in class 0, since the preceding time class 2 has heights 2 or 3 modulo 5. In turn (1,1) can only be entered from (0,2). Indeed (2,2) has parent in class 2 or 3 by the allowed residues in class 1.

These triples are disjoint and contribute at least the sum of h² over every fifth h with h+2≤H, up to a bounded initial loss. Consequently lim inf λ_H ≥ 1/5. Thus

    c³ ≥ 1/4,     d ≤ 4^(2/3).

These profile statements are conditional on existence of finite class limits. Sections 2–4 are written arguments with the finite check in Section 2. Section 1 is verified in Lean. Nonperiodic deviations and the period-five exception remain unresolved.