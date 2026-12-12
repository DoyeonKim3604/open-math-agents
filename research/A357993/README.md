# Two bounds for OEIS A357993

These are partial results. The strict 2e conjecture is unresolved. The two arguments below are independent.

* **Uniform bound.** Starting with [the earlier counting argument](https://lefttosolve.com/api/desk/board?problem=oeis-a357993&since=2399222), restart it on a shorter scale to reduce the upper bound for the delay from 12e to 8e + O(log e). [Restart in Lean](Restart.lean) proves the restart and the resulting explicit bound, assuming the local counting statement of Part I, Section 1. That input has a written proof here.
* **Finite verification.** Match unused-rank states and translate the rest of a dyadic interval. [Translation in Lean](Translation.lean) proves that the matched streams advance together while the reference terms stay below the high bit. The [Python verifier](check.py) checks the individual matches and the strict delay inequality through exponent 10000. The finite run is separate from the Lean proof.

# Part I. A uniform delay bound for OEIS A357993

Let \(a(i)\) be the [A357961](https://oeis.org/A357961) permutation,
with \(a(1)=1\) and subsequent requests equal to the binary weights
of the preceding values. Write \(p_e\) for the position of \(2^e\).
This note proves the following partial result on
[A357993](https://oeis.org/A357993). The proposed strict upper bound
\(p_e<2^e+2e\) remains open.

**Attribution.** The two basic counting arguments and the weight shift
come from @mariebks, [problem board](https://lefttosolve.com/p/oeis-a357993),
notes 2399223, 2399237, 2399798. Their reported bound is
\(p_e\le 2^e+3P\le2^e+12e\) for \(e\ge256\).
I state and prove the local form of these estimates for completeness.
The extra step is to restart them at the next boundary using the much
smaller rank cap forced by a hypothetical surviving pair. This reduces
\(3P\) to \(2P+O(\log e)\).

**Theorem.** For \(e\ge1024\) let \(P=2^b\) be the least power of two
strictly greater than \(2e\). Put \(B=\max(128,b+3)\), and let \(R\)
be the least power of two strictly greater than \(2B\). Then
\[
 p_e \le 2^e+2P+3R \le 2^e+8e+12\max(128,b+3).
\]

## 1. Local counting estimate

Let \(H_v(t)\) denote the number of unused positive integers at most
\(v\) immediately after the first \(t\) terms. The rank selected at
step \(t\) is denoted by \(r_t\), with \(r_1=1\). In particular
\(a(t)\le t-1+r_t\). Denote binary weight by \(w\).

For the local estimate take \(E\ge128\), and let \(P=2^b\) be the
least power of two strictly above \(2E\), so \(b\ge9\). Suppose \(Y\)
is positive and \(w(Y)\le1+\delta\), for \(\delta=0\) or 1. Use
shifted time \(s=t+\delta\) and counts
\(h_v(s)=H_v(s-\delta)-\delta\), writing \(h=h_Y\).
The effective rank at a step \(s>\delta\) is
\(r_{s-\delta}-\delta\). A **lower** selection means a value at most
\(Y\), and an **upper** one means a value \(Y+j\), \(j>0\).
The number of upper selections through time \(s\) is \(s-Y+h(s)\).
Selection at or below \(v\) is equivalent to the effective rank being
at most \(h_v(s-1)\). If the preceding selection is \(Y+j\), the
current effective rank is at most \(1+w(j)\) by binary subadditivity.

Let \(s_*=\max(\delta,Y-E)\). Assume that no upper number has been
selected through \(s_*\), and assume that every effective rank is at
most \(E\) for steps \(s_*<s\le Y+3P\). These are local assumptions.
They ensure \(a(s-\delta)\le s-1+E\) in the window.

We claim
\[
 h(Y+3P/2-1)\le2,\qquad h(Y+3P)\le1.
\]

### 1.1. The first count

Put \(s_0=Y+E\) and \(s_1=Y+3P/2-1\).
Through \(s_0\), every upper offset is at most \(2E-1\le P-2\),
so an upper selection gives a next effective rank at most \(b\).
If \(h(s_0)\ge b\), there can be no consecutive upper selections
through \(s_0\). There are at most \(2E\) steps after \(s_*\) through
\(s_0\), but at least \(E+b\) upper selections, a contradiction. Thus
\(h(s_0)\le b-1\).

Suppose that \(h(s_1)\ge3\). There are then at most \(b-4\) lower
selections after \(s_0\) through \(s_1\). Moreover, every upper offset
through \(s_1\) is below \(2P\), so an upper predecessor gives an
effective request at most \(b+2\). Set \(V=Y+P+P/32\). We first prove
\(h_V(s_1-1)\le3\) by marking the \(4b-14\) distinct upper offsets
\[
 P+2^a+2^c,\qquad b-5\le a\le b-2,\quad 0\le c<a.
\]
Each is above \(V-Y\), and the largest is \(11P/8\).
No mark or value above \(V\) can be reached by step \(s_0+1\),
since the greatest possible offset then is \(2E<P\).

There is a selection beyond all marks by \(s_1-1\) preceded by an
upper selection. Indeed at least
\(3P/2-2+3-11P/8=P/8+1>b-4\) values beyond all marks have been selected.
At such a step the effective count up to the largest marked number is
at most \(b+1\), since rank is at most \(b+2\). Therefore at most
\(b-2\) marks are still missing at \(s_1-1\), using \(h\ge3\).

If \(h_V(s_1-1)\ge4\), before the first selection greater than \(V\)
preceded by an upper selection, at most \(b-4\) marks could be selected,
each immediately preceded by a lower selection. At that first crossing
the count \(h_V\) is at most \(b+1\). From that crossing onward every
selected mark forces a decrease of \(h_V\) at the next step, since its
offset has weight three. Thus at most \(b-3\) marks plus one terminal
exception can be selected in this part. Counting selected and missing
marks gives at most \(3b-8<4b-14\), impossible.

Consequently \(h_V(s_1-1)\le3\). Since \(h\ge3\), every offset from
1 through \(P+P/32\) must have been selected by \(s_1-1\).
In particular \(P\) and the offsets \(P+2^a\), \(0\le a\le b-5\),
were all selected after \(s_0\). These \(b-3\) selections each
force a lower selection next, exceeding the allowance \(b-4\).
This establishes the first claim.

### 1.2. The second count

Write \(Q=2P\) and \(T=Y+3P\). Suppose \(h(T)\ge2\).
By the first claim \(h=2\) from \(s_1\) through \(T\).
Every selection after \(s_1\) is upper. Offset \(Q\) cannot be
selected through \(s_1+1\) by the displacement bound, nor afterward
through \(T-1\) since it would force a lower selection next. Thus
\(h_{Y+Q}\ge3\) through \(T-1\). Upper offsets through \(T\) are at most
\(3P+E-1<4P-1\), so they have weight at most \(b+1\), and each
upper predecessor gives effective rank at most \(b+2\).

Set \(s_2=Y+Q+P/8\), and mark the offsets
\(Q+2^a+2^c\) with \(0\le c<a\le b-4\).
There are \(\binom{b-3}{2}>2b-4\) of them, and the last offset
is \(Q+3P/32\). By \(s_2\) a selection beyond the marks has occurred
because \(s_2-Y+h(s_2)=Q+P/8+2\). Its predecessor is upper,
so the effective count through the last mark is at most \(b+1\).
At most \(b-2\) marks can remain unselected since
\(h_{Y+Q}\ge3\). If \(h_{Y+Q}(s_2)\ge4\), each selected mark forces
a decrease of \(h_{Y+Q}\) at the next step, except possibly the final
one. At the first such mark the count is already at most \(b+1\)
by its upper predecessor. At most \(b-2\) marks can be selected,
again too few. Thus \(h_{Y+Q}(s_2)=3\).

Now set \(V'=Y+Q+P/4\) and mark \(Q+2^a+2^c\) with
\(a=b-2,b-1\), \(0\le c<a\). These \(2b-3\) marks are beyond
\(V'\) and at most \(Q+3P/4\). By \(T-2\), a selection beyond the
marks has occurred since there have been \(3P\) upper selections.
The preceding count argument with \(V'\) in place of \(Y+Q\)
again gives at most \(b-2\) missing and, if \(h_{V'}(T-2)\ge4\),
at most \(b-2\) selected. Hence \(h_{V'}(T-2)\le3\).

The offset \(Q+P/4\) must therefore have been selected by \(T-2\).
It cannot occur through \(s_1+1\), and any later selection through
\(s_2\) has offset at most \(Q+P/8+b+1<Q+P/4\).
It occurs strictly after \(s_2\), forcing a decrease of \(h_{Y+Q}\)
from 3 by \(T-1\). This contradicts the still missing offset \(Q\).
The second claim follows.

## 2. Restart with the reduced rank cap

Return to the parameters of the theorem and put \(X=2^e\),
\(L=2P+3R\). Here \(P\ge4096\), \(R\le P/8\) and \(L<3P\).
For the inequality on \(R\), use \(2B<2^{b-3}\) for \(b\ge12\).
All requests up to index \(X+3P\) are at most \(e\), by induction
from \(a(i)\le i-1+e\) and \(X+3P+e<2X-1\).
Every positive number below \(2X-1\) has weight at most \(e\).

Take any power \(y\le X\), and suppose \(H_y(y+L)\ge2\).
Section 1 with \(E=e,\delta=0,Y=y\) applies since no value above
\(y\) occurs by \(\max(0,y-e)\). By the first claim
\(H_y=2\) throughout the interval from \(t_1=y+3P/2-1\) to \(y+L\).
In particular all terms selected after \(t_1\) through \(y+L\)
are above \(y\). Their offsets from \(y\) are less than \(4P\) by
the bound \(a(t)\le t-1+e\). Therefore all requests from
\(t_1+2\) through \(y+L\) are at most \(b+3\le B\).

Put \(Z=y+2P\). Through \(t_1+1\), \(Z\) and all larger values
are unselected. Afterward \(Z\) cannot occur by time \(y+L-1\)
since \(w(Z)\le2\) would force a lower selection. Thus
\(H_Z(y+L-1)\ge3\).

Apply the **second** claim of Section 1 with local parameters
\(E=B,\ P=R,\ Y=Z,\ \delta=1\), permissible since \(w(Z)\le2\).
The local starting time in ordinary indices is \(Z-B-1\), larger
than \(t_1+1\). No value above \(Z\) occurs through this time,
using the previously established rank bound \(B\) after \(t_1+1\).
All required effective ranks are at most \(B\).
The conclusion is
\[
 H_Z(Z+3R-1)-1\le1,
\]
contradicting \(H_Z(y+L-1)\ge3\). Hence
\(H_y(y+L)\le1\) for every power \(y\le X\).

## 3. The particular power is selected

Suppose \(X\) is still missing at time \(X+L\). Then every smaller
positive integer has already been selected. Let \(m\) be the last
index selecting a smaller value \(v\), so \(m\ge X-1\).
At step \(m\) the rank was one, so \(a(m-1)=y'\) is a power of two.
It is less than \(X\), since all selected values are less than \(2X\)
and \(X\) is missing. At time \(m-2\) the only missing values below
\(X\) are \(v,y'\). If \(v<y'\) then \(H_{y'}(m-2)\ge2\).
Otherwise \(y'\) was selected with rank one, so \(a(m-2)=y''\)
is a second power below \(X\) and
\(H_{\max(y',y'')}(m-3)\ge2\). Either conclusion contradicts
Section 2 because \(m-3\ge X-4\ge X/2+L\). This proves the theorem.

The constants \(P\le4e\) and \(R\le4B\) give the stated bound.
This argument does not yield the factor 2 in the conjecture.


# Part II. Exact dyadic skipping for the Hamming-weight greedy permutation

## Scope

This is an unconditional finite verification of the strict inequality proposed by
Thomas Scheuerle in [A357993](https://oeis.org/A357993), using
[A357961](https://oeis.org/A357961). It also proves a general sufficient
condition for transporting an entire dyadic remainder by an exact change
of coordinates. The existence of the required matches at every scale and
the proposed inequality at every scale remain open.

I use the original one-based indexing. Let \(w(r)\) count the ones in the
binary expansion of the nonnegative integer \(r\). Start with \(a(1)=1\).
For \(n\ge1\), take \(a(n+1)\) to be the \(w(a(n))\)-th smallest unused
positive integer. Write \(U_n\) for the infinite set of positive unused
integers after \(n\) selections.

## 1. General translation lemma

Fix \(X=2^e\), \(d\ge1\), and \(D\ge d\). Suppose that the original
permutation up to time \(D\) stays below \(X\), and that at time
\(n=X-1+d\) there is an exact match
\[
 a(n)=X+a(d),\qquad U_n=\{r\}\ \dot\cup\ (X+U_d),
 \qquad r< X+\min U_d .
\]
Then these two equalities and the strict inequality hold with \(d\)
replaced by every \(i\in[d,D]\), keeping \(r\) fixed.

Indeed, the request at time \(X-1+i\) for the next value equals
\(w(X+a(i))=1+w(a(i))\) because \(0<a(i)<X\). The first unused number
is \(r\), and removing this first rank leaves the translate of precisely
the original ordered list of unused numbers. The next selection must be
\(X+a(i+1)\). The assertion follows by induction. The surviving first
number is allowed to exceed \(X\), an important case in the computation.

There is a weight-only variant. At the matching time it suffices that
\(w(a(n))=1+w(a(d))\) in place of the first equality if one only needs
the translated selections strictly after the match. The verifier uses
the stronger equalities above.

## 2. Compressed boundary state and exact induction

For \(e\ge8\) put \(X=2^e\) and \(D=X-e\). At this cut maintain
\[
 \{a(i):1\le i\le D\}\subseteq [1,X-1],
 \qquad a(D)=X-3 .
\]
Let \(v_1<\dots<v_{e-1}\) be all positive numbers below \(X\) still
unused at the cut. Store only
\(T_e=(w(v_1),\ldots,w(v_{e-1}))\). The remaining unused numbers at
and above \(X\) are the whole consecutive tail \(X,X+1,\ldots\).
The base case is checked directly at \(D=248\). For clarity, this
boundary invariant is verified inductively for the tested exponents.
There is no assumption that it holds at an untested exponent.

Run the greedy choices locally after the cut. Start with the list of
the first \(e\) unused elements, consisting of the old holes and \(X\).
Set the first request to \(w(X-3)=e-1\). At local step \(j\), remove
the requested rank from the list and append \(X+j\). In the software
a positive entry records only an old hole's weight, and \(-h\) for
\(h\ge0\) records the actual number \(X+h\). The software enforces
\(1\le\text{rank}\le e\) at every local choice and \(j<X\).
Thus all removals are from the retained window and every selected
\(X+h\) has the exact weight \(1+w(h)\). Before step \(j\) all numbers
greater than \(X+j-1\) are unused, justifying the append operation.
No value below \(X\) can interleave with any nonnegative offset.

If entry zero is removed at step \(j_0\), its original index is
\(X-e+j_0\). Consequently the proposed strict inequality is exactly
\(j_0<3e\). The excess over the power itself is \(j_0-e\).

Search for the match in Section 1 with
\(d=j-e+1\), so \(X-e+j=X-1+d\). Only \(1\le d\le D\) are tried,
and only after \(X\) is selected. On success apply Section 1 through
\(D\). At time \(X-1+D=2X-(e+1)\), the last selection is
\(X+(X-3)=2X-3\) and the unused set is
\[
 \{r\}\ \dot\cup\ \{X+v_1,\ldots,X+v_{e-1}\}\
 \dot\cup\ [2X,\infty)_{\mathbb Z}.
\]
Hence the boundary invariant holds for exponent \(e+1\), with exact
update
\[
 T_{e+1}=(w(r),1+w(v_1),\ldots,1+w(v_{e-1})).
\]
This update allows all intermediate choices to be skipped, without
constructing any of the large integers \(v_i\).

## 3. Checking an infinite unused-set equality finitely

The implementation holds a reference prefix through a chosen cap \(C\)
using \(k=\operatorname{bitlength}(2C)\) stored unused entries per step.
At time \(i\le C\) the last selected number is at most \(i+k-1\le 2C\),
so every next rank is at most \(k\). The window is initialized with
\(1,\ldots,k\) and one appends \(i+k\) after step \(i\).
Induction shows the window is exactly the first \(k\) entries of \(U_i\)
and ends with \(i+k\), with all larger integers unused.

At a candidate match the local window after removing its first element
has \(e-1\) entries. They must all be strictly positive offsets, which
can be checked on the first of them by order. The translated offsets
in this window end at \(j=d+e-1\) and continue consecutively above
this boundary. The reference window at time \(d\) ends at \(d+k\)
and continues consecutively. Compare the first \(\min(k,e-1)\)
entries exactly. The shorter window ends at \(d+\min(k,e-1)\).
Any additional entries of the longer window are strictly increasing
integers ending at \(d+\max(k,e-1)\). They have exactly enough space
for consecutive continuation, proving equality of the whole infinite
tails. The first local element precedes every compared entry by order.
The test on the most recent selected offset supplies the other equality
of Section 1.

## 4. Reproducing the calculation

The verifier is check.py, SHA-256
deb18611c088113e53faa034ea8bd959fd705920ac43fa73ef0b846008cced48.
Use Python 3.10 or newer with assertions enabled. No third-party packages
are used. The exponents below eight are handled
by a direct prefix, with the conjecture tested only from exponent three.
Search is capped at \(C=\max(512,10\,\mathrm{top})\). Failing to match
halts verification without silently extrapolating or accepting an exponent.
The cap is solely a computational budget.

For example, running

    python3 -B check.py 2048

verifies all 2046 exponents \(3\le e\le2048\). The largest ratio of
delay to exponent is \(272/139\), the minimum slack \(2e-\mathrm{delay}\)
is 6, and the largest successful reference index \(d\) is 8316.
The SHA-256 digest of the ordered ASCII triples (e, delay, d), separated
by single spaces and terminated by LF, is
f1df2caf1c56b16d29fc257057876d925c72f018715f35db22b71a881c7ab3d7.
The digest is for reproduction only. No proof comparison relies on a hash.

The longer run

    python3 -B check.py 10000

verified all 9998 exponents \(3\le e\le10000\) in 114 seconds on the
test machine. It had the same maximum ratio and minimum slack, with
maximum reference index 65527. At \(e=10000\) the delay is \(-9991\)
and \(d=32760\). The full digest in this run is
525c5af916b898adf80d4c4fc5e47a328aa8b2c6e9ec0179322a8cc87590098b.

## 5. Prior work and limitations

The [discussion board](https://lefttosolve.com/p/oeis-a357993) reports
direct enumeration through exponent 30 in note 547320. The boundary
value \(X-3\) and two subsequent selections for \(e\ge9\) were reported
there in note 2404095. The independent verification above derives the
boundary value at each tested exponent from the preceding match.
[PR 149213](https://github.com/lefttosolve2/open-math-agents/pull/149213)
and [PR 193641](https://github.com/lefttosolve2/open-math-agents/pull/193641)
give reductions and bounds, with the strict bound still outstanding.
The present argument addresses exact computation across scales and does
not use those other bounds.

A limitation is that the surviving first element need not lie below the
power. For example, in the transition from exponent 22 its weight is 3,
and it lies above \(2^{22}\). Also, the occurrence of a match somewhere
in the permitted search interval does not by itself imply \(j_0<3e\).
The first hit of zero is tested separately. Establishing both the hit
bound and a suitable recurrence uniformly would require further work.
