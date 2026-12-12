# A rational enclosure for the random Fibonacci reference value

The [integer and rational verifier](261212_1617_A399952_비슈와나트_상수_유리수_구간_인증.py) proves the enclosure
\[
1.13198824879430613 < \rho < 1.13198824879430616 .
\]
This is an independent arithmetic check conditional on the random-matrix reduction below. The identification of the deterministic exponent is a separate argument. The decimal value itself was previously known to much higher precision.

## Random-matrix input

We use [N. Alibabaei, *Constellations for Lyapunov exponents*, Example 2.1, pp. 7–8 and Appendix A](https://arxiv.org/pdf/2610.34306#page=8). The reduction for independent fair signs gives
\(\log\rho=(\sqrt5-1)\lambda/8\), where \(\lambda\) is the top exponent for independent factors drawn from
\[
\begin{pmatrix}2&1\\1&1\end{pmatrix},\
\begin{pmatrix}1&2\\0&1\end{pmatrix},\
\begin{pmatrix}1&0\\2&1\end{pmatrix},\
\begin{pmatrix}1&1\\1&2\end{pmatrix}
\]
with respective probabilities \((7-3\sqrt5)/2,\sqrt5-2,\sqrt5-2,(3-\sqrt5)/2\). The calculation here uses that reduction alone, without the decimal result from the paper.

Normalize a nonnegative row as \((1+x,1-x)\) for \(-1\le x\le1\). Direct multiplication gives the new coordinate \(f_i\) and the scalar multiplier \(D_i\).

| \(i\) | \(f_i(x)\) | \(D_i(x)\) |
|---|---|---|
| 0 | \((1+x)/(5+x)\) | \((5+x)/2\) |
| 1 | \(-1/(2+x)\) | \(2+x\) |
| 2 | \(1/(2-x)\) | \(2-x\) |
| 3 | \((x-1)/(5-x)\) | \((5-x)/2\) |

All coordinates remain in the interval. For any bounded polynomial \(P\) put
\[
R(x)=\sum_i p_i\{\log D_i(x)+P(f_i(x))\}-P(x).
\]
If \(u\le R(x)\le v\) throughout the interval, then \(u\le\lambda\le v\). In fact start at \(x=0\) and sum the expected increments over \(n\) factors. The polynomial terms telescope to a bounded difference. The product of the scalar multipliers is half the sum of the entries of the nonnegative product. Its logarithm divided by \(n\) has the same limit as the normalized log norm, also in expectation by bounded convergence since \(1\le D_i\le3\).

## Exact certificate

Use \(M=10^{32}\), \(z=\lfloor M\sqrt5\rfloor\) and replace \(\sqrt5\) by \(z/M\). The total absolute change in the probabilities is at most \(4/M\). The resulting error in \(R\) is bounded by \((4/M)(2+\sum_k |P_k|)\). The coefficients of \(P\) are the 301 signed integers in the verifier divided by \(M\), in ascending order. Only the optional coefficient search uses numerical linear algebra.

For \(f=(a+bx)/(d+ex)\), define \(C_{j,k}=d^{j+k}[x^j]f(x)^k\). Multiplying by \(d+ex\) gives
\[
C_{j,k}=a C_{j,k-1}+bd C_{j-1,k-1}-e C_{j-1,k}.
\]
Start with \(C_{0,0}=1\), \(C_{j,0}=0\) for \(j>0\), and use zero for negative indices. The same recurrence with \(|a|,|b|,-1\) in place of \(a,b,e\) majorizes the absolute values coefficient by coefficient. The sum of the majorant series at 1 is \(((|a|+|b|)/(d-1))^k\). Subtracting its computed terms through degree 300 gives an upper bound on the omitted absolute tail, valid also at \(-1\).

The nonconstant coefficient of order \(j\) in \(\log D\) is \(-(-e)^j/(jd^j)\). The tail after \(N\) terms is bounded by \(1/((N+1)(d-1)d^N)\). The verifier adds the absolute values of the nonconstant residual coefficients, the probability error and all tail bounds. The first two together are below \(9\cdot10^{-31}\), and the tails are below \(6.16\cdot10^{-19}\).

Finally, for each positive rational \(t\) used here, \(y=(t-1)/(t+1)\in[0,1)\). Bound \(\log t\) below by \(2\sum_{j=0}^{63} y^{2j+1}/(2j+1)\) and add \(2y^{129}/(129(1-y^2))\) for an upper bound. This handles the constant terms and both comparisons to logarithms of rational endpoints. Use \(z/M<\sqrt5<(z+1)/M\) for the final factor. All decisive comparisons use only integers and rational numbers.

Run with Python 3.10 or later, without optimization. The verifier needs no third-party packages or network connection.

```sh
python3 -I -S -B 261212_1617_A399952_비슈와나트_상수_유리수_구간_인증.py
```
