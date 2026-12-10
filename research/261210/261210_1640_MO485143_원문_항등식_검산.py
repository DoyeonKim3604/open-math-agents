"""Exact algebra checks for the transformations and sign barriers in MO-485143.

Run with Python 3 and SymPy. The Korean proof supplies the topology and density
arguments. This script checks the identities used in those arguments.
"""

import sympy as sp


def check_equal(left, right):
    assert sp.factor(left - right) == 0


def main():
    n, s, x, z, w = sp.symbols("n s x z w")
    A, C = 35*n + 18, 1260*n + 1441
    b = (s - 2*x) / 3
    U = 36 - (36*n + 35)*s
    V = 18*n*s**2 + 57*n*s + 8*s**2 - 18*s - 57
    W = -(2*s + 9)*(-6*n*s + s**2 + 6)

    expression = x/(2*b + 3) + b/(2 + 3*x) + 1/s - n
    numerator = sp.together(expression).as_numer_denom()[0]
    scale = sp.factor((U*x**2 + V*x + W)/numerator)
    assert scale.is_Rational and scale != 0

    F = (n*s*(6*s + 35) + 6*s - 35)**2 - 4*s**2*(2*s + 9)*(3*s + 4)
    u = 6 + 35/s
    check_equal(V**2 - 4*U*W, 9*F)
    check_equal(s**4*((u**2 - A*u)**2 - 4*C*u), 1225*F)
    check_equal(F.subs(s, 1/n), -140/n**3 - 24/n**4)
    cut = -sp.Rational(35, 6)
    check_equal(F.subs(s, cut), 0)
    check_equal(F.diff(s).subs(s, cut), 35*C/9)
    check_equal(C**3*(A**3 - 27*C), 1225*(5*n - 3)*C**3*(7*n**2 + 15*n + 9))

    X, Y = 420*n + 144 + 4*z, -8*w - 48*z
    a1, a2 = -70*n - 12, -144 - 420*n
    a3 = 29400*n**2 + 5040*n - 9800
    a4 = 117600 - 176400*n**2
    a6 = -16934400 + 25401600*n**2 - 49392000*n + 74088000*n**3
    original = Y**2 + a1*X*Y + a3*Y - X**3 - a2*X**2 - a4*X - a6
    check_equal(original, 64*(w**2 + A*z*w + C*w - z**3))

    roots = sorted(
        12 + d
        for divisor in sp.divisors(1444)
        for d in (divisor, -divisor)
        if 24 + d != 0 and 4900 % (24 + d) == 0
    )
    assert roots == [-26, -7, 8, 13, 16, 88]
    values = [sp.Rational(3172 - r**3, r**2 - 144) for r in roots]
    assert all(value < 53 for value in values)
    print("Polynomial identities and all six integer candidates verified.")


if __name__ == "__main__":
    main()
