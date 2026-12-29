#!/usr/bin/env python3
"""Exact verification for the manuscript in this folder.

    python3 verify.py                all checks; exit status 0 if and only if every check passes
    python3 verify.py --force-fail   repeats the checks with planted errors: one in each group, and a
                                     slope 701/1000 instead of 7/10 in the second row of Table 4;
                                     exit status 1 when every planted error is detected, 2 otherwise

Python 3.9 or later, standard library only.  All arithmetic uses integers and exact fractions; the
program checks its own syntax tree for floating-point constants and true division.

Section numbers refer to MANUSCRIPT.pdf.  Notation: b is the base of the classical parameters
(d, b, b-1, beta), q = b^d, and h is an eigenvalue of a local graph on the space orthogonal to the
all-ones vector.
"""
import ast
import hashlib
import os
import re
import sys
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
PLANT = None          # name of the planted error, or None


class Failure(Exception):
    pass


COUNT = [0]


def check(condition, message):
    COUNT[0] += 1
    if not condition:
        raise Failure(message)


# ----------------------------------------------------------------------------------------------------
# Laurent polynomials with rational coefficients: {exponent tuple: coefficient}

class Poly:
    __slots__ = ('n', 'd')

    def __init__(self, n, d):
        self.n = n
        self.d = {e: c for e, c in d.items() if c != 0}

    def lift(self, o):
        return o if isinstance(o, Poly) else Poly(self.n, {(0,) * self.n: o})

    def __add__(self, o):
        r = dict(self.d)
        for e, c in self.lift(o).d.items():
            r[e] = r.get(e, 0) + c
        return Poly(self.n, r)

    def __neg__(self):
        return Poly(self.n, {e: -c for e, c in self.d.items()})

    def __sub__(self, o):
        return self + (-self.lift(o))

    def __rsub__(self, o):
        return self.lift(o) - self

    def __mul__(self, o):
        r = {}
        for e, c in self.d.items():
            for f, g in self.lift(o).d.items():
                s = tuple([i + j for i, j in zip(e, f)])
                r[s] = r.get(s, 0) + c * g
        return Poly(self.n, r)

    __radd__ = __add__
    __rmul__ = __mul__

    def __pow__(self, k):
        r = self.lift(1)
        for _ in range(k):
            r = r * self
        return r

    def zero(self):
        return not self.d


def variables(n):
    return [Poly(n, {tuple(int(i == j) for j in range(n)): 1}) for i in range(n)]


def identity(left, right, message):
    check((left - right).zero(), message)


# ----------------------------------------------------------------------------------------------------
# 1. Layer Gram matrices for classical parameters (d, b, b-1, beta)          (Section 3, Lemma 4.1)

def group_layers():
    # M = [i-1] and D = [d] are independent variables; [i] = 1 + bM, b^(i-1) = 1 + (b-1)M.
    b, M, D, B, h = variables(5)
    q, k = 1 + (b - 1) * D, D * B

    def br(j):                                        # [i+j], j = -1, 0, 1
        return {-1: M, 0: 1 + b * M, 1: 1 + b + b * b * M}[j]

    def pw(j):                                        # b^(i+j), j = -1, 0, 1
        return (1 + (b - 1) * M) * b ** (j + 1)

    def bi(j):
        return (D - br(j)) * (B + 1 - pw(j))

    def ci(j):                                        # c_(i+j), j = 0, 1
        return br(j) * pw(j - 1)

    b1 = (D - 1) * (B + 1 - b)
    a = k - b1 - 1
    ai = k - bi(0) - ci(0)
    identity(a, q + B - b - 1, 'a_1')
    identity(ai, br(0) * (q + B - pw(0) - pw(-1)), 'a_i in factored form')
    # closed forms, each multiplied by b_1; for the index i-1 only G/b_(i-1) occurs
    U0 = ci(0) * (b1 + M * (h + 1) * (q + B - 2 * b - pw(0) - h))
    U1_over_c = b1 + br(0) * (h + 1) * (q + B - 2 * b - pw(1) - h)
    J0 = -ci(0) * bi(0) * (h + 1)
    G0 = br(0) * bi(0) * (h + 1) * (h + 1 + b - pw(0))
    if PLANT == 'layers':
        G0 = G0 + h
    Gm_over_b = M * (h + 1) * (h + 1 + b - pw(-1))

    # Lemma 3.2: G_i + (b_i/c_(i+1)) U_(i+1) = b_i (1 + (k+1-b_i-c_(i+1))(h+1)/b_1)
    identity(G0 + bi(0) * U1_over_c, bi(0) * (b1 + (k + 1 - bi(0) - ci(1)) * (h + 1)),
             'first layer recursion, cumulative form')
    # the same recursion obtained from the square of a single distance matrix A_i
    S = ai * ai + ci(0) * bi(-1) + bi(0) * ci(1) - k - a * ai
    identity(b1 * (k + ai * h) - S * (h + 1),
             ci(0) * Gm_over_b + U0 + 2 * J0 + G0 + bi(0) * U1_over_c,
             'first layer recursion, single-layer form')

    # Lemma 3.3: v_i = V_i / b^i with V_i = k - [i](q + beta); delta = q(beta+1)/b^2
    e = q * (B + 1)                                   # b^2 delta
    V = {j: k - br(j) * (q + B) for j in (-1, 0, 1)}
    theta_b = b1 - b                                  # b theta
    psi_b2 = b * b * k - (b + 1) * e                  # b^2 psi
    identity(b * b * k - b * e, b * theta_b, 'theta = k - b delta')
    identity(ci(0) * V[-1] * b * b + ai * V[0] * b + bi(0) * V[1], theta_b * V[0], 'T v = theta v')
    identity(ci(0) * V[-1] ** 2 * b ** 4 + ai * V[0] ** 2 * b * b + bi(0) * V[1] ** 2,
             psi_b2 * V[0] ** 2 + a * e * V[0] * pw(0) + (b + 1) * e * k * pw(0) ** 2,
             'T v^2 = psi v^2 + a delta v + (b+1) delta k')
    # Proposition 3.5: the solution of the second recursion
    W = b1 * pw(0) + (V[0] + pw(0)) * (h + 1)         # b_1 b^i (1 + (v_i + 1)(h+1)/b_1)
    identity((b * b * U0 - 2 * b * J0 + G0) * pw(0), b * ci(0) * (h + b + 1) * W, 'second layer recursion, solution')
    identity(k * pw(0) - V[0], e * br(0), 'k - v_i = delta b^(2-i) [i]')
    identity(bi(0) - b * ci(0), V[0], 'b_i - b c_i = b^i v_i')

    # (3.7): the determinant
    identity(U0 * G0 - J0 * J0,
             -M * br(0) ** 2 * pw(-1) * bi(0) * (h + 1) * (h + b + 1) * (h - B + b) * (h - q + b + 1),
             'determinant of the layer Gram matrix')

    # Lemma 4.1: cosines of the eigenvalue -[d]
    identity(k - bi(0) - ci(0) - (D - br(0)) * pw(0) - br(0) * (B + 1 - pw(-1)), -D, 'eigenvalue -[d]')
    identity(B * (B + 1 - b) - b - h * (B + 1), (B + 1) * (B - b - h), 'upper bound for local eigenvalues')


# ----------------------------------------------------------------------------------------------------
# 2. Base two: multiplicities, averages and the polynomial P                         (Sections 5.1-5.3)

def group_averages():
    q, B, l, t = variables(4)
    k, a, u = (q - 1) * B, q + B - 3, (q - 2) * (B - 1)
    c, R = l * (2 * l - 1), (q - 2 * l) * (B + 1 - 2 * l)
    N = k - c - R
    identity(N, (2 * l - 1) * (q + B - 3 * l), 'a_i for base two')
    # 2 beta times the multiplicities of beta-2, -1, -2, -3
    mult = [(B - 2, 2 * ((q - 2) * (q + B - 1) - t)),
            (-1, B * (t * (B + 1) - 2 * (q - 1 - B) * (q - 1))),
            (-2, 2 * (B - 1) * ((q - 2) * (q - 1) - t * (B + 1))),
            (-3, B * t * (B - 1))]

    def total(f, principal):                          # 2 beta u k times an average; f is u times a polynomial
        s = 2 * B * u * principal
        for value, m in mult:
            s = s + m * f(q.lift(value))
        return s
    identity(total(lambda h: u * 1, 1), 2 * B * u * k, 'sum of the multiplicities')
    identity(total(lambda h: u * h, a), 0 * q, 'trace of L')
    identity(total(lambda h: u * h * h, a * a), 2 * B * u * k * a, 'trace of L^2')

    def Uc(h):
        return u + (h + 1) * (l - 1) * (q + B - 2 * l - 4 - h)      # u U/c

    def GR(h):
        return (2 * l - 1) * (h + 1) * (h + 3 - 2 * l)              # u G/R

    # x = X/Z, v = v0/Z0 with common denominators
    Z0 = (q - 1) * (q - 2)
    v0 = t * (B + 1)
    Z, X = B * Z0, (q - 1 - B) * Z0 + v0
    m = 2 * l - 1
    w = 2 * B * u * k
    identity(total(lambda h: h * Uc(h), a * c) * Z, w * (l - 1) * (2 * Z + X), 'mu')
    identity(total(lambda h: h * GR(h), a * R) * Z, w * (a * Z - m * (2 * Z + X)), 'nu')
    identity(total(lambda h: -h * (h + 1), a), 0 * q, 'average of h J')
    identity(total(lambda h: -h * h * (h + 1), a * a) * Z, w * (2 * Z + X), 'average of h^2 J')
    mu2 = ((l - 1) * (2 * Z + X)) ** 2
    nu2 = (a * Z - m * (2 * Z + X)) ** 2
    identity(total(lambda h: h * h * Uc(h), a * a * c) * Z * Z,
             w * (mu2 + l * (q + B - 3 * l) * Z * Z
                  + (l - 1) * (l * (Z - X) * (3 * Z + X) + X * (Z + X) - q * v0 * Z)),
             'average of h^2 U')
    identity(total(lambda h: h * h * GR(h), a * a * R) * Z * Z,
             w * (nu2 + m * ((Z + X) * (2 * Z + X) * (B + 1 - 2 * l) + v0 * (Z0 - v0) * B)),
             'average of h^2 G')

    # the polynomial P_e in the variables beta, l, x, v with q = beta(1+x) + 1 - v
    B, l, x, v = variables(4)
    q = B * (1 + x) + 1 - v
    m, a, T = 2 * l - 1, q + B - 3, q + B - 3 * l
    c, R = l * m, (q - 2 * l) * (B + 1 - 2 * l)
    mu, nu = (l - 1) * (2 + x), a - m * (2 + x)

    def I(j, s):
        return (2 * j + 1) * s - j * (j + 1)
    for e in (0, 1, 2):
        p, r = 2 * (l - 1), a - 2 * m - 1 - e
        # A'T, beta B''T and E'T/R; here A' = (first average)/c, B'' = (second average)/R, N = mT
        hU = mu * mu + l * T + (l - 1) * (l * (1 - x) * (3 + x) + x * (1 + x))
        AT = (hU - I(p, mu)) * T * B - (l - 1) * q * v * T - l * (a - mu) ** 2 * B          # beta A' T
        hG = B * (nu * nu + m * (1 + x) * (2 + x) * (B + 1 - 2 * l)) + m * v * (1 - v)       # beta <h^2 G>/R
        BT = (hG - B * I(r, nu)) * T - B * m * (2 + x) ** 2 * R                              # beta B'' T
        ET = (2 + x) * T - (a - mu) * (2 + x)                                                # E' T / R
        # (E'^2 - A' B') beta^2 T^2 c / R  =  (l-1) m beta^3 T P_e
        left = c * R * ET ** 2 * B * B - AT * BT
        m_kappa_b = m * v * (1 - v) + B * (e - m * x) * (e + 1 - m * x)                      # m beta kappa_e
        g = l * (1 - x) - 1 + v
        right = l * (l - 1) * (1 - x) ** 2 * (m * B * (1 + x) * (2 + x) * (B + 1 - 2 * l) + m_kappa_b) * B \
            - (B * l - v * q) * (m * B * (2 + x) * (B + 1 - 2 * l) * g + T * m_kappa_b)      # m beta^3 P_e
        if PLANT == 'averages':
            right = right + v
        identity(left, (l - 1) * T * right, 'E^2 - A B in terms of P_%d' % e)
    # auxiliary identities of Section 5.3
    y = B * x - v
    identity(v * (q - 2) - 2 * y, v * q - 2 * B * x, 'v q >= 2 beta x')
    identity(v * q - 2 * B * x, B * (1 - x) - (1 - v) * (B * (1 + x) - v), 'bound for 1 - v')


def P(e, l, x, v, w):
    """The polynomial P_e(l; x, v, w) of (5.7), w = 1/beta; for e > 0 only l = 2 is used."""
    kappa = w * v * (1 - v)
    if e == 0:
        kappa = kappa - x * (1 - (2 * l - 1) * x)
    else:
        kappa = kappa + F(1, 3) * (e - 3 * x) * (e + 1 - 3 * x)
    ratio = 1 + x + w * (1 - v)                       # q / beta
    beta_part = 1 + (1 - 2 * l) * w                   # (beta + 1 - 2l) / beta
    g = l * (1 - x) - 1 + v
    return (l * (l - 1) * (1 - x) ** 2 * ((1 + x) * (2 + x) * beta_part + w * kappa)
            - (l - v * ratio) * ((2 + x) * beta_part * g + (ratio + 1 - 3 * l * w) * kappa))


# ----------------------------------------------------------------------------------------------------
# 3. Positivity of P_e on eleven boxes by Bernstein coefficients                          (Section 5.3)

def substitute(poly, parts):
    """Replace the variables of poly by the polynomials parts (exponents are nonnegative)."""
    powers = [[p.lift(1)] for p in parts]
    out = parts[0].lift(0)
    for e, c in poly.d.items():
        term = parts[0].lift(c)
        for i, k in enumerate(e):
            while len(powers[i]) <= k:
                powers[i].append(powers[i][-1] * parts[i])
            if k:
                term = term * powers[i][k]
        out = out + term
    return out


def bernstein(poly):
    """Degrees and Bernstein coefficients of a polynomial on the unit cube."""
    n = poly.n
    deg = [max(e[i] for e in poly.d) for i in range(n)]
    arr = {e: poly.d.get(e, 0) for e in product(*[range(g + 1) for g in deg])}
    for i, g in enumerate(deg):
        arr = {e: sum(arr[e[:i] + (j,) + e[i + 1:]] * F(comb(e[i], j), comb(g, j)) for j in range(e[i] + 1))
               for e in arr}
    return tuple(deg), list(arr.values())


def interval(z, lo, hi):
    return z * (hi - lo) + lo


def group_boxes():
    total = 0
    # l >= 2 free: Z = l x, H = 1/l, W = l / beta, v in [j/8, (j+1)/8]
    Z, H, W, v = variables(4)
    linv = Poly(4, {(0, -1, 0, 0): 1})                # l as the inverse of H
    general = P(0, linv, Z * H, v, W * H)
    check(all(min(e) >= 0 for e in general.d), 'P_0 is a polynomial in lx, 1/l, l/beta, v')
    low = None
    top = F(11, 25) if PLANT != 'boxes' else F(3, 4)
    for j in range(8):
        box = [interval(Z, F(11, 50), top), interval(H, F(0), F(1, 2)),
               interval(W, F(0), F(1, 4)), interval(v, F(j, 8), F(j + 1, 8))]
        deg, coeff = bernstein(substitute(general, box))
        check(deg == (4, 4, 3, 5) and len(coeff) == 600, 'degrees on the box %d' % (j + 1))
        for value in coeff:
            check(value > 0, 'nonpositive Bernstein coefficient on the box %d' % (j + 1))
        total += len(coeff)
        low = min(coeff) if low is None else min(low, min(coeff))
    check(low == F(1010466741, 128000000000), 'smallest coefficient on the boxes 1-8')
    # l = 2, e = 0, 1: variables x, w = 1/beta, v
    x, w, v = variables(3)
    for e, smallest in ((0, F(9847709814551, 166988328468480)), (1, F(35214867373, 434865438720))):
        s = max(F(1, 5), F(e, 3))
        lower = 2 * s * F(1, 1 + s) - F(1, 64)
        box = [interval(x, s, F(e + 1, 3)), interval(w, F(0), F(1, 64)), interval(v, lower, F(1))]
        deg, coeff = bernstein(substitute(P(e, 2, x, v, w), box))
        check(deg == (4, 3, 5) and len(coeff) == 120, 'degrees on the box %d' % (9 + e))
        for value in coeff:
            check(value > 0, 'nonpositive Bernstein coefficient on the box %d' % (9 + e))
        check(min(coeff) == smallest, 'smallest coefficient on the box %d' % (9 + e))
        total += len(coeff)
    # l = 2, e = 2: v = 1 - (1-x)V, w = (1-x)W; the factor (1-x)^2 is divided out
    x, W, V = variables(3)
    p = P(2, 2, x, 1 - (1 - x) * V, (1 - x) * W)
    for _ in range(2):
        quotient = {}
        for e in {(e[1], e[2]) for e in p.d}:
            acc = 0
            for i in range(max(f[0] for f in p.d) + 1):
                acc += p.d.get((i,) + e, 0)
                quotient[(i,) + e] = acc
            check(acc == 0, 'divisibility by 1 - x')
        quotient = Poly(3, quotient)
        identity(quotient * (1 - x), p, 'quotient by 1 - x')
        p = quotient
    deg, coeff = bernstein(substitute(p, [interval(x, F(2, 3), F(1)), interval(W, F(0), F(1, 2)), V]))
    check(deg == (6, 3, 5) and len(coeff) == 168, 'degrees on the box 11')
    for value in coeff:
        check(value > 0, 'nonpositive Bernstein coefficient on the box 11')
    check(min(coeff) == F(341, 810), 'smallest coefficient on the box 11')
    total += len(coeff)
    check(total == 5208, 'number of Bernstein coefficients')
    return '%d Bernstein coefficients on 11 boxes, all positive' % total


# ----------------------------------------------------------------------------------------------------
# 4. All integral multiplicities for d = 3, ..., 7                                (Sections 5.1 and 5.4)

def spectra(d, beta):
    q = 2 ** d
    for t in range((q - 1) * (q - 2) // (beta + 1) + 1):
        m1, rem = divmod((q - 2) * (q + beta - 1) - t, beta)
        if rem or t * (beta + 1) % 2:
            continue
        m2 = t * (beta + 1) // 2 - (q - 1 - beta) * (q - 1)
        m3, rem = divmod(((q - 2) * (q - 1) - t * (beta + 1)) * (beta - 1), beta)
        if rem or min(m1, m2, m3) < 0:
            continue
        yield t, (m1, m2, m3, t * (beta - 1) // 2)


def quadratic_form(d, beta, mults, i, p, r):
    """A, B, E of Proposition 5.3 computed directly from the closed forms of Proposition 3.5."""
    q, l = 2 ** d, 2 ** (i - 1)
    k, a, u = (q - 1) * beta, q + beta - 3, (q - 2) * (beta - 1)
    c, R = l * (2 * l - 1), (q - 2 * l) * (beta + 1 - 2 * l)
    N = k - c - R
    eig = list(zip((beta - 2, -1, -2, -3), mults))

    def average(f, principal):
        return F(1, k) * (principal + sum(m * f(h) for h, m in eig))

    def U(h):
        return c * (1 + F((h + 1) * (l - 1) * (q + beta - 2 * l - 4 - h), u))

    def J(h):
        return F(-c * R * (h + 1), u)

    def G(h):
        return F((2 * l - 1) * R * (h + 1) * (h + 3 - 2 * l), u)

    def I(j, s):
        return (2 * j + 1) * s - j * (j + 1)
    mu = average(lambda h: h * U(h), a * c * c) * F(1, c)
    nu = average(lambda h: h * G(h), a * R * R) * F(1, R)
    A = average(lambda h: h * h * U(h), a * a * c * c) - c * I(p, mu) - F(c * c, N) * (a - mu) ** 2
    B = average(lambda h: h * h * G(h), a * a * R * R) - R * I(r, nu) - F(R * R, N) * (a - nu) ** 2
    E = average(lambda h: h * h * J(h), a * a * c * R) - F(c * R, N) * (a - mu) * (a - nu)
    return A, B, E


def group_cells():
    counts, table = [], []
    for d in range(3, 8):
        q, cells = 2 ** d, 0
        check(not list(spectra(d, q // 2)), 'beta = 2^(d-1) has no integral multiplicities, d = %d' % d)
        for beta in range(q // 2 + 1, q - 1):
            found = list(spectra(d, beta))
            check(len(found) <= 1, 'at most one solution')
            for t, mults in found:
                cells += 1
                x = F(q - 1 - beta, beta) + F(t * (beta + 1), beta * (q - 1) * (q - 2))
                v = F(t * (beta + 1), (q - 1) * (q - 2))
                check(0 < x < 1 and 0 <= v <= 1, 'range of x and v')
                e = 3 * x.numerator // x.denominator
                a = q + beta - 3
                good = []
                for i in range(2, d):
                    l = 2 ** (i - 1)
                    for f in ((0, 1, 2) if i == 2 else (0,)):
                        r = a - 2 * (2 * l - 1) - 1 - f
                        A, B, E = quadratic_form(d, beta, mults, i, 2 * (l - 1), r)
                        det, value = E * E - A * B, P(f, l, x, v, F(1, beta))
                        c, R = l * (2 * l - 1), (q - 2 * l) * (beta + 1 - 2 * l)
                        # (5.6): E^2 - A B = c R (l-1)(2l-1) beta P_e / T
                        check(det * (q + beta - 3 * l) == value * c * R * (l - 1) * (2 * l - 1) * beta,
                              'P_e agrees with the determinant, d = %d, beta = %d' % (d, beta))
                        if det > 0:
                            good.append((i, f))
                check(bool(good), 'd = %d, beta = %d is excluded' % (d, beta))
                if d <= 6:
                    check((2, e) in good, 'layer 2 with e = floor(3x), d = %d, beta = %d' % (d, beta))
                    table.append((d, beta, t))
        counts.append(cells)
    check(counts == [2, 4, 9, 20, 45], 'number of integral solutions for d = 3, ..., 7')
    check(table == [(d, b, t) for d, row in TABLE.items() for b, t in row], 'Table 3 of the manuscript')
    # the bilinear forms graphs themselves are not excluded: with e = 0, (5.6) vanishes in every layer
    for d in range(3, 9):
        q = 2 ** d
        beta, mults = q - 1, (2 * (q - 2), 0, (q - 2) ** 2, 0)
        check(list(spectra(d, beta)) == [(0, mults)], 'local spectrum of Bil_2(d x d)')
        for i in range(2, d):
            l = 2 ** (i - 1)
            A, B, E = quadratic_form(d, beta, mults, i, 2 * (l - 1), q + beta - 3 - 2 * (2 * l - 1) - 1)
            check(E * E - A * B == (0 if PLANT != 'cells' else 1), '(5.6) is zero for Bil_2(%d x %d)' % (d, d))
    return '80 = 2+4+9+20+45 integral solutions for d = 3..7, all excluded'


TABLE = {
    3: [(5, 7), (6, 6)],
    4: [(9, 21), (11, 12), (13, 15), (14, 14)],
    5: [(18, 48), (22, 28), (23, 33), (24, 18), (25, 30), (26, 20), (27, 12), (29, 31), (30, 30)],
    6: [(37, 95), (39, 84), (41, 93), (42, 84), (43, 79), (44, 78), (45, 81), (47, 52), (48, 66), (50, 56),
        (51, 30), (52, 58), (53, 37), (55, 56), (56, 42), (57, 30), (58, 20), (59, 12), (61, 63), (62, 62)],
}


# ----------------------------------------------------------------------------------------------------
# 5. Positive controls on actual graphs                                                     (Section 7)

def rank_table(b, d, e):
    """Ranks of all d x e matrices over the prime field with b elements; index = base-b digits, row by row."""
    size = b ** e
    rows = list(product(range(b), repeat=e))
    index = {r: i for i, r in enumerate(rows)}
    sub = [[index[tuple((x - y) % b for x, y in zip(r, s))] for s in rows] for r in rows]
    scale = [[index[tuple(c * x % b for x in r)] for r in rows] for c in range(b)]
    # rank by enumerating row spaces: extend one row at a time
    spaces, level = {(0,): 0}, {(): (0,)}

    def span(space, r):
        if r in space:
            return space
        return tuple(sorted({sub[s][scale[c][r]] for s in space for c in range(b)}))
    for _ in range(d):
        nxt = {}
        for key, space in level.items():
            for r in range(size):
                nxt[key + (r,)] = span(space, r)
        level = nxt
        for s in level.values():
            spaces.setdefault(s, 0)
    for s in spaces:
        n, g = len(s), 0
        while n > 1:
            n, g = n // b, g + 1
        spaces[s] = g
    return {key: spaces[s] for key, s in level.items()}, sub


def bilinear_graph(b, d, e):
    """Check Proposition 3.5 entry by entry for every layer of the bilinear forms graph Bil_b(d x e)."""
    ranks, sub = rank_table(b, d, e)
    q, beta = b ** d, b ** e - 1
    D = (q - 1) // (b - 1)
    k, b1 = D * beta, (D - 1) * (beta + 1 - b)
    X = [z for z, g in ranks.items() if g == 1]
    check(len(X) == k, 'valency of Bil_%d(%d x %d)' % (b, d, e))

    def dist(z, y):
        return ranks[tuple([sub[s][r] for s, r in zip(z, y)])]
    L = [[int(dist(z, y) == 1) for y in X] for z in X]
    Lbits = [sum(1 << j for j, w in enumerate(row) if w) for row in L]
    L2 = [[bin(r & s).count('1') for s in Lbits] for r in Lbits]
    for i in range(1, d + 1):
        layer = [y for y, g in ranks.items() if g == i]
        n = len(layer)
        br, z = (b ** i - 1) // (b - 1), b ** i
        ci, bi = br * b ** (i - 1), (D - br) * (beta + 1 - z)
        C, Bm = [], []
        for x in X:
            near = far = 0
            for j, y in enumerate(layer):
                g = dist(x, y)
                if g < i:
                    near |= 1 << j
                elif g > i:
                    far |= 1 << j
            C.append(near)
            Bm.append(far)
        if PLANT == 'graphs' and i == 2:              # move one entry of the first row
            C[0] ^= (C[0] & -C[0]) | (~C[0] & (C[0] + 1))
        check(all(bin(r).count('1') * k == n * ci for r in C) and all(bin(r).count('1') * k == n * bi for r in Bm),
              'row sums in the layer %d' % i)
        # coefficients (of 1, L, L^2) of b_1 times the closed forms
        m, s = br - b ** (i - 1), q + beta - 2 * b - z
        forms = [(C, C, (ci * (b1 + m * s), ci * m * (s - 1), -ci * m)),
                 (Bm, C, (-ci * bi, -ci * bi, 0)),
                 (Bm, Bm, (br * bi * (1 + b - z), br * bi * (2 + b - z), br * bi))]
        for left, right, (f0, f1, f2) in forms:
            constant = None
            for r in range(k):
                for w in range(k):
                    value = k * b1 * bin(left[r] & right[w]).count('1') \
                        - n * (f0 * (r == w) + f1 * L[r][w] + f2 * L2[r][w])
                    if constant is None:
                        constant = value
                    if value != constant:
                        raise Failure('Gram matrix in the layer %d of Bil_%d(%d x %d)' % (i, b, d, e))
            check(True, '')
    return '%d vertices' % len(ranks)


def triangular(n):
    pairs = list(combinations(range(n), 2))
    return pairs, [[int(len(set(p) & set(r)) == 1) for r in pairs] for p in pairs]


def folded_halved_cube():
    """The graph with classical parameters (2, 3, 2, 7): 3^d - 1 = 8 is a power of two for d = 2."""
    full = 255
    verts = [w for w in range(256) if bin(w).count('1') % 2 == 0 and w < full - w]
    check(len(verts) == 64 == (3 ** 2 - 1) ** 2, 'order of the folded halved 8-cube')
    adj = [[int(bin(s ^ w).count('1') in (2, 6)) for w in verts] for s in verts]
    bits = [sum(1 << j for j, w in enumerate(row) if w) for row in adj]
    for s in range(64):
        for w in range(64):
            common = bin(bits[s] & bits[w]).count('1')
            check(common == (28 if s == w else 12), 'strongly regular (64,28,12,12)')
    pairs, tri = triangular(8)
    nb = [verts.index(min((1 << i) | (1 << j), full - ((1 << i) | (1 << j)))) for i, j in pairs]
    check(verts[0] == 0 and sorted(nb) == [w for w in range(64) if adj[0][w]], 'neighbours of the zero word')
    check(all(adj[nb[s]][nb[w]] == tri[s][w] for s in range(28) for w in range(28)), 'local graph T(8)')


def group_graphs():
    if PLANT == 'graphs':
        bilinear_graph(2, 3, 3)
    notes = ['Bil_%d(%dx%d): %s' % (b, d, e, bilinear_graph(b, d, e)) for b, d, e in ((2, 3, 3), (2, 3, 4), (3, 3, 3))]
    folded_halved_cube()
    return '; '.join(notes)


# ----------------------------------------------------------------------------------------------------
# 6. Classical parameters (d, 3, 2, 3^d - 2)                                                 (Section 6)

def group_base_three():
    (q,) = variables(1)
    k2, a, u2 = (q - 1) * (q - 2), 2 * (q - 3), (q - 3) * (q - 4)           # 2k, a_1, 2b_1
    bb2 = (q - 9) * (q - 10)                                                # 2b_2
    identity(k2 - u2 - 2, 2 * a, 'a_1')
    # 2 * sum (h+4)(h+1) over the nonprincipal eigenvalues
    S2 = 2 * a * (F(1, 2) * k2 - a - 5) + 4 * (k2 - 2)
    identity(S2, 2 * (q - 3) * (q - 1) * (q - 4), 'sum of (h+4)(h+1)')
    identity(S2 + 2 * (k2 - 2), 2 * (q - 2) * ((q - 1) * (q - 4) + 2), 'sum of (h+4)(h+1) + 2')

    def forms(h):                                                           # 2 b_1 times U_2, J_2, G_2
        return (12 * (u2 + 2 * (h + 1) * (2 * q - 17 - h)), -12 * bb2 * (h + 1), 4 * bb2 * (h + 1) * (h - 5))
    for h in (q - 5, q.lift(-4), q.lift(-1)):
        U, J, G = forms(h)
        s, r = 2 * h + q - 2, (q - 10) * (h + 1)
        identity(s * s * G + 2 * s * r * J + r * r * U, 0 * q, 'norm of D_0')
    # constant column sum gamma of D_0: k gamma = (2a+q-2) b_2 + (q-10)(a+1) c_2, gamma = (q-10)(5q-6)/(q-2)
    identity((2 * a + q - 2) * bb2 + 24 * (q - 10) * (a + 1), (q - 10) * (5 * q - 6) * (q - 1), 'column sums of D_0')
    identity((q - 10) * (5 * q - 6), (q - 2) * (5 * q - (46 if PLANT != 'base3' else 45)) - 32, 'gamma modulo 1')
    # second branch: 2 m_(-2) + 3 m_(-3) = 2 (m_(-2) + m_(-3)), hence m_(-3) = 0
    identity(a + (q - 2) * (q - 5), k2 - 2 - 2 * (q - 2), 'trace in the second branch')
    # T(q-1): number of vertices, valency, eigenvalues n-4 (n-1 times) and -2
    identity(k2, (q - 1) * (q - 2), 'order of T(q-1)')
    identity(a, 2 * ((q - 1) - 2), 'valency of T(q-1)')
    identity(q - 5, (q - 1) - 4, 'second eigenvalue of T(q-1)')
    for d in range(2, 16):
        Q = 3 ** d
        beta = Q - 2
        power = (Q - 1) & (Q - 2) == 0
        check(power == (d == 2), '3^d - 1 is a power of two only for d = 2, d = %d' % d)
        order, n = 1, 1
        for i in range(d):
            br, nx = (3 ** i - 1) // 2, (3 ** (i + 1) - 1) // 2
            bi, ci = ((Q - 1) // 2 - br) * (beta - 2 * br), nx * 3 ** i
            check(bi > 0 and n * bi % ci == 0, 'layer sizes, d = %d' % d)
            n = n * bi // ci
            order += n
        check(order == (Q - 1) ** d, 'number of vertices, d = %d' % d)
        if d >= 3:
            check(32 % (Q - 2) != 0 and (Q - 10) * (5 * Q - 6) % (Q - 2) != 0, 'gamma is not an integer, d = %d' % d)
            check(5 * (Q - 4) > 4 * (Q - 3) and 2 * (Q - 1) - 7 < 3 * (Q - 3) - 9, 'inequalities of Lemma 6.3')
    return 'identities in q = 3^d and direct values for d = 2..15'


# ----------------------------------------------------------------------------------------------------
# 7. The one-layer form of the formal proof                                                (Section 8)

def moments(q, B, l, v):
    """beta times <hU>/c, <h^2 U>/c, <h^2 M>/(cR), <hG>/R, <h^2 G>/R as polynomials in q, beta, l, v."""
    s = q + B - 1 + v                                 # beta (2 + x)
    U2 = (B * B * l + 2 * B * l * l + B * l * q - 6 * B * l + B + 2 * l * l * q + 2 * l * l * v - 2 * l * l - l * q * v
          - 5 * l * q - 5 * l * v + 5 * l + q * v + 3 * q + 3 * v - 3)
    G2 = (B ** 3 - 4 * B * B * l + 2 * B * B * q - 4 * B * B + 4 * B * l * l - 6 * B * l * q - 2 * B * l * v + 10 * B * l
          + B * q * q - 3 * B * q + B * v + 3 * B + 4 * l * l * q + 4 * l * l * v - 4 * l * l - 2 * l * q * q + 8 * l * q
          + 6 * l * v - 6 * l + q * q - 5 * q - 4 * v + 4)
    return (l - 1) * s, U2, s, (q + B - 3) * B - (2 * l - 1) * s, G2


def layer_form(q, B, l, v, n, D, S, p, r):
    """D^2 beta Phi for the average Phi of the left side of (8.1) with rho = n/D and sigma = S/D."""
    a, c, R = q + B - 3, l * (2 * l - 1), (q - 2 * l) * (B + 1 - 2 * l)
    U1, U2, M2, G1, G2 = moments(q, B, l, v)
    return (n * n * c * (U2 - (2 * p + 1) * U1 + p * (p + 1) * B) + 2 * n * D * c * R * M2
            + D * D * R * (G2 - (2 * r + 1) * G1 + r * (r + 1) * B)
            - 2 * S * (n * c * (a * B - U1) + D * R * (a * B - G1)) + S * S * (2 * l - 1) * (q + B - 3 * l) * B)


def choice(q, B, l, row):
    """rho, sigma, p, r of Table 4, as arguments of layer_form."""
    y = q - 1 - B
    if row == 1:
        n, D, e = 2 * (B + 1 - 2 * l), 2 * l - 1, 0
        S = (B + 1 - 2 * l) * (4 * l - 1) + y * D
    else:
        n, D, e = [(7 * (B - 3), 10, 0), (3 * (B - 3), 4, 1), (3 * (B - 3), 4, 2)][row - 2]
        if PLANT == 'slope' and row == 2:
            n, D = 701 * (B - 3), 1000
        S = 2 * n + (q - 4 - e) * D
    if PLANT == 'form':
        S = S + D
    return n, D, S, 2 * (l - 1), q + B - 3 - 2 * (2 * l - 1) - 1 - e


def far_ends(Q, y, l):
    """-beta (2l-1) Phi in the first row of Table 4 for q = Q l, at v = 0 and at v = 1."""
    low = (l ** 4 * (Q - 2 * y - 2) * (6 * Q * y + 2 * Q - 8 * y - Q * Q)
           + l ** 3 * (Q ** 3 - 5 * Q * Q * y - 3 * Q * Q + 8 * Q * y * y + 8 * Q * y + 4 * y ** 3 - 4 * y * y + 4 * y + 4)
           - l * l * (Q * Q * y + Q * Q - 8 * Q * y - 4 * Q + 4 * y ** 3 + 4 * y * y + 12 * y + 4) + l * y * y * (Q - 2))
    high = l * l * (Q - 2 * y - 2) * (l * l * (6 * Q * y + 6 * Q - 8 * y - 8 - Q * Q)
                                      - l * (5 * Q * y + Q + 2 * y * y - 2) + Q * y - Q + 2 * y * y + 4 * y + 2)
    return low, high


def lean_numerator(name, q, y, v):
    """K and the polynomial K beta Phi on the right side of the theorem `name` in DRGClassicalAllBeta/Main.lean,
    which has the form ((N0) + (N1) * v) / (K * (q - 1 - y)) with expanded polynomials N0, N1 in q, y."""
    with open(os.path.join(HERE, 'DRGClassicalAllBeta', 'Main.lean'), 'r', encoding='utf-8') as f:
        text = ' '.join(f.read().split())
    start = text.find('theorem %s : ' % name)
    found = re.search(r'= \(\(([^()]*)\) \+ \(([^()]*)\) \* v\) / \(([0-9]+) \* \(q - 1 - y\)\) $',
                      text[start:text.find(':= by', start)])
    check(start >= 0 and found is not None, 'right side of %s' % name)
    parts = []
    for part in found.groups()[:2]:
        total = q.lift(0)
        for term in part.replace(' - ', ' + -').split(' + '):
            value = q.lift(1)
            for factor in term.split(' * '):
                base, _, power = factor.partition(' ^ ')
                value = value * ({'q': q, 'y': y}[base] if base in ('q', 'y') else int(base)) ** int(power or 1)
            total = total + value
        parts.append(total)
    return int(found.group(3)), parts[0] + parts[1] * v


def group_form():
    q, B, l, v = variables(4)
    X, m = q - 1 - B + v, 2 * l - 1                   # X = beta x
    U1, U2, M2, G1, G2 = moments(q, B, l, v)
    identity(B * U2, U1 * U1 + B * B * l * (q + B - 3 * l)
             + (l - 1) * (l * (B - X) * (3 * B + X) + X * (B + X) - v * q * B), 'average of h^2 U in q, beta, l, v')
    identity(B * G2, G1 * G1 + m * ((B + X) * (2 * B + X) * (B + 1 - 2 * l) + B * v * (1 - v)),
             'average of h^2 G in q, beta, l, v')
    # first row: q = Q l; coordinates Q, z = Q - y, l, v
    Q, z, l, v = variables(4)
    y, q = Q - z, Q * l
    B = q - 1 - y
    low, high = far_ends(Q, y, l)
    N = -((1 - v) * low + v * high)                   # beta (2l-1) Phi
    identity(layer_form(q, B, l, v, *choice(q, B, l, 1)), (2 * l - 1) * N, 'one-layer form, far layers')
    check([sum(1 for e in N.d if e[3] == j) for j in (0, 1)] == [32, 22] and len(N.d) == 54, '54 = 32 + 22 terms')
    u, w = q - 2 * l, B + 1 - 2 * l
    identity(low - high, u * w * w + 4 * l * (l - 1) * (2 * l - 1) * u * w - 8 * l * l * (l - 1) * w * w,
             'coefficient of v in the far layers')
    # second to fourth row: l = 2; coordinates q, z = beta - 3, v
    q, z, v = variables(3)
    for row in (2, 3, 4):
        f = layer_form(q, z + 3, q.lift(2), v, *choice(q, z + 3, q.lift(2), row))
        check([sum(1 for e in f.d if e[2] == j) for j in (0, 1)] == [10, 4] and len(f.d) == 14
              and max(e[0] + e[1] for e in f.d) == 3, '14 = 10 + 4 terms, row %d' % row)
    # the same three rows in q, y, v: comparison with the numerators in the Lean source, coefficient by coefficient
    q, y, v = variables(3)
    for row, name in ((2, 'TT_reg20'), (3, 'TT_reg21'), (4, 'TT_reg22')):
        K, N = lean_numerator(name, q, y, v)
        n, D, S, p, r = choice(q, q - 1 - y, q.lift(2), row)
        identity(K * layer_form(q, q - 1 - y, q.lift(2), v, n, D, S, p, r), D * D * N, 'row %d of Table 4 and %s' % (row, name))
    # an arbitrary slope: the coefficient of v l^4 in beta Phi for q = Q l and sigma = 2 l rho + s
    Q, y, l, v, rho, s = variables(6)
    q = Q * l
    B = q - 1 - y
    f = layer_form(q, B, l, v, rho, 1, 2 * l * rho + s, 2 * (l - 1), q + B - 3 - 2 * (2 * l - 1) - 1)
    check(max(e[2] for e in f.d if e[3]) == 4, 'degree in l of the coefficient of v')
    identity(Poly(6, {e: c for e, c in f.d.items() if e[2] == 4 and e[3] == 1}),
             -2 * (Q - 2) * (rho - Q + 2) * (rho + 3 * (Q - 2)) * v * l ** 4, 'leading coefficient of v')
    # beta = q/2 and beta = q - 2
    (B,) = variables(1)
    identity((2 * B - 2) * ((3 * B - 1) * (B + 1) - (2 * B - 1)), B * B * (6 * B - 6), 'm_1 for beta = q/2')
    identity(B * (6 * B - 6), (B + 1) * (6 * B - 12) + 12, 'm_1 for beta = q/2 modulo beta + 1')
    (l,) = variables(1)
    identity(far_ends(l.lift(8), l.lift(1), l)[1], 32 * l * l * (2 * l * l - 6 * l + 1), 'beta = q - 2 in the layer l = q/8')
    identity(far_ends(l.lift(4), l.lift(1), l)[1], 0 * l, 'beta = q - 2 in the layer l = q/4')
    # direct values: the row chosen for beta gives a negative form at both ends of the range of v
    cells = 0
    for d in range(3, 11):
        q = 2 ** d
        for B in range(q // 2 + 1, q - 1):
            y, l = q - 1 - B, 2
            ends = (F(2 * y, q - 2), F(1))
            if y == 1:
                row, l, ends = (2, 2, ends[1:]) if d <= 4 else (1, q // 8, ends[1:])
            elif 32 * (2 * y + 1) < 7 * q:
                row, l = 1, q
                while 7 * q > 16 * (2 * y + 1) * l or 8 * (2 * y + 1) * l >= 7 * q:
                    l //= 2
                check(4 <= l <= q // 8, 'far layer, d = %d, beta = %d' % (d, B))
            else:
                row = 2 if 4 * y <= q - 1 else 3 if 5 * y <= 2 * q - 3 else 4
            for v in ends:
                check(layer_form(q, B, l, v, *choice(q, B, l, row)) < 0, 'negative form, d = %d, beta = %d' % (d, B))
            cells += 1
    return '54 and 14 terms; rows 2-4 equal to the Lean source; %d values of beta for d = 3..10' % cells


# ----------------------------------------------------------------------------------------------------
# 0. Files of this folder and the source of this program

def group_files():
    with open(os.path.abspath(__file__), 'rb') as f:
        source = f.read().decode('utf-8')
    if PLANT == 'files':
        source += '\nprobe = 1 / 2\n'
    nodes = list(ast.walk(ast.parse(source)))
    check(not any(isinstance(w, ast.Div) for w in nodes), 'true division in the source')
    check(all(type(w.value).__name__ in ('int', 'str', 'bool', 'NoneType') for w in nodes if isinstance(w, ast.Constant)),
          'floating-point constant in the source')
    check(not any(isinstance(w, ast.Name) and w.id in ('float', 'complex') for w in nodes),
          'floating-point conversion in the source')
    listing = os.path.join(HERE, 'SHA256SUMS.txt')
    if not os.path.exists(listing):
        return 'no floating-point operation in the source; SHA256SUMS.txt not present'
    n = 0
    with open(listing, 'r', encoding='ascii') as f:
        for line in f.read().splitlines():
            digest, name = line.split('  ', 1)
            with open(os.path.join(HERE, *name.split('/')), 'rb') as g:
                check(hashlib.sha256(g.read()).hexdigest() == digest, 'SHA-256 of %s' % name)
            n += 1
    return 'no floating-point operation in the source; %d file hashes agree' % n


GROUPS = [
    ('files', 'source and file hashes', group_files),
    ('layers', 'layer recursions and closed forms, all b', group_layers),
    ('averages', 'averages and the polynomials P_0, P_1, P_2', group_averages),
    ('boxes', 'positivity on eleven boxes', group_boxes),
    ('cells', 'integral multiplicities for d = 3, ..., 7', group_cells),
    ('graphs', 'actual graphs', group_graphs),
    ('base3', 'parameters (d, 3, 2, 3^d - 2)', group_base_three),
    ('form', 'one-layer form of Section 8', group_form),
]
PLANTS = GROUPS + [('slope', 'slope in the second row of Table 4', group_form)]


def main():
    global PLANT
    args = sys.argv[1:]
    if args not in ([], ['--force-fail']):
        print('usage: python3 verify.py [--force-fail]')
        return 2
    if not args:
        bad = 0
        for name, title, run in GROUPS:
            start = COUNT[0]
            try:
                note = run()
                print('ok    %-46s %6d checks%s' % (title, COUNT[0] - start, '  (%s)' % note if note else ''))
            except Failure as error:
                bad += 1
                print('FAIL  %-46s %s' % (title, error))
        print('CHECKS=%d BAD=%d FLOATOPS=0 EXIT=%d' % (COUNT[0], bad, int(bad > 0)))
        return int(bad > 0)
    missed = 0
    for name, title, run in PLANTS:
        PLANT = name
        try:
            run()
            missed += 1
            print('MISSED    planted error in: %s' % title)
        except Failure as error:
            print('detected  planted error in: %-46s %s' % (title, error))
    code = 2 if missed else 1
    print('PLANTED=%d DETECTED=%d EXIT=%d' % (len(PLANTS), len(PLANTS) - missed, code))
    return code


if __name__ == '__main__':
    sys.exit(main())
