#!/usr/bin/env python3
"""Brute-force point counts of genus-3 hyperelliptic curves y^2 = f(x) over F_{p^n}.

Independent sanity check (plain Python, not Lean) for the note in ../PAPER.tex.
Counts points on the smooth model: affine points, plus 1 point at infinity when
deg f = 7, plus #{y : y^2 = lc(f)} points at infinity when deg f = 8.

  python3 point_counts.py
prints
  y^2 = x^7+x+1 over F_3^n, n = 1,2,3,6: 4 10 46 784
  y^2 = x^7+x+2 over F_3^n, n = 1,2,3:   4 10 10
  y^2 = x^8+1   over F_7^n, n = 1,2,3:   8 92 344
"""
import itertools


def field(p, n):
    """Return (elements, mul, add) for F_{p^n} = F_p[t]/(m) with m the first
    monic irreducible polynomial of degree n in lexicographic order."""

    def has_factor(m):
        def rem(a, b):
            a = a[:]
            while len(a) >= len(b):
                c = a[-1] * pow(b[-1], -1, p) % p
                s = len(a) - len(b)
                for i, bb in enumerate(b):
                    a[s + i] = (a[s + i] - c * bb) % p
                while a and a[-1] == 0:
                    a.pop()
            return a

        for d in range(1, n // 2 + 1):
            for cs in itertools.product(range(p), repeat=d):
                if not rem(m[:], list(cs) + [1]):
                    return True
        return False

    for cs in itertools.product(range(p), repeat=n):
        m = list(cs) + [1]
        if n == 1 or (m[0] != 0 and not has_factor(m)):
            break

    def mul(a, b):
        r = [0] * (2 * n - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
        for k in range(2 * n - 2, n - 1, -1):
            c = r[k]
            if c:
                for t in range(n + 1):
                    r[k - n + t] = (r[k - n + t] - c * m[t]) % p
        return tuple(r[:n])

    def add(a, b):
        return tuple((x + y) % p for x, y in zip(a, b))

    return list(itertools.product(range(p), repeat=n)), mul, add


def count(p, n, coeffs):
    """coeffs: dict exponent -> integer coefficient of f."""
    els, mul, add = field(p, n)
    zero = tuple([0] * n)
    sq = {}
    for y in els:
        s = mul(y, y)
        sq[s] = sq.get(s, 0) + 1
    deg = max(coeffs)
    total = 0
    for x in els:
        v, xp = zero, tuple([1] + [0] * (n - 1))
        for e in range(deg + 1):
            c = coeffs.get(e, 0) % p
            if c:
                v = add(v, tuple(c * a % p for a in xp))
            xp = mul(xp, x)
        total += sq.get(v, 0)
    if deg == 7:
        return total + 1
    lc = tuple([coeffs[deg] % p] + [0] * (n - 1))
    return total + sq.get(lc, 0)


if __name__ == "__main__":
    print("y^2 = x^7+x+1 over F_3^n, n = 1,2,3,6:",
          *[count(3, n, {7: 1, 1: 1, 0: 1}) for n in (1, 2, 3, 6)])
    print("y^2 = x^7+x+2 over F_3^n, n = 1,2,3:  ",
          *[count(3, n, {7: 1, 1: 1, 0: 2}) for n in (1, 2, 3)])
    print("y^2 = x^8+1   over F_7^n, n = 1,2,3:  ",
          *[count(7, n, {8: 1, 0: 1}) for n in (1, 2, 3)])
