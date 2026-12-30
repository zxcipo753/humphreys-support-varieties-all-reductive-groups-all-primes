#!/usr/bin/env python3
"""Finite checks for the support formula in main.tex. Python 3.9+ standard library only.

Run python3 -IB -W error verify.py. No file or network inputs.
The proof uses the finite certificates. The classical examples are regression tests.
The length B printed below is the fixed-face bound of Section 5.
The noncomputational theorems and geometric arguments are in main.tex.
"""
from itertools import product, combinations
from collections import defaultdict, Counter
from random import Random
from math import gcd, prod
from fractions import Fraction
from functools import lru_cache


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def rank(a, p):
    """Rank over F_p, or over Q if p=0."""
    if not a:
        return 0
    pivots = {}
    for v in a:
        row = list(v)
        for j in range(len(row)):
            if p:
                row[j] %= p
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = row
                break
            prev = pivots[j]
            x = row[j]
            for k in range(j, len(row)):
                row[k] = row[k] * prev[j] - x * prev[k]
                if p:
                    row[k] %= p
            if not p:
                gc = gcd(*row)
                if gc > 1:
                    row = [x // gc for x in row]
    return len(pivots)


class Fold:
    """Use a simply laced integral root basis, with diagram automorphism."""

    def __init__(self, name):
        r = int(name[-1])
        n = {"F4": 6, "G2": 4}.get(name, r)
        edges = [(0, 2), (1, 3)] + [(i, i + 1) for i in range(2, n - 1)]
        sigma = {"F4": (5, 1, 4, 3, 2, 0), "G2": (1, 2, 0, 3)}.get(
            name, tuple(range(n))
        )
        if name == "G2":
            edges = [(j, 3) for j in range(3)]
        self.edges = edges
        self.n = n
        self.simple = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
        self.c = tuple(
            tuple(
                2 if i == j else -int((i, j) in edges or (j, i) in edges)
                for j in range(n)
            )
            for i in range(n)
        )

        def perm(a):
            return tuple(a[sigma[i]] for i in range(n))

        def orb(a):
            out = [a]
            b = perm(a)
            while b != a:
                out.append(b)
                b = perm(b)
            return out

        def root_closure():
            roots = set(self.simple)
            stack = list(roots)
            while stack:
                a = stack.pop()
                for i, alpha in enumerate(self.simple):
                    if dot(self.c[i], a) != -1:
                        continue
                    b = add(a, alpha)
                    if b not in roots:
                        stack.append(b)
                        roots.add(b)
            return roots

        pos = root_closure()
        self.positive = sorted(pos, key=lambda a: (sum(a), a))
        self.groups = [orb(a) for a in self.simple if a == max(orb(a))]
        self.reps = {}
        self.coeff = {}

        def factor(a):
            value = 1
            for i in range(n):
                if a == self.simple[i]:
                    return 1
                if dot(self.c[i], a) == 1:
                    b = tuple(x - y for x, y in zip(a, self.simple[i]))
                    assert b in pos
                    value = self.sign(self.simple[i], b) * self.sign(
                        perm(self.simple[i]), perm(b)
                    )
                    return value * self.factors[b]
            raise AssertionError(a)

        self.factors = {}
        for a in self.positive:
            self.factors[a] = factor(a)
        for a in self.positive:
            if a != max(orb(a)):
                continue
            b = tuple(sum(dot(a, x) for x in grp) for grp in self.groups)
            assert b not in self.reps
            self.reps[b] = orb(a)
            eps = 1
            for x in self.reps[b]:
                self.coeff[x] = eps
                eps *= self.factors[x]
            assert eps == 1
        self.pair = {}
        self.br = {}
        for a, oa in self.reps.items():
            h = tuple(sum(x[i] for x in oa) for i in range(n))
            self.pair[a] = tuple(dot(self.c[grp[0].index(1)], h) for grp in self.groups)
            for b, ob in self.reps.items():
                ab = add(a, b)
                if ab not in self.reps:
                    continue
                vals = Counter()
                for u, v in product(oa, ob):
                    if add(u, v) in pos:
                        vals[add(u, v)] += (
                            self.coeff[u] * self.coeff[v] * self.sign(u, v)
                        )
                ds = {vals[t] * self.coeff[t] for t in self.reps[ab]}
                assert len(ds) == 1 and 0 not in ds
                k = next(iter(ds))
                length = 1
                while (
                    tuple(y - length * x for x, y in zip(a, b)) in self.reps
                    or tuple(length * x - y for x, y in zip(a, b)) in self.reps
                ):
                    length += 1
                assert abs(k) == length
                self.br[a, b] = (ab, k)
        assert (
            len(self.reps) == {"E6": 36, "E7": 63, "E8": 120, "F4": 24, "G2": 6}[name]
        )

    def sign(self, a, b):
        return (-1) ** ((dot(a, b) + sum(a[j] * b[i] for i, j in self.edges)) % 2)

    def rejected(self, d, g):
        # An exact open orbit witness that cannot complete to a triple.
        rng = Random(173)
        neg = lambda a: tuple(-x for x in a)
        gr0 = g[0] + [neg(a) for a in g[0]]
        i2 = {a: i for i, a in enumerate(g[2])}
        i0 = {a: i + self.n for i, a in enumerate(gr0)}
        dim = len(i0) + self.n
        lifted = [0] * self.n
        for m, grp in zip(d, self.groups):
            for root in grp:
                lifted[root.index(1)] = m

        def members(a):
            if a in self.reps:
                return [(x, self.coeff[x]) for x in self.reps[a]]
            return [(neg(x), self.coeff[x]) for x in self.reps[neg(a)]]

        def bracket(a, b):
            c = add(a, b)
            first = members(c)[0][0]
            return sum(
                u * v * self.sign(x, y)
                for x, u in members(a)
                for y, v in members(b)
                if add(x, y) == first
            )

        for trial in range(8):
            e = [rng.randrange(-8, 9) for a in g[2]]
            act = [[e[j] * a[i] for a, j in i2.items()] for i in range(len(d))]
            for b in gr0:
                row = [0] * len(i2)
                for a, j in i2.items():
                    c = add(a, b)
                    if c in i2:
                        row[i2[c]] = e[j] * bracket(b, a)
                act.append(row)
            if rank(act, 1000003) < len(i2):
                continue
            span = []
            for b in g[2]:
                v = neg(b)
                row = [0] * dim
                for a, j in i2.items():
                    c = add(a, v)
                    if not any(c):
                        h = tuple(
                            sum(x[i] for x in self.reps[a]) for i in range(self.n)
                        )
                        row[: self.n] = [-e[j] * dot(h, t) for t in self.c]
                    elif c in i0:
                        row[i0[c]] = e[j] * bracket(a, v)
                span.append(row)
            return rank(span, 0) != rank(span + [lifted + [0] * len(gr0)], 0)
        return False

    def diagrams(self):
        r = len(self.groups)
        for d in product(range(3), repeat=r):
            g = defaultdict(list)
            for a in self.reps:
                g[dot(a, d)].append(a)
            top = max(g)
            if top == 0:
                continue
            dims = [len(g[i]) for i in range(top + 1)]
            dims[0] = 2 * dims[0] + r
            if any(y > x for x, y in zip(dims, dims[2:])):
                continue
            rows = [self.pair[a] for a in g[2]]
            if rank(rows, 0) != rank(rows + [d], 0):
                continue
            yield d, g, top

    def failures(self, p, g, top):
        fails = []
        rng = Random(1721)
        for i in range(1, top - 1):
            if not g[i + 2]:
                continue
            best = 0
            indices = {a: h for h, a in enumerate(g[i + 2])}
            entries = [
                (a, j, indices[ab], k)
                for a in g[2]
                for j, b in enumerate(g[i])
                if (a, b) in self.br
                for ab, k in (self.br[a, b],)
                if k % p
            ]
            for trial in range(48):
                M = [[0] * len(g[i + 2]) for _ in g[i]]
                coeff = {a: rng.randrange(p) if trial else 1 for a in g[2]}
                for a, j, l, k in entries:
                    M[j][l] += coeff[a] * k
                best = max(best, rank(M, p))
                if best == len(g[i + 2]):
                    break
            if best < len(g[i + 2]):
                fails.append((i, best, len(g[i + 2])))
        return fails


def exceptional():
    table = {
        "G2": (4, 0, 2, 3),
        "F4": (21, 0, 3, 8),
        "E6": (76, 0, 9, 22),
        "E7": (131, 5, 7, 20),
        "E8": (158, 11, 4, 12, 41),
    }
    left = []
    for name, expected in table.items():
        data = Fold(name)
        diagrams = list(data.diagrams())
        gaps = [
            (d, g) for d, g, t in diagrams if any(not g[j] for j in range(4, t + 1, 2))
        ]
        for d, g in gaps:
            assert name[0] == "E" and data.rejected(d, g), (name, d, "gap")
        counts = [len(diagrams), len(gaps)]
        certified = rejected = 0
        for p in ([2, 3, 5] if name == "E8" else [2, 3]):
            tests = [(d, g, t) for d, g, t in diagrams if t < 2 * p]
            counts.append(len(tests))
            for d, g, top in tests:
                f = data.failures(p, g, top)
                if not f:
                    certified += 1
                elif name[0] == "E" and data.rejected(d, g):
                    rejected += 1
                else:
                    left.append((name, p, d, top, f))
        assert tuple(counts) == expected
        # H is the sum of positive coroot heights.
        H = sum(sum(x) for x in data.reps)  # these five root systems are self-dual
        B = 2 * H + 3 * len(data.reps)
        print(
            name,
            "table",
            counts,
            "surjective",
            certified,
            "rejected",
            rejected,
            "H",
            H,
            "B",
            B,
        )
    assert left == [("G2", 3, (1, 0), 3, [(1, 0, 2)])]
    print("Sole special grading handled by the 7-dimensional argument:", left[0][:3])


def g2():
    def word(a, b, p):
        x, y = 100 * (1 + a) + 1, 100 * (1 + b) + 1
        l = 100 * p
        length = sum(c // l for c in (x, y, x + 3 * y, 2 * x + 3 * y, x + y, x + 2 * y))
        w = ""
        while not (min(x, y) > 0 and 2 * x + 3 * y < l):
            if x < 0:
                x, y = -x, x + y
                w += "1"
            elif y < 0:
                x, y = x + 3 * y, -y
                w += "2"
            else:
                assert 2 * x + 3 * y > l
                x = l - x - 3 * y
                w += "0"
            assert len(w) <= length
        assert len(w) == length
        return w

    assert [word(p - 1, 0, p) for p in [2, 3]] == ["012121012", "01212101"]
    assert [word(i, 0, 3) for i in [0, 1]] == ["012", "01212"]
    # G2 short string and degree-three perturbations in the seven.
    # Ordered weights -2, -1, -1, 0, 1, 1, 2.
    for a, b, c, d in product(range(3), repeat=4):
        m = [[0] * 7 for _ in range(7)]
        for i, j in ((0, 3), (1, 4), (2, 5), (3, 6)):
            m[i][j] = 1
        m[0][4], m[0][5], m[1][6], m[2][6] = a, b, c, d
        m2 = [[dot(r, s) % 3 for s in zip(*m)] for r in m]
        assert (rank(m, 3), rank(m2, 3)) == (4, 1)
    print("G2 words and 81 raising-operator perturbations passed")


def pair_count(b):
    """Highest matching count by recursion, in doubled b coordinates."""
    if len(b) < 2:
        return 0
    best = pair_count(b[1:])
    if b[1] - b[0] == 2:
        best = max(best, 1 + pair_count(b[2:]))
    return best


def separated(b, start):
    chosen = []
    for i, x in enumerate(b):
        if i >= start and (not chosen or x - b[chosen[-1]] >= 4):
            chosen.append(i)
    return chosen


def interpolated(b, sel, L):
    # b is twice the integral or half-odd-integral shifted weight.
    k = len(sel)
    assert k and sel[0] in (0, 1)
    j = 0
    n = len(b)
    y = []
    for i in range(n):
        if j < k and i == sel[j]:
            y.append(L + j)
            j += 1
        elif not j:
            y.append(min(Fraction(b[i], 4), L / 2))
        else:
            frac = Fraction((k - j) * (n + 1) + i + 1, 2 * (k + 1) * (n + 1))
            assert 0 < frac < Fraction(1, 2)
            y.append(L + j - 1 + frac)
    return tuple(y)


def prefix(t, b, y):
    assert all(x < v for x, v in zip(y, y[1:]))
    assert y[0] >= 0 if t == "D" else y[0] > 0
    for i, j in combinations(range(len(b)), 2):
        for sign in [-1, 1]:
            assert (y[j] + sign * y[i]) // 1 <= (b[j] + sign * b[i]) // 4, (
                t,
                b,
                y,
                i,
                j,
                sign,
            )
    if t != "D":
        factor = 2 if t == "B" else 1
        for a, v in zip(b, y):
            assert (factor * v) // 1 <= factor * a // 4, (t, b, y, a, v)


@lru_cache(None)
def compatible(y):
    """All avoiding signed pairs, with one optional singleton or fork.
    Record (pair count, parity of plus signs, singleton, fork).
    """
    if not y:
        return frozenset({(0, 0, False, False)})
    ans = set(compatible(y[1:]))
    for m, s, one, fork in compatible(y[1:]):
        if not fork and not one and y[0].denominator > 1:
            ans.add((m, s, True, False))
    for i in range(1, len(y)):
        tail = y[1:i] + y[i + 1 :]
        signs = [j for j, e in enumerate([-1, 1]) if (y[0] + e * y[i]).denominator > 1]
        for m, s, one, fork in compatible(tail):
            for j in signs:
                ans.add((m + 1, s ^ j, one, fork))
            if len(signs) == 2 and not one and not fork:
                ans.add((m, s, False, True))
    return frozenset(ans)


def check_classical(t, b):
    m = pair_count(b)
    mp = pair_count(b[1:])
    n = len(b)
    checks = []
    half = Fraction(1, 2)
    if t == "C":
        odd = b[0] == 2 and m == mp
        sel = separated(b, int(b[0] == 2 and not odd))
        assert len(sel) == n - m
        y = interpolated(b, sel, half if odd else Fraction(1))
        checks.append(y)
        assert (
            max(2 * j + one for j, _, one, f in compatible(y) if not f) <= 2 * m + odd
        )
    elif t == "B":
        if b[0] == 1:
            sel = separated(b, 1)
            assert len(sel) == n - 1 - mp
            y = interpolated(b, sel, half)
            checks.append(y)
            # A B singleton needs a nonintegral doubled entry, more restrictive
            # than the C singleton, so delete it and test the remaining pairs.
            assert max(j for j, _, _, _ in compatible(y)) <= mp + 1
            for i in range(n):
                if (2 * y[i]).denominator > 1:
                    assert max(j for j, _, _, _ in compatible(y[:i] + y[i + 1 :])) <= mp
        else:
            y = interpolated(b, separated(b, 0), half)
            checks.append(y)
            assert max(j for j, _, _, _ in compatible(y)) <= m
            y = tuple(half * (j + 1) for j in range(n))
            checks.append(y)
            assert all((2 * a).denominator == 1 for a in y)
    else:
        y = interpolated(b, separated(b, 0), Fraction(0))
        checks.append(y)
        assert max(j + f for j, _, _, f in compatible(y)) <= m
        if b[:2] == (0, 2):
            assert m == 1 + pair_count(b[2:])
        else:
            y = tuple(Fraction(2 * j + 1, 4) for j in range(n))
            checks.append(y)
            for j, s, _, f in compatible(y):
                assert not f
                if 2 * j == n:
                    assert s == 0
    for y in checks:
        prefix(t, b, y)
    return len(checks)


def classical():
    for t in "BCD":
        lists = tests = 0
        for n in range(4 if t == "D" else 2, 8):
            for base in {"C": (2, 4), "B": (1, 2, 3, 4), "D": (0, 1, 2, 3, 4)}[t]:
                for gaps in product((2, 4, 6), repeat=n - 1):
                    b = [base]
                    for g in gaps:
                        b.append(b[-1] + g)
                    tests += check_classical(t, tuple(b))
                    lists += 1
        print(t, "shifted tuples", lists, "prefix tests", tests)


def solve(c, d):
    a = [list(map(Fraction, row)) + [Fraction(x)] for row, x in zip(c, d)]
    for i in range(len(a)):
        a[i] = [v / a[i][i] for v in a[i]]
        for j, row in enumerate(a):
            if i != j:
                a[j] = [x - row[i] * y for x, y in zip(row, a[i])]
    return [row[-1] for row in a]


def profile(weights, p):
    counts = Counter(weights)
    free = []
    checks = []
    high = max(counts)
    if any(counts[i] != counts[-i] for i in counts):
        return None
    for m in range(high, p - 2, -1):
        n = counts[-m]
        if n < 0:
            return None
        if n == 0:
            continue
        for low in sorted(set((-m, m - 2 * (p - 1)))):
            free.append((low, low + 2 * (p - 1), n))
            checks.append((low, p - 1, n))
            for j in range(p):
                counts[low + 2 * j] -= n
    if any(v < 0 for v in counts.values()):
        return None
    if any(counts[j + 2] > counts[j] for j in range(0, p - 1)):
        return None
    for j in range(1, p - 1):
        if counts[j]:
            f = sum(n for a, b, n in free if a <= -j and j <= b and (a + j) % 2 == 0)
            checks.append((-j, j, counts[j] + f))
    return checks


def witness_test(graded, entries, checks, p):
    rng = Random(522)
    for trial in range(32):
        mat = [[] for _ in graded]
        for sub in entries:
            c = rng.randrange(p) if trial else 1
            for u, v, sgn in sub:
                mat[u].append((v, c * sgn))
        for low, power, n in checks:
            source = [i for i, x in enumerate(graded) if x == low]
            target = [i for i, x in enumerate(graded) if x == low + 2 * power]
            rows = []
            for i in source:
                vector = {i: 1}
                for _ in range(power):
                    out = defaultdict(int)
                    for u, a in vector.items():
                        for v, b in mat[u]:
                            out[v] += a * b
                    vector = {v: r % p for v, r in out.items() if r % p}
                rows.append([vector.get(t, 0) for t in target])
            if rank(rows, p) < n:
                break
        else:
            return True
    return False


def minuscule(name):
    source = Fold(name)
    outer = Fold("E8" if name == "E7" else "E7")
    r = outer.n - 1
    basis = [a for a in outer.positive if a[-1] == 1]
    assert len(basis) == (56 if name == "E7" else 27)
    data = []
    for d, g, height in source.diagrams():
        lifted = [0] * r
        for m, grp in zip(d, source.groups):
            for root in grp:
                lifted[root.index(1)] = m
        h = solve(source.c, lifted)
        if any(x.denominator != 1 for x in h):
            continue
        h = list(map(int, h))
        grading = [
            sum(x * dot(root, row) for x, row in zip(h, outer.c)) for root in basis
        ]
        entries = []
        for a in g[2]:
            sub = []
            for u in source.reps[a]:
                v = u + (0,)
                for i, root in enumerate(basis):
                    t = add(v, root)
                    if t in basis:
                        j = basis.index(t)
                        assert grading[j] == grading[i] + 2
                        sub.append((i, j, source.coeff[u] * outer.sign(v, root)))
            entries.append(sub)
        data.append((d, g, height, grading, entries))
    assert max(max(map(abs, r[3])) for r in data) == (27 if name == "E7" else 16)
    for p in ([5, 7, 11, 13, 17, 19, 23] if name == "E7" else [5, 7, 11, 13]):
        counts = Counter()
        for d, g, height, grading, entries in data:
            if height >= 2 * p:
                continue
            checks = profile(grading, p)
            if checks is not None and witness_test(grading, entries, checks, p):
                counts["ok"] += 1
            elif source.rejected(d, g):
                counts["rejected"] += 1
            else:
                print(name, p, d, height, Counter(grading), checks)
                counts["unresolved"] += 1
        expected = {
            "F4": {5: 10, 7: 13, 11: 14, 13: 15},
            "E6": {5: 13, 7: 17, 11: 19, 13: 20},
            "E7": {5: 22, 7: 33, 11: 40, 13: 42, 17: 43, 19: 44, 23: 44},
        }
        assert counts["unresolved"] == 0 and counts["ok"] == expected[name][p]
        print(name, p, "graded witnesses", counts["ok"], "excluded", counts["rejected"])


def adjoint():
    s = Fold("E8")
    pos = s.positive
    neg = lambda a: tuple(-x for x in a)
    roots = pos + [neg(a) for a in pos]
    ix = {a: i for i, a in enumerate(roots)}
    m = len(ix)
    actions = {}
    for a in pos:
        sub = []
        for b, k in ix.items():
            if b == neg(a):
                sub.extend((k, m + i, -v) for i, v in enumerate(a) if v)
            elif add(a, b) in ix:
                sub.append((k, ix[add(a, b)], s.sign(a, b)))
        for i, row in enumerate(s.c):
            if dot(row, a):
                sub.append((m + i, ix[a], -dot(row, a)))
        actions[a] = sub
    data = []
    for d, g, height in s.diagrams():
        if s.rejected(d, g):
            continue
        grading = [dot(a, d) for a in roots] + [0] * s.n
        entries = [actions[a] for a in g[2]]
        data.append((d, height, grading, entries))
    assert len(data) == 69
    assert max(max(map(abs, r[2])) for r in data) == 58
    for p in [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]:
        ok = 0
        for d, height, grading, entries in data:
            if height >= 2 * p:
                continue
            checks = profile(grading, p)
            if checks is not None and witness_test(grading, entries, checks, p):
                ok += 1
            else:
                raise AssertionError(("E8 failed", p, d, height))
        assert (
            ok
            == {
                7: 41,
                11: 55,
                13: 61,
                17: 64,
                19: 66,
                23: 67,
                29: 68,
                31: 69,
                37: 69,
                41: 69,
                43: 69,
                47: 69,
                53: 69,
            }[p]
        )
        print("E8", p, "graded witnesses", ok)


def tensor_generation(name):
    n = int(name[-1])
    data = Fold(name)
    if n < 8:
        ambient = Fold("E" + str(n + 1))
        reps = [a for a in ambient.positive if a[-1] == 1]
        steps = [tuple(dot(a, row) for row in ambient.c[:n]) for a in reps]
        if n == 6:
            steps += [tuple(-x for x in a) for a in steps]
    else:
        steps = list(data.pair.values())
        steps += [tuple(-x for x in a) for a in steps] + [(0,) * n] * n

    def shift(v):
        sign = 1
        a = [x + 1 for x in v]
        while min(a) < 0:
            j = a.index(min(a))
            a = [x - a[j] * r for x, r in zip(a, data.c[j])]
            sign = -sign
        return tuple(x - 1 for x in a), sign if min(a) > 0 else 0

    def casimir(d):
        return dot(solve(data.c, d), [x + 2 for x in d])

    def bigger(a, b):
        return a != b and all(
            x >= 0 and x.denominator == 1
            for x in solve(data.c, [x - y for x, y in zip(a, b)])
        )

    mult = {(0,) * n: 1}
    seen = set()
    first_powers = [0] * n
    for k in range(1, 7):
        new = Counter()
        for w, count in mult.items():
            for v in steps:
                x, eps = shift(add(w, v))
                if eps:
                    new[x] += count * eps
        assert min(new.values()) >= 0
        mult = +new
        for i, a in enumerate(data.simple, 1):
            if a not in mult or i in seen:
                continue
            seen.add(i)
            first_powers[i - 1] = k
            conflicts = defaultdict(list)
            for v in mult:
                if bigger(v, a):
                    c = (casimir(v) - casimir(a)) / 2
                    assert c.denominator == 1
                    for p in range(5, int(c) + 1):
                        if any(p % j == 0 for j in range(2, p)):
                            continue
                        if c % p == 0:
                            conflicts[p].append("".join(map(str, v)))
            # E7 node 3, E8 node 3 are obtained by an exterior square.
            if name == "E6" or i != 3:
                threshold = {"E6": 3, "E7": 7, "E8": 7}[name]
                assert all(q <= threshold for q in conflicts)
            if name in ["E7", "E8"] and i != 3:
                if name == "E8" and i == 2:
                    assert k == 3
                    top = add(data.simple[0], data.simple[7])
                    assert conflicts[7] == ["00000011"]
                    assert all(
                        not bigger(top, tuple(map(int, x)))
                        and "".join(map(str, top)) != x
                        for x in conflicts[7]
                    )
                    assert (
                        sum(
                            eps
                            for x, eps in (shift(add(data.simple[0], v)) for v in steps)
                            if x == a
                        )
                        > 0
                    )
                elif i != 9 - n:
                    assert not conflicts[7], (name, i, conflicts[7])
            if name == "E7":
                if i not in [1, 2, 3]:
                    assert not conflicts[5]
                if i == 1:
                    assert sum(w[0] ** 2 for w in steps) == 24
                elif i == 2:
                    top = add(data.simple[0], data.simple[6])
                    assert all(
                        not bigger(top, tuple(map(int, x)))
                        and "".join(map(str, top)) != x
                        for x in conflicts[5]
                    )
                    assert any(shift(add(data.simple[0], v)) == (a, 1) for v in steps)
                    assert (
                        sum(
                            eps
                            for x, eps in (shift(add(data.simple[0], v)) for v in steps)
                            if x == a
                        )
                        > 0
                    )
        if len(seen) == n:
            break
    assert len(seen) == n
    assert (
        first_powers
        == {
            "E6": [1, 2, 2, 3, 2, 1],
            "E7": [2, 3, 4, 4, 3, 2, 1],
            "E8": [2, 3, 4, 5, 4, 3, 2, 1],
        }[name]
    )
    print(name, "fundamental generation checks passed")


def independent_controls():
    # Two inequivalent symplectic forms for a rank-two image, and a rank-one
    # limit. X(x,y)=(S y,0), so X^2=0 for each symmetric S.
    sym = ((1, 0), (0, 1))
    alt = ((0, 1), (1, 0))
    one = ((1, 0), (0, 0))
    assert [rank(m, 2) for m in (sym, alt, one)] == [2, 2, 1]
    quad = lambda m, v: dot(v, [dot(r, v) for r in m]) % 2
    assert all(not quad(alt, v) for v in product((0, 1), repeat=2))
    assert quad(sym, (1, 0)) and quad(one, (1, 0))
    # Free strings are not implied by vanishing trace without the
    # centered-string condition. The four one-point strings here have
    # degrees -p, 0, 0, p and the operator is zero.
    for p in (2, 3, 5, 7):
        grade = [-p, 0, 0, p]
        assert sum((-1) ** (abs(i) // p) for i in grade) == 0
        checks = profile(grade, p)
        assert checks is None or not witness_test(grade, [], checks, p)
    # Negative control for the open rank witness. Two centered strings of
    # length 2 cannot be certified by a map of rank only 1.
    checks = profile([-1, -1, 1, 1], 5)
    assert checks == [(-1, 1, 2)]
    assert witness_test([-1, -1, 1, 1], [[(0, 2, 1), (1, 3, 1)]], checks, 5)
    assert not witness_test([-1, -1, 1, 1], [[(0, 2, 1)]], checks, 5)
    print("Symplectic form and deficient-rank controls passed")


WIT = {
    "0000002": [(3, 3), (5, 4), (17, 1), (18, 5)],
    "0000010": [(4, 1), (5, 5), (7, 5)],
    "0000020": [(4, 3), (6, 4), (9, 4), (13, 2), (14, 4), (26, 5)],
    "0000200": [(3, 4), (11, 5), (12, 6), (14, 6), (15, 3), (25, 6), (29, 1)],
    "0001000": [(1, 6), (3, 4), (8, 6), (12, 1), (14, 6)],
    "0001010": [(1, 6), (3, 6), (8, 5), (9, 5), (14, 4)],
    "0002000": [(1, 2), (5, 1), (7, 2), (9, 3), (11, 3), (18, 1), (19, 1)],
    "0002002": [(2, 3), (5, 5), (7, 5), (8, 5), (12, 6), (18, 3), (19, 3)],
    "0002020": [(0, 1), (7, 1), (8, 3), (9, 3), (10, 6), (11, 4)],
    "0010000": [(0, 1), (11, 4), (12, 1)],
    "0010010": [(2, 4), (3, 6), (12, 3), (13, 1), (14, 3)],
    "0020000": [(0, 3), (2, 4), (10, 1), (21, 6), (25, 6)],
    "0020020": [(4, 6), (5, 4), (11, 2), (12, 6), (13, 3), (17, 1)],
    "0100001": [(0, 6), (8, 3), (13, 1), (15, 2)],
    "0110001": [(1, 2), (3, 5), (4, 6), (6, 3), (7, 1), (10, 6), (13, 5)],
    "0110102": [(0, 4), (2, 1), (4, 1), (6, 6), (8, 6), (9, 3)],
    "0200000": [(9, 3), (12, 4), (17, 5), (19, 4), (22, 6), (24, 2)],
    "1000000": [(0, 2)],
    "1000010": [(2, 5), (8, 1), (14, 3)],
    "1000101": [(1, 2), (5, 4), (7, 6), (9, 1), (11, 1)],
    "1001000": [(1, 6), (5, 6), (6, 3), (7, 6), (12, 3)],
    "1001010": [(2, 2), (5, 4), (6, 1), (9, 4), (10, 2)],
    "1001012": [(0, 1), (2, 6), (3, 2), (4, 3), (8, 4), (9, 4)],
    "1001020": [(0, 6), (3, 5), (4, 6), (7, 3), (8, 4)],
    "2000000": [(6, 4), (7, 3), (10, 3), (15, 2), (16, 2), (25, 1)],
    "2000002": [(9, 2), (10, 5), (11, 6), (18, 1)],
    "2000010": [(3, 6), (4, 6), (8, 6)],
    "2000020": [(5, 5), (11, 4), (12, 2), (18, 5)],
    "2000022": [(0, 4), (3, 2), (9, 2), (10, 5), (13, 5)],
    "2000200": [(0, 5), (10, 1), (11, 2), (14, 1), (15, 6), (16, 3), (18, 4)],
    "2001010": [(0, 6), (3, 1), (6, 4), (8, 3), (9, 5), (10, 1)],
    "2020000": [(1, 5), (3, 6), (4, 4), (15, 4)],
    "2110001": [(0, 5), (1, 3), (3, 3), (4, 5), (8, 2)],
    "00000001": [(0, 1)],
    "00000002": [(13, 3), (17, 5), (21, 1), (24, 4), (33, 2), (34, 2), (51, 6)],
    "00000010": [(1, 5), (4, 1), (11, 5), (13, 5), (21, 4), (22, 5)],
    "00000020": [(9, 4), (15, 4), (16, 5), (22, 6), (24, 3), (28, 5), (43, 5), (50, 4)],
    "00000022": [(0, 5), (2, 3), (5, 6), (13, 1), (16, 4), (20, 6), (21, 5), (27, 6)],
    "00000100": [(1, 4), (2, 1), (25, 2), (27, 1), (29, 6)],
    "00000101": [(6, 6), (7, 2), (13, 3), (22, 3), (24, 6)],
    "00000200": [(3, 4), (4, 3), (18, 6), (20, 5), (21, 5), (30, 3), (31, 2), (45, 5)],
    "00001000": [(4, 5), (8, 6), (10, 6), (17, 4), (24, 5), (27, 6), (29, 3)],
    "00002000": [(2, 2), (4, 3), (7, 3), (12, 3), (25, 1), (28, 5), (32, 2), (34, 1)],
    "00010000": [(5, 6), (6, 1), (7, 2), (8, 4), (18, 6), (27, 5), (28, 3)],
    "00010001": [(0, 3), (1, 3), (4, 4), (6, 5), (11, 3), (21, 1), (22, 4)],
    "00010002": [(2, 2), (3, 6), (4, 6), (8, 1), (13, 3), (17, 5), (19, 6)],
    "00010010": [(1, 1), (3, 2), (8, 5), (9, 6), (10, 3), (11, 2), (20, 4)],
    "00010100": [(2, 4), (3, 2), (4, 6), (8, 2), (16, 1), (17, 2), (18, 3)],
    "00100000": [(4, 4), (8, 1), (14, 4), (19, 2), (21, 2), (23, 1), (24, 5), (32, 3)],
    "00100001": [(1, 6), (4, 5), (10, 3), (12, 2), (19, 5), (21, 2), (22, 5)],
    "00100100": [(1, 6), (9, 5), (11, 6), (12, 1), (13, 6), (14, 5), (15, 5), (17, 2)],
    "00100101": [(0, 4), (5, 5), (6, 2), (12, 5), (13, 4), (16, 4), (20, 4)],
    "01000000": [(2, 3), (3, 5), (8, 6), (19, 4), (27, 3)],
    "01000010": [(0, 2), (7, 6), (9, 6), (10, 1), (24, 2), (25, 3), (29, 3)],
    "01000012": [(0, 1), (2, 5), (7, 3), (10, 3), (13, 2), (14, 4), (15, 3)],
    "01100010": [(4, 4), (7, 1), (8, 3), (10, 5), (11, 1), (16, 6)],
    "02000000": [(1, 5), (19, 2), (22, 2), (27, 1), (38, 2), (40, 3), (50, 4), (53, 6)],
    "02000002": [(1, 2), (10, 2), (11, 2), (13, 5), (21, 6), (29, 2), (35, 6), (36, 3)],
    "10000000": [(0, 1), (13, 2)],
    "10000001": [(6, 3), (25, 6), (26, 1), (28, 4)],
    "10000002": [(0, 5), (9, 2), (11, 6), (12, 2)],
    "10000010": [(1, 6), (12, 1), (19, 1), (21, 6), (23, 1), (27, 6), (31, 2)],
    "10000100": [(0, 6), (1, 6), (9, 2), (10, 2), (12, 3), (15, 4), (17, 3), (26, 4)],
    "10000101": [(2, 1), (7, 1), (8, 6), (16, 2), (22, 3)],
    "10000102": [(0, 1), (1, 1), (9, 5), (10, 4), (11, 4)],
    "10001000": [(2, 1), (6, 3), (7, 6), (9, 6), (13, 6), (18, 4), (21, 5)],
    "10001010": [(2, 1), (5, 6), (7, 3), (8, 5), (10, 6), (16, 1), (17, 2), (18, 2)],
    "10010001": [(0, 6), (7, 6), (8, 5), (9, 2), (14, 5), (15, 1), (16, 6)],
    "10010100": [(2, 3), (3, 6), (5, 6), (6, 5), (10, 5), (11, 1), (13, 3), (14, 5)],
    "20000000": [(0, 5), (12, 4), (21, 5), (30, 4), (33, 4), (46, 6), (51, 5)],
    "20000002": [(12, 3), (13, 5), (19, 3), (31, 5), (42, 3)],
    "20000020": [(6, 2), (7, 6), (12, 6), (19, 2), (22, 6), (28, 6), (35, 3)],
    "20000101": [(5, 6), (6, 1), (7, 5), (12, 4), (16, 2)],
    "20000200": [(0, 2), (4, 2), (6, 3), (10, 3), (22, 5), (24, 6), (31, 3)],
}


def neg(a):
    return tuple(-x for x in a)


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def combine(a, b, t=1, p=7):
    for i, c in b.items():
        k = (a.get(i, 0) + t * c) % p
        if k:
            a[i] = k
        elif i in a:
            del a[i]


def reduce(x, piv):
    z = {}
    for i, (v, j) in piv.items():
        if i in x:
            c = x[i]
            z[j] = c
            combine(x, v, -c)
    return z


def store(x, piv, id):
    if not x:
        return
    i = next(iter(x))
    c = pow(x[i], -1, 7)
    piv[i] = ({k: a * c % 7 for k, a in x.items()}, id)


def generator7(name):
    g = Fold(name)
    r = g.n
    roots = g.positive + [neg(a) for a in g.positive]
    cart = [(0,) * r] * r
    A = roots + cart
    B = [tuple(dot(row, a) for row in g.c) for a in A]
    idx = {a: i for i, a in enumerate(roots)}

    def adj(a):
        im = []
        for i, b in enumerate(A):
            if b == neg(a):
                im.append({len(idx) + j: -k for j, k in enumerate(a) if k})
            elif i >= len(idx):
                im.append({idx[a]: -dot(g.c[i - len(idx)], a)})
            elif add(a, b) in idx:
                im.append({idx[add(a, b)]: g.sign(a, b)})
            else:
                im.append({})
        return im

    if r == 7:
        h = Fold("E8")
        vs = [a for a in h.positive if a[-1] == 1]
        vv = {a: i for i, a in enumerate(vs)}
        U = [tuple(dot(row, a) for row in h.c[:7]) for a in vs]

        def minus(a):
            u = a + (0,)
            return [
                {vv[add(u, b)]: h.sign(u, b)} if add(u, b) in vv else {} for b in vs
            ]

    else:
        U = B

    def action(a):
        f = adj(a)
        k = f if r == 8 else minus(a)

        def prodvec(v):
            w = defaultdict(int)
            for (i, j), b in v.items():
                for t, c in f[i].items():
                    w[t, j] += b * c
                for t, c in k[j].items():
                    w[i, t] += b * c
            return {i: x % 7 for i, x in w.items() if x % 7}

        return prodvec

    wt = g.simple[8 - r]
    pairs = [
        (i, j) for i, b in enumerate(B) for j, c in enumerate(U) if add(b, c) == wt
    ]
    pos = [action(a) for a in g.simple]
    piv = {}
    for pair in pairs:
        v = {pair: 1}
        w = {(i, t): x for i, a in enumerate(pos) for t, x in a(v).items()}
        for i, (z, b) in piv.items():
            if i in w:
                c = w[i]
                combine(w, z, -c)
                combine(v, b, -c)
        if not w:
            break
        i = next(iter(w))
        c = pow(w[i], -1, 7)
        piv[i] = (
            {t: x * c % 7 for t, x in w.items()},
            {t: x * c % 7 for t, x in v.items()},
        )
    assert not w and len(v) > 0 and not any(a(v) for a in pos)
    bases = defaultdict(dict)
    weights = [wt]
    vectors = [v]
    i = next(iter(v))
    c = pow(v[i], -1, 7)
    vectors[0] = {k: x * c % 7 for k, x in v.items()}
    store(v, bases[wt], 0)
    lowers = [action(neg(a)) for a in g.simple]
    for j, v in enumerate(vectors):
        for a, row in zip(lowers, g.c):
            y = a(v)
            if not y:
                continue
            m = sub(weights[j], row)
            q = bases[m]
            reduce(y, q)
            if y:
                store(y, q, len(vectors))
                vectors.append(q[next(iter(y))][0])
                weights.append(m)
    assert len(vectors) == (912 if r == 7 else 3875)

    @lru_cache(None)
    def op(a):
        res = []
        act = action(a)
        for j, v in enumerate(vectors):
            v1 = act(v)
            if not v1:
                continue
            A = reduce(v1, bases[add(weights[j], g.pair[a])])
            assert not v1
            res.append((j, A))
        return res

    return g, weights, op


def sparse_rank(rows):
    # sparse
    basis = {}
    for row in rows:
        while row:
            i = min(row)
            if i not in basis:
                t = pow(row[i], -1, 7)
                basis[i] = {k: v * t % 7 for k, v in row.items()}
                break
            combine(row, basis[i], -row[i])
    return len(basis)


def prime_seven(name):
    g, weights, op = generator7(name)
    n = len(weights)
    a = g.simple[8 - g.n]
    x = solve(g.c, a)
    assert prod(Fraction(sum(b) + dot(a, b), sum(b)) for b in g.positive) == n
    bounds = [int(x[i] / solve(g.c, t)[i]) for i, t in enumerate(g.simple)]
    gaps = []
    for b in product(*(range(q + 1) for q in bounds)):
        if b == a:
            continue
        z = solve(g.c, b)
        if all(t.denominator == 1 and t >= 0 for t in sub(x, z)):
            gaps.append((dot(x, [v + 2 for v in a]) - dot(z, [v + 2 for v in b])) / 2)
    assert sorted(gaps) == ([12] if g.n == 7 else [18, 48])
    count = 0
    tests = 0
    for d, h, t in g.diagrams():
        if t >= 14 or g.rejected(d, h):
            continue
        co = solve(g.c, d)
        assert all(a.denominator == 1 for a in co)
        co = list(map(int, co))
        grades = [dot(z, co) for z in weights]
        checks = profile(grades, 7)
        assert checks is not None
        mat = [{} for _ in range(n)]
        for i, c in WIT["".join(map(str, d))]:
            a = h[2][i]
            for j, A in op(a):
                assert all(grades[r] == grades[j] + 2 for r in A)
                combine(mat[j], A, c)
        for low, power, m in checks:
            rows = []
            for j, w in enumerate(grades):
                if w != low:
                    continue
                v = mat[j].copy()
                for _ in range(power - 1):
                    y = {}
                    for u, c in v.items():
                        combine(y, mat[u], c)
                    v = y
                rows.append(v)
            assert sparse_rank(rows) >= m, (name, d, low, power, m)
            tests += 1
        count += 1
    assert (n, count, tests) == {"E7": (912, 33, 310), "E8": (3875, 41, 556)}[name]
    print(
        name,
        "prime 7 dimension",
        n,
        "graded witnesses",
        count,
        "power rank tests",
        tests,
        flush=True,
    )


# Ordinary cells and possible supports of modular basis vectors.
import sys
from itertools import chain


def cells(graph):
    N = len(graph)
    rev = [[] for _ in graph]
    for x, l in enumerate(graph):
        for y in l:
            rev[y].append(x)
    seen = set()
    order = []
    sys.setrecursionlimit(max(N + 500, 10000))

    def rec(x):
        if x in seen:
            return
        seen.add(x)
        for y in graph[x]:
            rec(y)
        order.append(x)

    for x in range(N):
        rec(x)
    labels = [-1] * N
    cs = []

    def scc(x, c):
        if labels[x] >= 0:
            return
        labels[x] = c
        for y in rev[x]:
            scc(y, c)

    for x in order[::-1]:
        if labels[x] < 0:
            scc(x, len(cs))
            cs.append([])
    for x in range(N):
        cs[labels[x]].append(x)
    down = [{i} for i in range(len(cs))]
    for i in reversed(range(len(cs))):
        for x in cs[i]:
            for y in graph[x]:
                down[i] |= down[labels[y]]
    return labels, cs, down


def cartan(name):
    n = int(name[1])
    if name[0] == "E":
        edges = [(0, 2), (1, 3)] + [(i, i + 1) for i in range(2, n - 1)]
    elif name[0] == "D":
        edges = [(i, i + 1) for i in range(n - 2)] + [(n - 3, n - 1)]
    elif name[0] == "F":
        edges = [(0, 1), (1, 2), (2, 3)]
    else:
        edges = [(i, i + 1) for i in range(n - 1)]
    C = [
        [2 if i == j else -int((i, j) in edges or (j, i) in edges) for j in range(n)]
        for i in range(n)
    ]
    if name[0] == "F":
        C[1][2] = -2
    if name[0] == "B":
        C[n - 2][n - 1] = -2
    return C


def quotient(name, omit):
    C = cartan(name)
    n = len(C)
    I = range(n)
    a = tuple(int(str(i + 1) in omit) for i in I)
    V = [a]
    at = {a: 0}
    words = [()]
    L = []
    D = []
    R = []
    E = []
    by = []
    for x, m in enumerate(V):
        row = []
        for i, c in enumerate(C):
            if m[i] == 0:
                y = x
            else:
                b = tuple(v - m[i] * t for v, t in zip(m, c))
                y = at.get(b)
                if y is None:
                    y = len(V)
                    at[b] = y
                    V.append(b)
                    words.append((i,) + words[x])
            row.append(y)
        L.append(row)
        D.append(sum(1 << i for i, j in enumerate(row) if j <= x))

    def key(w):
        x = 0
        for i in reversed(w):
            x = L[x][i]
        return x

    if min(a) > 0:
        inv = [key(w[::-1]) for w in words]
        R = [[inv[y] for y in L[inv[x]]] for x in range(len(V))]
        E = [D[j] for j in inv]
    else:
        wj = long_word(name, omit)
        for w in words:
            b = [1] * n
            for i in chain(w, wj):
                b = [v - b[i] * t for v, t in zip(b, C[i])]
            E.append(sum(1 << i for i, v in enumerate(b) if v < 0))
    return words, L, R, D, E, key


def biterate(bits):
    while bits:
        x = bits.bit_length() - 1
        yield x
        bits ^= 1 << x


def mus(W, L, R, D, E, extract=None):
    """Compute ordinary leading coefficients for maximal representatives."""
    n = len(L[0])
    N = len(W)
    h = list(map(len, W))
    # store P encoded in big base B. bound value via expression length
    shift = h[-1] + 1
    mask = (1 << shift) - 1
    P = [{0: 1}]
    mu = [{}]
    lower = [1]
    maxds = [sum(1 << x for x, v in enumerate(D) if v & m == m) for m in range(1 << n)]
    if R:
        maxds2 = [
            sum(1 << x for x, v in enumerate(E) if v & m == m) for m in range(1 << n)
        ]
    else:
        maxds2 = None

    def get(y, x):
        while True:
            if y > x:
                return 0
            d = D[x] & ~D[y]
            if d:
                y = L[y][d.bit_length() - 1]
                continue
            if not R:
                break
            d = E[x] & ~E[y]
            if not d:
                break
            y = R[y][d.bit_length() - 1]
        return P[x].get(y, 0)

    # Bruhat bitset via coatoms
    for x in range(1, N):
        i = W[x][0]
        z = L[x][i]
        co = {z: 1}
        for y in mu[z]:
            if h[y] + 1 == h[z] and L[y][i] > y:
                co[L[y][i]] = 1
        b = 1 << x
        for y in co:
            b |= lower[y]
        lower.append(b)
        Q = {x: 1}
        b ^= 1 << x
        b &= maxds[D[x]]
        if R:
            b &= maxds2[E[x]]
        mods = [
            (y, shift * ((h[x] - h[y]) // 2), u)
            for y, u in mu[z].items()
            if L[y][i] <= y
        ]
        for y in biterate(b):
            u = get(L[y][i], z) + (get(y, z) << shift)
            for t, k, m in mods:
                if t >= y and lower[t] >> y & 1:
                    u -= (m * get(y, t)) << k
            assert (
                u > 0
                and u & mask == 1
                and u.bit_length() <= shift * ((h[x] - h[y] + 1) // 2)
            )
            Q[y] = u
            if (h[x] - h[y]) % 2:
                v = u >> (shift * ((h[x] - h[y]) // 2))
                if v:
                    co[y] = v
        P.append(Q)
        mu.append(co)
    if extract is not None:
        for j in extract:
            x = j - 1
            char = {}
            for y in biterate(lower[x]):
                u = get(y, x)
                a = h[x] - h[y]
                while u:
                    if u & mask:
                        char[y, a] = u & mask
                    a -= 2
                    u >>= shift
            extract[j] = char
    return mu


def cell_order(data, mu):
    W, L, R, D, E, key = data
    N = len(W)
    graph = []
    for x in range(N):
        v = [y for y in L[x] if y > x] + [y for y in mu[x] if D[y] & ~D[x]]
        if R:
            v.extend(y for y in R[x] if y > x)
            v.extend(y for y in mu[x] if E[y] & ~E[x])
        graph.append(v)
    return cells(graph)


def envelope(data, mu, exclude=()):
    """One-based exclusions are certified separately, all internal indices zero-based."""
    W, L, R, D, E, key = data
    N = len(W)
    corrs = []
    for x in range(N):
        cand = None
        for l, d in ([(L, D), (R, E)] if R else [(L, D)]):
            for i, z in enumerate(l[x]):
                if z >= x:
                    continue
                c = set()
                for a in corrs[z]:
                    if d[a] >> i & 1:
                        c.add(a)
                    else:
                        c.add(l[a][i])
                        c.update(y for y in mu[a] if d[y] >> i & 1)
                if cand is None:
                    cand = c
                else:
                    cand &= c
                if len(cand) == 1:
                    break
            if cand and len(cand) == 1:
                break
        corrs.append({y for y in (cand or {0}) if not (D[x] & ~D[y] or E[x] & ~E[y])})
        assert x in corrs[x]
        for top, below in exclude:
            if top == x + 1:
                corrs[x].discard(below - 1)
    return corrs


def isolate(data, mu, res):
    W, L, R, D, E, key = data
    labels, cs, down, corrs = res
    n = len(L[0])
    N = len(W)
    initial = []
    for i, c in reversed(list(enumerate(cs))):
        u = down[i]
        # lower cell membership assumed done
        lost = set()
        for x in c:
            if any(y in lost or labels[y] not in u for y in corrs[x] if y != x):
                lost.add(x)
        if not lost:
            continue
        orig = len(lost)
        # perform singleton closure
        eq = []
        for x in c:
            for l, d in ([(L, D), (R, E)] if R else [(L, D)]):
                for s, t in enumerate(l[x]):
                    if t <= x:
                        continue
                    v = {y for y in mu[x] if y in lost and d[y] >> s & 1}
                    if t in lost:
                        v.add(t)
                    if v:
                        eq.append((x, v))
        while True:
            was = len(lost)
            for x, v in eq:
                if x not in lost:
                    v &= lost
                    if len(v) == 1:
                        lost.remove(next(iter(v)))
            for x in list(lost):
                if not any(y in lost or labels[y] not in u for y in corrs[x] if y != x):
                    lost.remove(x)
            if was == len(lost):
                break
        initial.append(orig)
        assert not lost
    return sorted(initial)


def word_digits(string):
    return tuple(int(v) - 1 for v in string)


def simple_action(C, x, i):
    return tuple(a - x[i] * b for a, b in zip(x, C[i]))


def word_action(C, w, b=None):
    if b is None:
        b = (1,) * len(C)
    for i in reversed(w):
        b = simple_action(C, b, i)
    return b


def long_word(name, omit):
    C = cartan(name)
    J = [i for i in range(len(C)) if str(i + 1) not in omit]
    v = (1,) * len(C)
    w = []
    while any(v[i] > 0 for i in J):
        i = next(i for i in J if v[i] > 0)
        w.append(i)
        v = simple_action(C, v, i)
    return tuple(w)


def factored_pair(outer, indices, nodes, reverse, inner, target, invert):
    # Full x and y in a common coset, recompute minimal representative from rho.
    name, omit = outer
    W, _, _, _, _, _ = quotient(name, omit)
    C = cartan(name)
    I = word_digits(nodes)
    K = cartan(inner[0])
    assert [[C[i][j] for j in I] for i in I] == K

    def factor(j):
        w = W[j - 1] + long_word(name, omit)
        v = word_action(C, w[::-1] if reverse else w)
        f = []
        while any(v[i] < 0 for i in I):
            i = next(i for i in I if v[i] < 0)
            f.append(I.index(i))
            v = simple_action(C, v, i)
        return tuple(f), v

    u, m = factor(indices[0])
    v, t = factor(indices[1])
    assert m == t and len(u) > len(v)
    if target:
        X, _, _, _, _, key = quotient(*inner)
        a = u[::-1] if invert else u
        assert key(a) + 1 == target
        z = X[target - 1] + long_word(*inner)
        assert len(a) == len(z) and word_action(K, a) == word_action(K, z)


def cone(name, num, y_size):
    from math import gcd
    from itertools import permutations

    data = quotient(name, "2")
    w = data[0][num - 1]
    C = cartan(name)
    theta = (0, 1, 0, 0, 0, 0)
    assert word_action(C, w, theta) == tuple(C[1]) and len(w) == y_size + 1
    # Multiplication by hyperplane. Quadric middle generators are distinguished.
    if name == "D6":
        levels = [
            [
                (a, b, i)
                for a in (0, 1)
                for b in range(7)
                if a + b == d
                for i in range(1 + (b == 3))
            ]
            for d in range(8)
        ]

        def cover(x, y):
            return (x[0] == y[0] and x[1] + 1 == y[1]) or (
                x[0] + 1 == y[0] and x[1:] == y[1:]
            )

    else:
        levels = [
            [
                a
                for a in product(range(4), repeat=3)
                if a[0] >= a[1] >= a[2] and sum(a) == d
            ]
            for d in range(10)
        ]

        def cover(x, y):
            return all(i <= j for i, j in zip(x, y))

    assert len(levels) == y_size + 1

    def det(M):
        return sum(
            (-1) ** sum(i > j for i, j in combinations(perm, 2))
            * prod(row[i] for row, i in zip(M, perm))
            for perm in permutations(range(len(M)))
        )

    div = []
    for A, B in zip(levels, levels[1:]):
        M = [[int(cover(x, y)) for y in B] for x in A]
        if len(A) > len(B):
            M = list(zip(*M))
        r = len(M)
        g = 0
        for cols in combinations(range(len(M[0])), r):
            g = gcd(g, det([[row[i] for i in cols] for row in M]))
        div.append(g)
    assert div == [1] * (y_size // 2) + [2] + [1] * (y_size // 2), div
    print(name, "cone", num, "maximal minor gcds", div)


def f4_modular(name="F4"):
    """Recover the entire rank-four column list over F_3 using BS forms."""
    d = quotient(name, "1234")
    W, L, R, D, E, k = d
    mu = mus(*d[:5])
    wd = lambda x: "".join(str(i + 1) for i in W[x])
    j = lambda x: k(word_digits(x))

    def get(x, s, l, d, known):
        z = l[x][s]
        c = Counter()
        for a in [z] + ([known[z]] if z in known else []):
            if d[a] >> s & 1:
                c[a] += 2
            else:
                c[l[a][s]] += 1
                c.update({y: m for y, m in mu[a].items() if d[y] >> s & 1})
        assert c[x] == 1
        del c[x]
        return c

    def poss(x, known):
        prod = [
            get(x, i, l, ds, known)
            for l, ds in [(L, D), (R, E)]
            for i, z in enumerate(l[x])
            if x > z
        ]
        if not prod:
            return {}
        a = prod[0]
        for b in prod[1:]:
            a = a & b
        return {y: v for y, v in a.items() if not (D[x] & ~D[y] or E[x] & ~E[y])}

    def field():
        # GF(3^4), x^4=x+1
        v = list(product(range(3), repeat=4))
        a = [[v.index(tuple((i + j) % 3 for i, j in zip(x, y))) for y in v] for x in v]
        m = []
        for x in v:
            row = []
            for y in v:
                ar = [0] * 7
                for i, c in enumerate(x):
                    for j, b in enumerate(y):
                        ar[i + j] += c * b
                for i in range(3):
                    ar[i + 3] += ar[i]
                    ar[i + 4] += ar[i]
                row.append(v.index(tuple(c % 3 for c in ar[3:])))
            m.append(row)
        u = [row.index(1) if i else 0 for i, row in enumerate(m)]
        return a, m, u

    ad, mt, iv = field()

    def roots(C):
        f0 = (1, 3, 9, 27)
        vals = [f0]
        for x in range(1, len(W)):
            s = W[x][-1]
            old = vals[R[x][s]]
            vals.append(
                tuple(ad[z][mt[-C[i][s] % 3][old[s]]] for i, z in enumerate(old))
            )
        assert all(all(v) for v in vals)
        return vals

    V = roots(cartan(name))

    def paths(x, y):
        w = W[x]

        @lru_cache(None)
        def rec(i, z):
            if z > 0 and len(W[z]) > i:
                return []
            if i == 0:
                return [((), 1, 0)]
            s = w[i - 1]
            r = R[z][s]
            a = V[z][s]
            return [
                (vs + (a,), mt[t][a], g + (r < z))
                for t0 in [z, r]
                for vs, t, g in rec(i - 1, t0)
            ]

        ret = rec(len(w), y)
        rec.cache_clear()
        return [(vs, t, g - len(W[y])) for vs, t, g in ret]

    def red(row, pivs):
        for k in pivs:
            if row[k]:
                scale = mt[mt[2][row[k]]]
                row = [ad[a][scale[b]] for a, b in zip(row, pivs[k])]
        for k, n in enumerate(row):
            if n:
                pivs[k] = list(map(mt[iv[n]].__getitem__, row))
                return True
        return False

    def inverse(mat):
        size = len(mat)
        A = [v + [int(i == j) for j in range(size)] for i, v in enumerate(mat)]
        for k in range(size):
            i = next(i for i in range(k, size) if A[i][k])
            A[k], A[i] = A[i], A[k]
            v = A[k] = list(map(mt[iv[A[k][k]]].__getitem__, A[k]))
            for i, r in enumerate(A):
                if i == k or not r[k]:
                    continue
                scale = mt[mt[2][r[k]]]
                A[i] = [ad[a][scale[b]] for a, b in zip(r, v)]
        return [r[size:] for r in A]

    def pairing(x, y):
        ps = paths(x, y)
        n = len(ps)
        hilb = Counter(h for v, t, h in ps)
        ell = len(W[x]) - len(W[y])
        G = list(zip(*(q for q, t, h in ps)))
        ps0 = [[1] * n]
        D0 = [0]
        e = [t for q, t, h in ps]
        assert min(hilb) == 0 and hilb[0] == 1
        piv = {0: [1] * n}
        todo = ps0[:]
        for i in range(1, max(hilb) + 1):
            nxt = []
            for a in todo:
                for b in G:
                    row = [mt[t][z] for t, z in zip(a, b)]
                    if red(row, piv):
                        nxt.append(row)
                        if len(nxt) == hilb[i]:
                            break
                if len(nxt) == hilb[i]:
                    break
            if len(nxt) != hilb[i]:
                print("issue", wd(x), wd(y), hilb, Counter(D0), len(nxt), i)
                raise AssertionError
            todo = nxt
            ps0.extend(nxt)
            D0 += [i] * len(nxt)
        assert Counter(D0) == hilb
        U = list(zip(*inverse(ps0)))
        total = 0
        for i in hilb:
            I = [r for r, j in zip(U, D0) if j == i]
            J = [r for r, j in zip(U, D0) if j == ell - i]
            if not J:
                continue
            pv = {}
            for r in I:
                c = [mt[mt[z][a]] for z, a in zip(r, e)]
                row = []
                for s in J:
                    t = 0
                    for k, b in zip(c, s):
                        t = ad[t][k[b]]
                    row.append(t)
                red(row, pv)
            total += len(pv)
        return total

    known = {}
    ambiguous = pairs = maxsize = 0
    for x in range(1, len(W)):
        a = poss(x, known)
        if a:
            ambiguous += 1
            pairs += len(a)
            bs = {0: 1}
            for i in W[x]:
                b = Counter()
                for u, m in bs.items():
                    if R[u][i] < u:
                        b[u] += 2 * m
                    else:
                        b[R[u][i]] += m
                        for y, t in mu[u].items():
                            if R[y][i] < y:
                                b[y] += m * t
                bs = b

            assert bs[x] == 1 and all(y < x for y in a)
            for z in range(x - 1, -1, -1):
                m = bs[z]
                if z in a:
                    maxsize = max(maxsize, len(paths(x, z)))
                    m = pairing(x, z)
                    gap = bs[z] - m
                    assert gap in [0, 1]
                    if gap:
                        assert x not in known
                        known[x] = z
                assert m >= 0
                if z in known:
                    bs[known[z]] -= m
    print(name, "at 3:", ambiguous, pairs, maxsize, len(known), len(W) - len(known))
    if name == "B4":
        assert not known and len(W) == 384 and (ambiguous, pairs, maxsize) == (7, 7, 35)
        return
    assert maxsize == 260
    assert (ambiguous, pairs, len(known), len(W) - len(known)) == (
        110,
        112,
        72,
        1080,
    )
    # An output fingerprint, for optional comparison of the computed columns.
    import hashlib

    print(
        "F4 index digest",
        hashlib.sha256(repr(sorted(known.items())).encode()).hexdigest(),
    )
    lbl, cs, down = cell_order(d, mu)
    assert all(lbl[x] == lbl[y] and len(cs[lbl[x]]) == 684 for x, y in known.items())
    assert lbl[j("343")] not in down[lbl[j("343234")]]
    for x, y in sorted(known.items()):
        print("F4 correction", wd(x), wd(y))


def finite_full():
    f4_modular("B4")
    f4_modular()
    data = quotient("E6", "123456")
    mu = mus(*data[:5])
    lbl, cs, down = cell_order(data, mu)
    env = envelope(data, mu)
    bad = sum(lbl[y] not in down[lbl[x]] for x, S in enumerate(env) for y in S)
    lost = isolate(data, mu, (lbl, cs, down, env))
    summary = len(lbl), len(cs), sum(map(len, mu)), sum(map(len, env)), bad, lost
    print("E6 order and isolation:", summary, flush=True)
    assert summary == (51840, 17, 846476, 109994, 50, [4, 26, 30]), summary


def finite_spherical():
    cone("E6", 35, 9)
    cone("D6", 29, 7)
    # An entry in position 'target' denotes the entire maximal element.
    factored_pair(("E6", "2"), (34, 8), "13425", False, ("D5", "2"), 19, False)
    factored_pair(("E7", "2"), (239, 100), "123456", False, ("E6", "2"), 34, True)
    factored_pair(("E7", "17"), (1104, 538), "765432", False, ("D6", "2"), 29, False)
    factored_pair(("E8", "1"), (1296, 845), "1234567", False, ("E7", "17"), 1104, True)
    factored_pair(("E8", "2"), (1589, 347), "1234567", True, ("E7", "2"), 49, True)
    assert quotient("E7", "2")[0][48] == quotient("E6", "2")[0][34]
    for name, o, s in [("E7", "7", 56), ("E8", "8", 324)]:
        u = quotient(name, o)
        mu = mus(*u[:5])
        lab, cs, down = cell_order(u, mu)
        env = envelope(u, mu)
        assert sum(map(len, env)) == s
        assert all(lab[y] in down[lab[x]] for x, S in enumerate(env) for y in S)
        if name == "E8":
            for j, w in [
                (191, "765423456787654231435426543176542345678"),
                (232, "24354265431765423456787654231435426543176542345678"),
            ]:
                assert u[-1](word_digits(w)) == j - 1 and len(u[0][j - 1]) == len(w)
        print(name, "omit", o, "left order passed for", len(lab), "columns")
    # Extra indices in the unrefined supports in Section 18, numbered from one.
    extras = {
        ("E6", "2", 34): 8, ("E7", "2", 259): 100, ("E7", "17", 1104): 538,
        ("E8", "1", 1356): 845, ("E8", "2", 2611): 606,
    }
    # Only compute a length-ordered prefix of each of the other quotients.
    for name, o, cut, exclude, tests in [
        ("E6", "2", 35, [(34, 8)], {34: "4562451342"}),
        ("E7", "2", 259, [(239, 100)], {43: "5423143542", 259: "31435465765423143542"}),
        ("E7", "17", 1104, [(1104, 538)], {1104: ""}),
        (
            "E8",
            "1",
            1356,
            [(1296, 845)],
            {
                418: "243154234565423143542765431",
                1356: "24354265437654287654231435426543765428765431",
            },
        ),
        (
            "E8",
            "2",
            2794,
            [(1589, 347)],
            {
                509: "43154234565423143542",
                1221: "4315436547658765423143542",
                2611: "2456542345765423458765423143542",
            },
        ),
        ("E8", "18", 1540, [], {1540: "3425436542765423145678"}),
    ]:
        full = quotient(name, o)
        u = tuple(t[:cut] for t in full[:5]) + (full[5],)
        extract = (
            dict.fromkeys([1, 277, 509, 1221, 2794])
            if (name, o) == ("E8", "2")
            else None
        )
        mu = mus(*u[:5], extract=extract)
        if extract:
            spherical_induction(u, extract)
        raw = envelope(u, mu)
        env = envelope(u, mu, exclude)
        for a, b in exclude:
            assert raw[a - 1] == {a - 1, b - 1}
        for j, w in tests.items():
            if w:
                assert u[-1](word_digits(w)) == j - 1 and len(u[0][j - 1]) == len(w), (
                    j,
                    w,
                )
            expected = {j, extras.get((name, o, j), j)}
            assert {i + 1 for i in raw[j - 1]} == expected, (name, o, j)
            assert env[j - 1] == {j - 1}, (name, o, j, env[j - 1])
        if (name, o) == ("E8", "2"):
            for j, w in [
                (277, "6543176543876542"),
                (2794, "31435465431765423458765423143542"),
            ]:
                assert u[-1](word_digits(w)) == j - 1 and len(u[0][j - 1]) == len(w)
            assert {y + 1 for y in env[2793]} == {1, 277, 1221, 2794}
        print(
            name,
            "omit",
            o,
            "raw",
            {j: sorted(y + 1 for y in raw[j - 1]) for j in tests},
            "refined to singletons",
            flush=True,
        )


def spherical_induction(data, characters):
    W, L = data[:2]
    C = cartan("E8")
    V = [(0, 0, 0, 0, 0, 0, 1, 0)]
    words = [()]
    for j, v in enumerate(V):
        for s in (0, 2, 3, 4, 5, 6, 7):
            y = simple_action(C, v, s)
            if y not in V:
                V.append(y)
                words.append((s,) + words[j])
    assert len(V) == 28 and max(map(len, words)) == 12

    def H(m, s):
        z = Counter()
        for (x, i), a in m.items():
            y = L[x][s]
            if y == x:
                z[x, i - 1] += a
            else:
                z[y, i] += a
                if y < x:
                    z[x, i - 1] += a
                    z[x, i + 1] -= a
        return {k: v for k, v in z.items() if v}

    def plus(z, m, j):
        for (x, i), a in m.items():
            z[x, i + j] += a

    lhs = Counter()
    rhs = Counter()
    for w in words:
        v = characters[509]
        for s in reversed(w):
            v = H(v, s)
        plus(lhs, v, 12 - len(w))
    for j, shifts in [(2794, [0]), (1221, [-1, 1]), (277, [-2, 0, 2]), (1, [-2, 0, 2])]:
        for k in shifts:
            plus(rhs, characters[j], k)
    assert {k: v for k, v in lhs.items() if v} == dict(rhs)
    assert len({x for x, i in characters[2794]}) == 897
    print("E8 spherical induction checked over Z[v,v^-1].")


def rational_eliminate(A, B=None):
    n = len(A)
    det = 1
    M = [list(map(Fraction, r)) + (list(B[i]) if B else []) for i, r in enumerate(A)]
    for i in range(n):
        j = next(j for j in range(i, n) if M[j][i])
        if i != j:
            M[i], M[j] = M[j], M[i]
            det = -det
        q = M[i][i]
        det *= q
        M[i] = [a / q for a in M[i]]
        for j, r in enumerate(M):
            if j != i and r[i]:
                M[j] = [a - r[i] * b for a, b in zip(r, M[i])]
    return det, [r[n:] for r in M]


def c2(v):
    return sum(i * j for i, j in combinations(v, 2))


def tangent(I, all_w):
    return prod(j - i for i in I for j in all_w if j not in I)


def partitions3(r):
    return [a for a in product(range(r + 1), repeat=3) if a[0] >= a[1] >= a[2]]


def pieri(x, y):
    return int(sum(y) == sum(x) + 1 and all(a <= b for a, b in zip(x, y)))


def pieri_control(M):
    # Gcd of maximal minors, even for the rectangular maps.
    if len(M) > len(M[0]):
        M = list(zip(*M))
    g = 0
    for cols in combinations(range(len(M[0])), len(M)):
        try:
            q, _ = rational_eliminate([[r[i] for i in cols] for r in M])
        except StopIteration:
            continue
        assert q.denominator == 1
        g = gcd(g, int(q))
    return g


def final_forms():
    pts = partitions3(3)
    levels = [[x for x in pts if sum(x) == i] for i in range(10)]
    div = [
        pieri_control([[pieri(x, y) for y in B] for x in A])
        for A, B in zip(levels, levels[1:])
    ]
    print("Gr(3,6) determinantal divisors", div)
    assert all(d in (1, 2) for d in div)
    assert sum(min(len(a), len(b)) for a, b in zip(levels, levels[1:])) == 17
    s = 0
    for J in combinations(range(1, 9), 6):
        for I in combinations(J, 3):
            E = prod(sum(K) for K in combinations(J, 3) if K != I)
            s += Fraction(E * sum(J) ** 2, tangent(J, range(1, 9)) * tangent(I, J))
    assert s == 18
    A = (-7, 2, 5)
    Q = (11, 17, 23, 31, 41)
    s = 0
    for U in combinations(Q, 3):
        X = A + U
        nn = prod(sum(I) for I in combinations(X, 3) if len(set(I) & set(A)) <= 1)
        for I in combinations(X, 3):
            if I == A:
                continue
            s += Fraction(
                nn * (c2(I) - c2(A)) ** 2 * sum(U) ** 2,
                tangent(U, Q) * sum(I) * tangent(I, X),
            )

    assert s == 9
    print("E8 unprojected intersection numbers", 18, s)
    g = Fold("E6")
    beta = g.positive[-1]
    I = [a for a in g.positive if a[1] == 1]
    assert g.pair[beta] == (0, 1, 0, 0, 0, 0) and len(I) == 20
    a = I[0]
    b = sub(beta, a)
    assert b in I and a != b
    assert a == g.simple[1]
    E = Fold("E8")
    assert [sum(a[1] == d for a in E.positive) for d in (1, 2)] == [56, 28]
    for root, pos in [(E.simple[1], 2), (beta + (0, 0), 5)]:
        p = tuple(-x for i, x in enumerate(E.pair[root]) if i != 1)
        assert p == tuple(int(i == pos) for i in range(7))
    for n, r, idx in [(5, 2, 19), (6, 3, 35)]:
        w = quotient("D" + str(n), str(r))[0][idx - 1]
        coords = list(range(1, n + 1))
        for i in w:
            if i == n - 1:
                coords[-1], coords[-2] = -coords[-2], -coords[-1]
            else:
                coords[i], coords[i + 1] = coords[i + 1], coords[i]
        assert coords[:r] == list(range(2, r + 1)) + [-r - 1]
        assert len(w) == (r - 1) + 2 * (n - r) - 2 + 1
        print("Orthogonal rank-one image", n, r, idx, len(w), coords[:r])

    for n in (4, 5, 6, 7, 8):
        for i in (n - 1, n):
            d = quotient("D" + str(n), str(i))
            S = envelope(d, mus(*d[:5]))
            assert all(s == {i} for i, s in enumerate(S))
            print("D spin", n, i, len(S))
    factored_pair(("E8", "2"), (2794, 1221), "1234567", False, ("E7", "2"), 57, True)
    factored_pair(("E7", "2"), (57, 6), "765432", False, ("D6", "3"), 35, False)
    d = quotient("E7", "2")
    assert envelope(d, mus(*d[:5]))[56] == {5, 56}
    d = quotient("E8", "2")
    w, L, _, D, E, k = d
    assert max(w[508]) == 5 and len(w[508]) == 20 and D[508] == 189
    assert D[2793] == D[1220] == D[276] == 253 and len(w[276]) == 16
    x = 508
    for j in word_digits("765431876543"):
        y = L[x][j]
        assert y > x
        x = y
    assert x == 2793
    J = set(range(8)) - {1}
    K = J - {6}

    def orbit(y, S):
        v = [y]
        for a in v:
            for j in S:
                if L[a][j] not in v:
                    v.append(L[a][j])
        return set(v)

    co = dict.fromkeys([1, 277, 509, 1221, 2794])
    mus(*(e[:2794] for e in d[:5]), extract=co)

    def lo(i):
        return {j for j, a in co[i]}

    for i in [1, 277, 509, 1221, 2794]:
        check = []
        rem = lo(i)
        while rem:
            x = min(rem)
            b = orbit(x, J if i != 509 else K)
            assert b <= rem
            check.append((x + 1, max(b) + 1, len(b)))
            rem -= b
        if i == 509:
            assert check == [(1, 1, 1), (2, 57, 20), (15, 186, 30), (77, 509, 20)]
        else:
            assert (
                check
                == [(1, 1, 1), (2, 277, 56), (15, 1221, 280), (77, 2794, 560)][
                    : 1 + [1, 277, 1221, 2794].index(i)
                ]
            )
    a = lo(509)
    for i in [1, 277, 1221, 2794]:
        v = orbit(i - 1, J) & a
        assert v == orbit(min(v), K)
        print("K", i, min(v) + 1, len(v))


def central_test(name, omit, data, chars, targets):
    # Central projector on the permutation representation W/W_J.
    W, L = data[:2]
    n = int(name[1])
    g = Fold(name)
    J = [i for i in range(n) if str(i + 1) not in omit]
    H = {}
    reps = []
    orbit = [None] * len(W)
    for x in range(len(W)):
        if orbit[x] is not None:
            continue
        orbit[x] = len(reps)
        reps.append(x)
        todo = [x]
        for y in todo:
            for s in J:
                z = L[y][s]
                if orbit[z] is None:
                    orbit[z] = orbit[x]
                    todo.append(z)
    for a in g.positive:
        if sum(a) == 1:
            H[a] = [row[a.index(1)] for row in L]
        else:
            i = g.pair[a].index(1)
            v = H[g.simple[i]]
            u = H[sub(a, g.simple[i])]
            H[a] = [v[u[x]] for x in v]
    pairs = [(H[a], H[b]) for a in g.positive for b in g.positive if add(a, b) in H]
    r = len(H)
    t = len(pairs)
    assert (r, t) == ((63, 672) if n == 7 else (120, 2240))
    # A base larger than twice the spectral radius of the first operator.
    row = []
    for x in reps:
        z = Counter(orbit[u[x]] for u in H.values())
        for u, v in pairs:
            z[orbit[u[v[x]]]] += 257
        row.append(list(z.items()))
    # The parameter a is in the ordinary Springer normalization.
    eig = {}
    level = {}
    by = defaultdict(list)
    T = group("E", n)
    c1 = T.cl(T.refl[0])
    c2 = T.cl(mult(T.refl[0], T.refl[2]))
    for (dim, b), row0, a in zip(T.rows, T.chi, T.a):
        c, d = row0[c1], row0[c2]
        assert (r * c) % dim == (t * d) % dim == 0
        lam = -r * c // dim + 257 * (t * d // dim)
        eig[dim, b] = lam
        level[dim, b] = a
        by[lam].append(a)
    assert len(eig) == (60 if n == 7 else 112)

    def apply_poly(roots):
        vec = [1] + [0] * (len(row) - 1)
        for q in roots:
            vec = [sum(v * vec[i] for i, v in S) - q * w for S, w in zip(row, vec)]
        return vec

    for idx, d, b in targets:
        lam = eig[d, b]
        a = level[d, b]
        assert len(by[lam]) == 1
        z = apply_poly(sorted(set(by) - {lam}))
        assert z[0] and all(
            sum(v * z[i] for i, v in S) == lam * w for S, w in zip(row, z)
        )
        if (d, b) == (175, 36):
            assert z[0] * len(W) == 175 * prod(lam - k for k in by if k != lam)
            restrict175(data, H, g, [z[i] for i in orbit])
        if idx is None:
            continue
        col = Counter()
        for (x, k), v in chars[idx].items():
            col[x] += v
        assert sum(z[orbit[x]] * v for x, v in col.items())
        roots = sorted(q for q, l in by.items() if min(l) >= a)
        u = apply_poly(roots * 2)
        acc = 0
        for i, mass in col.items():
            y = list(col)
            for j in W[i]:
                y = [L[x][j] for x in y]
            acc += mass * sum(u[orbit[x]] * v for x, v in zip(y, col.values()))
        assert (
            a
            == {
                (7, 43): 22,
                (7, 259): 25,
                (8, 191): 74,
                (8, 232): 91,
                (8, 418): 47,
                (8, 1356): 52,
                (8, 1540): 32,
                (8, 2611): 32,
                (8, 2794): 32,
            }[n, idx]
        )
        print(
            name,
            omit,
            idx,
            d,
            b,
            a,
            "terms",
            len(col),
            "residual zero",
            acc == 0,
            flush=True,
        )
        assert acc == 0


CENTRAL_CASES = [
    ("E7", "7", [(None, 7, 46), (None, 27, 37), (None, 21, 36)]),
    ("E7", "2", [(43, 189, 22), (259, 15, 28)]),
    ("E8", "8", [(191, 35, 74), (232, 8, 91)]),
    ("E8", "1", [(418, 560, 47), (1356, 210, 52), (1356, 50, 56)]),
    ("E8", "18", [(1540, 1400, 32)]),
    ("E8", "2", [(2611, 1050, 34), (2794, 175, 36)]),
]


def ordinary_actions():
    for n, o, m in CENTRAL_CASES:
        u = quotient(n, o)
        x = {i: None for i, d, b in m if i}
        if x:
            mus(*(v[: max(x)] for v in u[:5]), extract=x)
        central_test(n, o, u, x, m)


def restrict175(data, H, g, vec):
    # Sign projectors and a Young symmetrizer on the integral column.
    # Use values mod a prime only to prove nonvanishing of minors.
    q = 1000003
    W, L = data[:2]
    n = len(W)
    simple = [H[g.positive[-1]]] + [H[a] for a in g.simple]

    def act(v, i):
        return [v[k] for k in simple[i]]

    def diff(u, v):
        return [(x - y) % q for x, y in zip(u, v)]

    def sym(v, i):
        return [(x + y) % q for x, y in zip(v, act(v, i))]

    def alt3(v, i, j):
        a = diff(v, act(v, i))
        b = act(a, j)
        return [(x - y + z) % q for x, y, z in zip(a, b, act(b, i))]

    def alt2(v, i):
        return diff(v, act(v, i))

    rng = Random(789)
    coords = rng.sample(range(n), 200)

    def translate(i):
        v = [x % q for x in vec]
        for j in W[i][::-1]:
            v = act(v, j + 1)
        return v

    v = translate(12869)
    # E6 + A2
    t = alt3(v, 8, 0)
    a = diff(act(t, 1), act(t, 3))
    batch = [a]
    rows = []
    for x in batch:
        z = [x[j] for j in coords]
        if rank(rows + [z], q) == len(rows):
            continue
        rows.append(z)
        if len(rows) == 10:
            break
        for i in range(1, 7):
            batch.append(act(x, i))
    assert len(rows) == 10
    v = translate(5179)
    # A5 + A2 + A1. Alternating projector on the two small factors,
    # followed by the column antisymmetrizer and the row symmetrizer.
    u = alt2(alt3(v, 1, 3), 2)
    # Shuffle rows 12/34/56 into columns 135/246 by sorting 135246.
    # Reflection indices 1..5 in S6 translate to 5,6,7,8,0.
    for i in [6, 8, 7]:
        u = act(u, i)
    u = alt3(alt3(u, 5, 6), 8, 0)
    for i in [7, 8, 6]:
        u = act(u, i)
    for i in [5, 7, 0]:
        u = sym(u, i)
    assert any(u)
    print("E8: both exceptional restriction tests for the 175 passed.")


def xorprod(a, b, op):
    u = set()
    for i in a:
        for j in b:
            for k in op(i, j):
                u.symmetric_difference_update({k})
    return u


def f4_product():
    s = Fold("F4")
    roots = s.positive + list(map(neg, s.positive))
    sigma = (5, 1, 4, 3, 2, 0)
    grp = [[1], [3], [2, 4], [0, 5]]

    def swap(a):
        if isinstance(a, int):
            return sigma[a]
        return tuple(a[i] for i in sigma)

    def wt(a):
        if isinstance(a, int):
            return (0,) * 4
        return tuple(sum(dot(a, s.c[i]) for i in v) for v in grp)

    B = roots + list(range(6))
    U = [a for a in B if swap(a) != a and a > swap(a)]

    def ract(a, j):
        if isinstance(a, int):
            return {(0, a), (1, s.simple[j])} if s.c[j][a] % 2 else {(0, a)}
        if a == neg(s.simple[j]):
            return {(0, a), (1, j), (2, s.simple[j])}
        if dot(a, s.c[j]) == -1:
            return {(0, a), (1, add(a, s.simple[j]))}
        return {(0, a)}

    def act(a, g, quot):
        v = {(0, a)}
        for j in g:
            v = xorprod(v, [j], lambda z, j: ((z[0] + i, y) for i, y in ract(z[1], j)))
        if quot:
            return xorprod(
                v,
                [0],
                lambda z, _: (
                    [(z[0], max(z[1], swap(z[1])))] if z[1] != swap(z[1]) else []
                ),
            )
        return v

    def bb(a, b):
        return (
            s.c[a][b] % 2 if isinstance(a, int) and isinstance(b, int) else int(a == b)
        )

    def pair(a, b):
        return bb(a[0], b[0]) * (bb(a[1], b[1]) ^ bb(a[1], swap(b[1])))

    def action(p):
        a, b = p
        return {
            (k, h, i, j)
            for k, g in enumerate(grp)
            for h, i, j in xorprod(
                act(a, g, False),
                act(b, g, True),
                lambda x, y: [(x[0] + y[0], x[1], y[1])],
            )
            if h
        }

    v = {
        (tuple(map(int, a)), tuple(map(int, b)))
        for a, b in [
            ("122321", "101110"),
            ("112321", "111110"),
            ("112221", "111210"),
            ("011221", "112211"),
            ("111221", "112210"),
        ]
    }
    assert len(B) == 78 and len(U) == 26
    assert all(a in B and b in U and add(wt(a), wt(b)) == (0, 0, 1, 0) for a, b in v)
    assert sum(pair(x, y) for x in v for y in v) % 2 == 1
    assert not xorprod(v, [0], lambda z, _: action(z))
    assert sum(add(wt(a), wt(b)) == (1, 0, 0, 1) for a in B for b in U) == 1
    C = cartan("F4")
    h = tuple(map(int, solve(C, [0, 1, 0, 0])))

    def trace(basis):
        counts = Counter(dot(h, wt(a)) % 4 for a in basis)
        assert counts[1] == counts[3]
        return counts[0] - counts[2]

    assert (trace(B), trace(U)) == (2, 2)
    print("F4 at 2: split highest-weight witness and tensor trace 4 passed.")


def fsetup():
    G = Fold("F4")

    def perm(b):
        return (b[1], b[3], b[2], b[0])

    roots = [perm(a) for a in G.reps]
    lc = (1, 1, 2, 2)
    coroots = [
        tuple(v * len(G.reps[a]) // b for v, b in zip(perm(a), lc)) for a in G.reps
    ]
    C = [[2, -1, 0, 0], [-1, 2, -2, 0], [0, -1, 2, -1], [0, 0, -1, 2]]
    assert all(
        (c[0] + c[1]) % 2 == 0 for c, u in zip(coroots, G.reps) if len(G.reps[u]) == 2
    )

    def reflect(x, i, p=1):
        a, b, c, d = x
        if i == 0:
            return a, b, c, p - 2 * a - 4 * b - 3 * c - d
        if i == 1:
            return -a, b + a, c, d
        if i == 2:
            return a + b, -b, c + 2 * b, d
        if i == 3:
            return a, b + c, -c, d + c
        return a, b, c + d, -d

    @lru_cache(None)
    def tor(h):
        inv = solve(C, h)
        assert all(x.denominator == 1 for x in inv)
        inv = tuple(map(int, inv))
        fixed = [v for u, v in zip(roots, coroots) if not dot(u, h)]
        from math import prod

        w = {inv: (1, fixed)}
        todo = [inv]
        for x in todo:
            s, u = w[x]
            for i, row in enumerate(C):
                a = list(x)
                a[i] -= dot(row, x)
                a = tuple(a)
                if a not in w:
                    v = []
                    for y in u:
                        b = list(y)
                        b[i] -= dot(row, y)
                        v.append(tuple(b))
                    w[a] = (-s, v)
                    todo.append(a)

        def tra(b):
            f = [0] * 4
            for a, (s, u) in w.items():
                f[dot(b, a) % 4] += s * prod(dot(b, y) for y in u)
            return f[0] - f[2], f[1] - f[3]

        return tra

    rho = (1, 1, 1, 1)

    @lru_cache(None)
    def tests(b):
        if min(b) <= 0:
            return (0, 0, 0)
        res = []
        for h in [(1, 0, 0, 0), (0, 0, 0, 1), (0, 1, 0, 0)]:
            tr = tor(h)
            den = tr(rho)
            num = tr(b)
            a = den.index(next(x for x in den if x))
            assert num[1 - a] == 0 and num[a] % den[a] == 0
            res.append(num[a] // den[a])
        return tuple(res)

    def move(w, b, p=2):
        for i in w[::-1]:
            b = reflect(b, i, p)
        return b

    return reflect, coroots, tests, move


def f4_affine():
    lim = 81
    reflect, coroots, tests, move = fsetup()
    axis = [(0, 0, 0, 0)]
    at = {axis[0]: 0}
    W = [()]
    L = []
    for x, b in enumerate(axis):
        if len(W[x]) > lim:
            break
        t = []
        for i in range(5):
            u = reflect(b, i)
            y = at.get(u)
            if y is None:
                y = at[u] = len(axis)
                axis.append(u)
                W.append(W[x] + (i,))
            t.append(y)
        L.append(t)

    shift = lim + 3
    mask = (1 << shift) - 1
    basis = [{0: 1}]
    mu = [{}]
    D = [sum(1 << i for i, a in enumerate(row) if a < x) for x, row in enumerate(L)]
    for x in range(1, len(L)):
        if len(W[x]) > 63:
            break
        i = W[x][-1]
        z = L[x][i]
        v = defaultdict(int)
        for t, q in basis[z].items():
            y = L[t][i]
            if t == y:
                continue
            v[y] += q
            if y > t:
                v[t] += q << shift
            else:
                v[t] += q >> shift
        for t, m in mu[z].items():
            if L[t][i] < t:
                for y, q in basis[t].items():
                    v[y] -= q * m
        q = {k: a for k, a in v.items() if a}
        assert q[x] == 1 and all(k == x or a > 0 and not a & mask for k, a in q.items())
        mu.append({k: a >> shift & mask for k, a in q.items() if a >> shift & mask})
        basis.append(q)

    def key(b):
        d = tuple(t * 100 + 1 for t in b)
        w = []
        while min(d) < 0 or dot(d, (2, 4, 3, 2)) > 200:
            i = 1 + d.index(min(d)) if min(d) < 0 else 0
            d = reflect(d, i, 200)
            w.append(i)
        x = 0
        for i in w:
            x = L[x][i]
        assert len(w) == len(W[x]) == sum(dot(b, c) // 2 for c in coroots)
        return x

    b = (1, 1, 2, 1)
    x = key(b)
    a = move(W[x][::-1], b)
    assert len(W[x]) == 63 and a == (0, 0, 0, 1)
    m = sum(1 << i for i in range(5) if reflect(a, i, 2) == a)
    assert m == 15 and D[x] & m == m
    out = Counter()
    for j, u in basis[x].items():
        if D[j] & m == m:
            out[move(W[j], a)] += u % mask
    assert out == Counter([b, (1, 1, 1, 1), (1, 1, 1, 2)])
    assert {v: tests(v)[2] for v in out} == {b: 1, (1, 1, 1, 1): 1, (1, 1, 1, 2): 2}
    print("F4 at 2: leading KL character", dict(out), "mixed trace 4.")
    x = key((2, 1, 1, 2))
    assert len(W[x]) == 67
    for i in [4, 3, 2, 1, 3, 2, 3, 4, 3, 2, 1, 3, 2, -4, 0]:
        y = L[x][abs(i)]
        if i >= 0:
            assert len(W[y]) == len(W[x]) + 1
        else:
            assert len(W[y]) + 1 == len(W[x])
            assert D[x] & 24 == 16 and D[y] & 24 == 8
        x = y
    assert x == key((2, 2, 1, 1)) and len(W[x]) == 80
    for c in coroots:
        if all(x % 2 == 0 for x in c[:2]):
            assert dot((1, 1, 2, 2), c) % 2 == 0
    print("F4 at 2: 15-step right preorder path passed.")


def levi_diagrams(g, p, allow_D=False):
    n = len(g.groups)
    A = [g.pair[tuple(int(i == j) for i in range(n))] for j in range(n)]
    # A has rows coroots, columns roots.
    result = defaultdict(set)
    for m in range(1, 1 << n):
        I = [i for i in range(n) if m >> i & 1]
        J = set(I)
        labels = [2] * n
        parts = []
        while J:
            c = [J.pop()]
            for i in c:
                for j in sorted(J):
                    if A[i][j]:
                        c.append(j)
                        J.remove(j)
            if any(A[i][j] < -1 for i in c for j in c):
                break
            deg = {i: sum(A[i][j] == -1 for j in c) for i in c}
            if max(deg.values()) <= 2 and len(c) < p:
                parts.append(len(c))
            elif allow_D and len(c) == 4 and max(deg.values()) == 3:
                labels[next(i for i in c if deg[i] == 3)] = 0
                parts.append(-4)
            else:
                break
        else:
            h = solve([[A[j][i] for j in I] for i in I], [labels[i] for i in I])
            assert all(a.denominator == 1 for a in h)
            d = tuple(int(dot(h, [A[j][i] for j in I])) for i in range(n))
            while min(d) < 0:
                d = simple_action(A, d, d.index(min(d)))
            assert max(dot(a, d) for a in g.reps) < 2 * p, (n, p, d)
            result[tuple(sorted(parts))].add(d)
    return result


def levi_checks():
    for name, p, num in [
        ("F4", 3, 7),
        ("E6", 3, 8),
        ("E7", 3, 11),
        ("E8", 3, 11),
        ("E8", 5, 26),
        ("E7", 2, 5),
        ("E8", 2, 4),
    ]:
        g = Fold(name)
        shapes = levi_diagrams(g, p, p == 5)
        diagrams = set.union(*shapes.values())
        assert len(diagrams) == num, (name, p, shapes)
        if name in ("E7", "E8") and p < 5:
            candidates = {
                d for d, h, t in g.diagrams() if t < 2 * p and not g.rejected(d, h)
            }
            assert diagrams == candidates
            assert sum(map(len, shapes.values())) == num
            assert all(
                len(v) == 1 or (name, k, len(v)) == ("E7", (1, 1, 1), 2)
                for k, v in shapes.items()
            )
        print(
            name,
            p,
            "Levi diagrams",
            len(diagrams),
            "max height",
            max(dot(a, d) for a in g.reps for d in diagrams),
        )


# Conjugacy-class seed words (Chevie.jl). Each is tested below.
EWORDS = {
    6: """
- 343243543245 14 131431245431243565432456 13 1356 343245 1436 1432 123154654234 3425 12342346542345 1325 13432456 146235 1 146 1343243543245 143 132 13256 14635 13425 14326 1425423
""",
    7: """
- 767567456724567345672456345243 545245345243 75 7523 76 656456243456245313452431 7642 545243 7562 75452453452431 7675645245345243 7563 7654 76545245345243 5423 123154654234 7641 7675645243 12342346542345 752641 765431 752341 34234765 65452431 765423 756231 75452431 641532 764231 000000000 7 752 7545245345243 753 4235423465423457654234560 000 34235423465423450 542654234765423143500 6545245345243 756 7545243 75623 765452453452431 764 75231 7656456243456245313452431 75423 76421 75264 75364 420 65423 42542365420 0 75641 3423465 75631 65420 2423542765431
""",
    8: """
- 000000000000000 234234542345 16 234234542345654234567654234567 23142314542345654234576548760000 2357 67 123456712345671234567123456712345671234567123456712345670 0000000000 00000 123431542345654231435465 314315423143546576000 2478 001314234542345654234567654876 242345 1234561234561234561234561231431765423143542654876500 2342346576542345 3768 12342345423457 123456000 143768 3546 2342345423456542345676540 000000 000 23423454234587 5423 231423154316542314354265476500 1457 23423454234567 234500 342354231456 4354234565423456765423456787654231435426543178 23423454231456 254387 231578 2546542347 5465423765423876542314 142657 254687 34235436540 235468 24234567 343542365423143542654376540 31425426 234234540 13423143546500 2343540 126578 235476 43540 34234578 131454365423143542765423143542654376540 1234231435423456540 123142542346540 142365 12314231435436540 123576 12342548 340 318765 2423542346542376540 00 0 3 123456712345671234567123456712345671234567123456712345671234567 168 2342345423457 143 2342345423456542345676542345678 2342345423456 3542348 242345423143565423456765423143567 234542345768765423456 12548 142 2342345423456542345676542314567 3143154231456542314354268 123423542314654234567 23158 54237 31658 23423145426542314354657 1231423542314354654234567 1234265423458 25476 234234542314568 23154 234234542345768 23565423476542314 1436587 12546 123423465423457 234234542314587 4254231 42376 23423457654234568 142542378 6542378 1423658 42543165765 1246587 314254267 315423468 2654317 1423687 254234768 4231578 43542345687 2316587 2423165423457
""",
}
from math import factorial


def cycles(g):
    v = bytearray(len(g))
    out = []
    for j, x in enumerate(v):
        if x:
            continue
        i = j
        m = 0
        while not v[i]:
            m += 1
            v[i] = 1
            i = g[i]
        out.append(m)
    return tuple(sorted(out))


def rdata(c):
    n = len(c)
    start = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    pos = start[:]
    for a in pos:
        for i in range(n):
            if dot(c[i], a) == -1:
                b = add(a, start[i])
                if b not in pos:
                    pos.append(b)
    rr = pos + list(map(neg, pos))
    r = {t: i for i, t in enumerate(rr)}
    mat = [tuple(dot(a, v) for v in c) for a in rr]
    refl = [
        bytes(r[tuple(x - dot(b, mat[i]) * y for x, y in zip(b, a))] for b in rr)
        for i, a in enumerate(pos)
    ]
    return rr, refl


def pword(gen, w):
    a = bytes(range(len(gen[0])))
    for i in w:
        a = bytes(map(a.__getitem__, gen[i]))
    return a


def mult(x, y):
    return bytes(map(x.__getitem__, y))


def etab(n):
    c = cartan("E" + str(n))
    roots, refl = rdata(c)
    N = len(refl)
    words = [
        tuple(
            int(i) - 1
            for i in q.replace("-", "").replace(
                "0", {6: "", 7: "7654321", 8: "12345678"}[n]
            )
        )
        for q in EWORDS[n].split()
    ]
    rps = [pword(refl, w) for w in words]
    negid = bytes(range(N, N * 2)) + bytes(range(N))

    def key(x):
        return (cycles(x), cycles(mult(x, negid))) if n == 7 else cycles(x)

    idx = {key(x): j for j, x in enumerate(rps)}
    assert len(idx) == len(rps) == {6: 25, 7: 60, 8: 112}[n]

    def cl(x):
        return idx[key(x)]

    R = [Counter(cl(mult(g, r)) for r in refl) for g in rps]

    def sizes():
        sz = {0: 1}
        q = [0]
        for i in q:
            for j, t in R[i].items():
                if j not in sz:
                    sz[j] = sz[i] * t // R[j][i]
                    q.append(j)
                assert sz[i] * t == sz[j] * R[j][i]
        return [sz[i] for i in range(len(rps))]

    sz = sizes()
    order = sum(sz)
    assert order == {6: 51840, 7: 2903040, 8: 696729600}[n]

    # exterior powers of reflection representation via Newton
    def lam(g):
        z = rps[0]
        tr = []
        for _ in range(n):
            z = mult(g, z)
            tr.append(sum(roots[z[i]][i] for i in range(n)))
        v = [1]
        for i in range(1, n + 1):
            v.append(
                sum((-1) ** j * t * u for j, (t, u) in enumerate(zip(tr, reversed(v))))
                // i
            )
        return v

    lams = list(zip(*(lam(g) for g in rps)))

    def ip(a, b):
        u = sum(x * y * h for x, y, h in zip(a, b, sz))
        assert not u % order
        return u // order

    def reflect(a):
        return tuple(sum(v * a[j] for j, v in r.items()) for r in R)

    def tensor(a, b):
        return tuple(x * y for x, y in zip(a, b))

    def minus(a, b, t):
        return tuple(x - t * y for x, y in zip(a, b))

    def norm(v):
        d = gcd(*v)
        if not d:
            return None
        if v[0] < 0:
            d = -d
        return tuple(x // d for x in v)

    # split by R via Lagrange on integer spectrum
    spectrum = [x for x in range(-N, N + 1)]
    e = [[int(j == 0) for j in range(len(R))]]

    ve = e[0]
    for t in spectrum:
        ve = norm(minus(reflect(ve), ve, t)) if ve else None
    assert not ve

    def factor(spec, v, den=0):
        if not v:
            return
        if len(spec) == 1:
            assert reflect(v) == tuple(x * spec[0] for x in v)
            if den:
                assert all(t % den[spec[0]] == 0 for t in v)
                v = tuple(t // den[spec[0]] for t in v)
            yield spec[0], v
            return
        a, b = spec[: len(spec) // 2], spec[len(spec) // 2 :]
        for group, other in ((a, b), (b, a)):
            u = v
            for d in other:
                u = minus(reflect(u), u, d)
                if not den:
                    u = norm(u)
                if u and not any(u):
                    u = None
                if not u:
                    break
            yield from factor(group, u, den)

    spec = [t for t, u in factor(spectrum, e[0])]
    known = []
    spaces = defaultdict(list)
    pool = [tuple(u) for u in lams] + [
        tuple(sum(int(i == j) for i, j in enumerate(g)) for g in rps)
    ]
    den = {t: prod(t - a for a in spec if a != t) for t in spec}

    def test(v):
        for t, b in factor(spec, v, den):
            for row in spaces[t]:
                a = ip(row, b)
                if a:
                    b = minus(b, row, a)
            if not b[0]:
                continue
            if b[0] < 0:
                b = tuple(-x for x in b)
            val = sum(x * x * w for x, w in zip(b, sz))
            if val == order:
                known.append(b)
                spaces[t].append(b)

    for g in pool:
        test(g)
    for i, f in enumerate(known):
        for g in known[: min(i + 1, 11)]:
            if len(known) == len(R):
                break
            test(tensor(f, g))
    assert len(known) == len(R)
    # b degrees by symmetric powers
    sym = [lams[0]]
    b = {}
    for i in range(N + 1):
        if i:
            sym.append(
                tuple(
                    sum(
                        (-1) ** (j - 1) * lams[j][k] * sym[-j][k]
                        for j in range(1, min(n, i) + 1)
                    )
                    for k in range(len(R))
                )
            )
        for row in known:
            if row not in b and ip(row, sym[-1]):
                b[row] = i
    data = {(f[0], b[f]): f for f in known}
    assert len(data) == len(R)
    return words, sz, data, roots, refl, idx


@lru_cache(None)
def parts(n):
    return (
        [()]
        if not n
        else [
            (i,) + t
            for i in range(1, n + 1)
            for t in parts(n - i)
            if not t or i >= t[0]
        ]
    )


def zpart(x):
    return prod(a**i * factorial(i) for a, i in Counter(x).items())


@lru_cache(None)
def sch(p, q):
    # Murnaghan--Nakayama via beta numbers
    if not q:
        return int(not p)
    l = len(p)
    nums = tuple(a + l - 1 - i for i, a in enumerate(p))
    ans = 0
    for i, d in enumerate(nums):
        t = d - q[0]
        if t < 0 or t in nums:
            continue
        v = sorted(nums[:i] + (t,) + nums[i + 1 :], reverse=True)
        nxt = tuple(a - l + 1 + j for j, a in enumerate(v) if a > l - 1 - j)
        ans += (-1) ** (v.index(t) - i) * sch(nxt, q[1:])
    return ans


def npart(p):
    return sum(i * a for i, a in enumerate(p))


def dchart(n):
    items = [(a, b) for m in range(n + 1) for a in parts(m) for b in parts(n - m)]
    classes = [
        (a, b, s)
        for a, b in items
        if not len(b) % 2
        for s in ([1, -1] if not b and all(t % 2 == 0 for t in a) else [0])
    ]
    rows = [
        (a, b, s)
        for a, b in items
        if (sum(a), a) >= (sum(b), b)
        for s in ([1, -1] if a == b else [0])
    ]
    size = []
    chi = [[] for _ in rows]
    for x, y, s in classes:
        m = len(x + y)
        size.append(
            (1 << n)
            * factorial(n)
            // ((1 << m) * zpart(x) * zpart(y) * (2 if s else 1))
        )
        C = defaultdict(Counter)
        for u in product([0, 1], repeat=m):
            a = tuple(sorted([t for i, t in zip(u, x + y) if not i], reverse=True))
            b = tuple(sorted([t for i, t in zip(u, x + y) if i], reverse=True))
            C[sum(a)][a, b] += (-1) ** sum(u[len(x) :])
        for t, (a, b, e) in enumerate(rows):
            l = sum(v * sch(a, d) * sch(b, f) for (d, f), v in C[sum(a)].items())
            if e:
                if s:
                    l += s * e * (1 << m) * sch(a, tuple(i // 2 for i in x))
                assert not l % 2
                l //= 2
            chi[t].append(l)
    return (
        classes,
        rows,
        size,
        list(map(tuple, chi)),
        [2 * (npart(a) + npart(b)) + sum(b) for a, b, s in rows],
    )


def cycles_signed(g):
    seen = set()
    pos = []
    negc = []
    flip = 1
    for i in range(1, len(g) + 1):
        if i in seen:
            continue
        x = i
        t = 0
        while abs(x) not in seen:
            if x < 0:
                flip *= -1
            seen.add(abs(x))
            x = g[abs(x) - 1] * (1 if x > 0 else -1)
            t += 1
        (pos if x > 0 else negc).append(t)
    return (
        tuple(sorted(pos, reverse=True)),
        tuple(sorted(negc, reverse=True)),
        flip if not negc and all(t % 2 == 0 for t in pos) else 0,
    )


def signed_rep(n, kind, q):
    a, b, flip = q if kind == "D" else (q, (), 0)
    r = 1
    g = []
    for negcyc, tail in enumerate([a, b]):
        for k in tail:
            g += list(range(r + 1, r + k)) + [(-1) ** negcyc * r]
            r += k
    if flip == -1:
        g = [v * (-1) ** ((abs(v) == 1) + (i == 0)) for i, v in enumerate(g)]
    assert cycles_signed(g) == (a, b, flip) if kind == "D" else cycles_signed(g)[0] == q
    w = []
    while True:
        j = next(
            (
                i
                for i in range(len(g) - 1)
                if g[i] % (2 * n + 1) > g[i + 1] % (2 * n + 1)
            ),
            None,
        )
        if j is not None:
            w.append(j)
            g[j], g[j + 1] = g[j + 1], g[j]
        elif kind == "D" and g[-2] % (2 * n + 1) > (-g[-1]) % (2 * n + 1):
            w.append(n - 1)
            g[-2], g[-1] = -g[-1], -g[-2]
        else:
            break
    assert g == list(range(1, len(g) + 1))
    return tuple(reversed(w))


class WeylTable:
    def __init__(self, k, n):
        self.k = k
        self.n = n
        self.c = cartan(k + str(n))
        self.name = k + str(n)
        if k == "E":
            self.words, self.sz, data, self.rr, self.refl, self.idx = etab(n)
            self.rows = list(data)
            self.chi = list(data.values())
            self.b = [b for d, b in self.rows]
        else:
            self.rr, self.refl = rdata(self.c)
            if k == "A":
                q = self.rows = parts(n + 1)
                self.sz = [factorial(n + 1) // zpart(x) for x in q]
                self.chi = [tuple(sch(x, y) for y in q) for x in q]
                self.b = [npart(x) for x in q]
            else:
                q, self.rows, self.sz, self.chi, self.b = dchart(n)
            self.words = [signed_rep(n, k, v) for v in q]
            self.idx = {t: i for i, t in enumerate(q)}

            # orthogonal coordinates of roots
            def rt(a):
                v = [0] * (n + (k == "A"))
                for j, b in enumerate(a):
                    if k == "D" and j == n - 1:
                        v[n - 2] += b
                        v[n - 1] += b
                    else:
                        v[j] += b
                        v[j + 1] -= b
                return v

            self.eucl = [rt(a) for a in self.rr]
            if k == "A":
                self.ar = [v.index(1) + 1 for v in self.eucl]
                self.ar2 = [v.index(-1) + 1 for v in self.eucl]
            else:
                vv = [(i + 1) * e for i, e in enumerate(range(n))]
                self.dr = []
                for i in range(n):
                    j = (i + 1) % n
                    self.dr.append(
                        tuple(
                            self.eucl.index(
                                [int(t == i) + s * int(t == j) for t in range(n)]
                            )
                            for s in [1, -1]
                        )
                    )
        self.N = len(self.refl)
        self.h = sum(self.sz)
        self.idx1 = next(i for i, w in enumerate(self.words) if not w)
        self.dim = [r[self.idx1] for r in self.chi]
        self.nd = list(range(len(self.chi)))
        assert len(self.chi) == len(self.words) == len(self.sz)
        assert all(self.cl(pword(self.refl, w)) == i for i, w in enumerate(self.words))
        weighted = [[a * b for a, b in zip(t, self.sz)] for t in self.chi]
        for i, r in enumerate(weighted):
            for j, t in enumerate(self.chi[: i + 1]):
                assert dot(t, r) == self.h * (j == i)
        if k == "A":
            self.a = self.b
            self.sp = self.nd
            self.triv = self.nd
        else:
            self.families()

    def cl(self, p):
        if self.k == "E":
            u = cycles(p)
            if self.n == 7:
                u = (u, cycles(p[self.N :] + p[: self.N]))
            return self.idx[u]
        if self.k == "A":
            v = [self.ar[p[i]] for i in range(self.n)] + [self.ar2[p[self.n - 1]]]
            return self.idx[cycles_signed(v)[0]]
        g = []
        for i, j in self.dr:
            a, b = self.eucl[p[i]], self.eucl[p[j]]
            g.append(next((k + 1) * v for k, v in enumerate(a) if v and v == b[k]))
        return self.idx[cycles_signed(g)]

    def families(self):
        n = self.n
        sgn = [(-1) ** len(w) for w in self.words]
        dual = [self.chi.index(tuple(a * b for a, b in zip(t, sgn))) for t in self.chi]
        ac = [0] * len(dual)
        sub = []
        for i in range(n):
            S = Sub(self, tuple(j for j in range(n) if i != j))
            M = S.branch()
            sub.append((S, M))
            for l, v in enumerate(M):
                for k, t in enumerate(v):
                    if t:
                        ac[k] = max(ac[k], S.a[l])
        s = self.cl(self.refl[0])
        assert all(self.N * f[s] % self.dim[k] == 0 for k, f in enumerate(self.chi))
        self.a = [
            max(ac[k], ac[dual[k]] - self.N * f[s] // self.dim[k])
            for k, f in enumerate(self.chi)
        ]
        eq = [{i} for i in self.nd]
        for S, M in sub:
            parts = defaultdict(set)
            for l, v in enumerate(M):
                parts[S.sp[l]].update(
                    i for i, x in enumerate(v) if x and self.a[i] == S.a[l]
                )
            for g in parts.values():
                for i in g:
                    eq[i].update(g)
                    eq[dual[i]].update(dual[j] for j in g)
        # transitive closure
        for i in self.nd:
            for j in self.nd:
                if i in eq[j]:
                    eq[j].update(eq[i])
        self.sp = []
        for i, g in enumerate(eq):
            a = [j for j in g if self.a[j] == self.b[j]]
            assert len(a) == 1, (self.name, i, g, a)
            self.sp.append(a[0])
        tr = set(self.sp)
        for i, u in enumerate(self.rr[self.N - 1]):
            if u == 1:
                continue
            S = Sub(self, tuple(j for j in range(n + 1) if i != j))
            M = S.branch()
            for l in set(S.sp):
                v = M[l]
                X = [i for i, m in enumerate(v) if m and S.b[l] == self.b[i]]
                assert len(X) == 1
                tr.update(X)
        self.triv = sorted(tr)
        print(self.name, "families", len(set(self.sp)), "Springer", len(tr), flush=True)


@lru_cache(None)
def group(kind, n):
    return WeylTable(kind, n)


def blocks(C):
    todo = set(range(len(C)))
    while todo:
        v = [min(todo)]
        todo.remove(v[0])
        adj = {}
        for i in v:
            adj[i] = [j for j, c in enumerate(C[i]) if c < 0]
            for j in adj[i]:
                if j in todo:
                    v.append(j)
                    todo.remove(j)
        n = len(v)
        branch = [i for i in v if len(adj[i]) == 3]
        if not branch:
            k = "A"
            u = [min(i for i in v if len(adj[i]) < 2)]
            for i in u:
                u.extend(j for j in adj[i] if j not in u)
        else:
            (center,) = branch
            paths = []
            for j in adj[center]:
                p = [j]
                for i in p:
                    p.extend(a for a in adj[i] if a != center and a not in p)
                paths.append(p)
            a, b, c = sorted(paths, key=len)
            if len(b) == 1:
                k = "D"
                u = c[::-1] + [center] + b + a
            else:
                k = "E"
                u = b[::-1] + [center] + c
                u.insert(1, a[0])
        U = group(k, n)
        assert [[C[i][j] for j in u] for i in u] == U.c
        yield U, u


class Sub:
    def __init__(self, W, nodes):
        n = W.n
        self.W = W
        self.nodes = nodes
        self.gen = W.refl[:n] + [W.refl[-1]]
        self.rt = W.rr[:n] + [W.rr[-1]]
        C = [
            [sum(dot(w, a) * b for w, b in zip(W.c, self.rt[j])) for j in nodes]
            for a in [self.rt[i] for i in nodes]
        ]
        self.comp = [(T, tuple(nodes[i] for i in v)) for T, v in blocks(C)]
        self.embed = []
        for T, v in self.comp:
            emb = bytes(
                W.rr.index(
                    tuple(
                        sum(t * self.rt[i][j] for i, t in zip(v, z)) for j in range(n)
                    )
                )
                for z in T.rr
            )
            self.embed.append((T, emb, bytes.maketrans(emb, bytes(range(len(emb))))))
        self.name = "+".join(T.name for T, v in self.comp)
        F = [T for T, v in self.comp]
        self.choices = list(product(*(T.nd for T in F)))
        self.rows = [tuple(T.rows[i] for T, i in zip(F, r)) for r in self.choices]
        self.a = [sum(T.a[i] for T, i in zip(F, r)) for r in self.choices]
        self.b = [sum(T.b[i] for T, i in zip(F, r)) for r in self.choices]
        self.sp = [
            self.choices.index(tuple(T.sp[i] for T, i in zip(F, r)))
            for r in self.choices
        ]
        self.triv = [
            j
            for j, r in enumerate(self.choices)
            if all(i in T.triv for T, i in zip(F, r))
        ]
        self.sz = [prod(T.sz[i] for T, i in zip(F, r)) for r in self.choices]
        self.h = sum(self.sz)
        self.words = [
            tuple(v[k] for (T, v), i in zip(self.comp, r) for k in T.words[i])
            for r in self.choices
        ]
        self.chi = [
            tuple(prod(T.chi[i][j] for T, i, j in zip(F, r, u)) for u in self.choices)
            for r in self.choices
        ]
        self.nd = list(range(len(self.rows)))
        self.reps = [pword(self.gen, w) for w in self.words]
        self.fusion = [W.cl(p) for p in self.reps]
        assert all(self.cl(g) == i for i, g in enumerate(self.reps))

    def branch(self):
        r = [[t[j] for j in self.fusion] for t in self.W.chi]
        matrix = []
        for f in self.chi:
            weighted = [a * b for a, b in zip(f, self.sz)]
            counts = [dot(weighted, g) for g in r]
            assert all(q >= 0 and q % self.h == 0 for q in counts)
            matrix.append([q // self.h for q in counts])
        return matrix

    def cl(self, p):
        t = tuple(
            T.cl(emb.translate(p.ljust(256, b"\0")).translate(back))
            for T, emb, back in self.embed
        )
        return self.choices.index(t)


def orbit(M):
    W = M.W
    n = W.n
    (h,) = set(range(n + 1)) - set(M.nodes)
    theta = W.rr[W.N - 1]
    d = (2 if n == 7 else 1) * (theta[h] if h < n else 1)
    rb = solve(W.c, [int(i == h) * (2 if n == 7 else 1) for i in range(n)])
    assert all(t.denominator == 1 for t in rb)
    e = tuple(int(t) % d for t in rb)
    q = [e]
    mp = {e: 0}
    B = [bytes(range(256))]
    A = [bytes(range(256))]
    edges = [[] for _ in M.gen]
    perm = [g.ljust(256, b"\0") for g in M.gen]
    aux = [tuple(sum(t * u for t, u in zip(a, r)) for r in W.c) for a in M.rt]
    for x, z in enumerate(q):
        for i, t in enumerate(aux):
            b = dot(t, z) % d
            if b == 0:
                y = x
            else:
                v = tuple((u - b * j) % d for u, j in zip(z, M.rt[i]))
                y = mp.get(v)
                if y is None:
                    y = len(q)
                    mp[v] = y
                    q.append(v)
                    B.append(B[x].translate(perm[i]))
                    A.append(perm[i].translate(A[x]))
            edges[i].append(y)
    assert len(q) * M.h == W.h
    return d, q, A, B, edges


def affine_part(H, w):
    n = H.W.n
    delta = [0] * n
    for i in reversed(w):
        b = dot([dot(u, H.rt[i]) for u in H.W.c], delta) + int(i == n)
        delta = [x - b * y for x, y in zip(delta, H.rt[i])]
    return tuple(dot(v, delta) for v in H.W.c)


def link(M, H, orb):
    d, q, A, B, edges = orb
    W = M.W
    l = len(q)
    buckets = defaultdict(list)
    for i, t in enumerate(M.fusion):
        buckets[t].append(i)
    X = []
    phase = {1: 4, 2: -4, 3: -2, 4: 0, 5: -1, 6: 2, 8: 0}
    # four times rational part via Galois average
    for i, w in enumerate(H.words):
        u = H.fusion[i]
        opts = buckets[u]
        if not opts:
            X.append([0] * len(M.rows))
            continue
        delta = affine_part(H, w)
        p = H.reps[i].ljust(256, b"\0")
        C = Counter()
        P = Counter()
        if not any(delta) and len(opts) == 1:
            (j,) = opts
            a = W.h * M.sz[j] // (W.sz[u] * M.h)
            C[j] = 4 * a
            P[j] = a
        else:
            J = range(l)
            for t in reversed(w):
                J = list(map(edges[t].__getitem__, J))
            for x, v in enumerate(J):
                if x == v:
                    j = (
                        opts[0]
                        if len(opts) == 1
                        else M.cl(B[x].translate(p).translate(A[x]))
                    )
                    P[j] += 1
                    a = dot(q[x], delta) % d
                    C[j] += phase[d // gcd(d, a)]
        for j in opts:
            assert P[j] * W.sz[u] * M.h == W.h * M.sz[j]
        X.append([sum(a * f[j] for j, a in C.items()) for f in M.chi])
    # complete matrix, row F column E
    Y = []
    for f in H.chi:
        r = [a * b for a, b in zip(f, H.sz)]
        a = [dot(r, col) for col in zip(*X)]
        assert all(t >= 0 and not t % (4 * H.h) for t in a)
        Y.append([t // (4 * H.h) for t in a])
    return Y


def matrix(n):
    W = group("E", n)
    U = [Sub(W, tuple(j for j in range(n + 1) if i != j)) for i in range(n + 1)]
    mat = {}
    for i, M in enumerate(U):
        orb = orbit(M)
        print(
            "orbit",
            n,
            i + 1 if i < n else 0,
            M.name,
            len(orb[1]),
            flush=True,
        )
        for j, H in enumerate(U):
            if j > i:
                continue
            T = link(M, H, orb)
            mat[i, j] = T
            mat[j, i] = [list(q) for q in zip(*T)]
            if i == j:
                assert T == mat[j, i]
            if i == n:
                assert T == H.branch()
    return U, mat


def subvalid(S, p):
    return [
        i
        for i, v in enumerate(S.choices)
        if all(t in valid(T, p) for (T, u), t in zip(S.comp, v))
    ]


@lru_cache(None)
def valid(T, p):
    """Certify a sufficient list of blocks by the rules in Section 19.

    Membership implies availability. Completeness is neither tested nor needed.
    """
    if T.k == "A" or T.name == "E6":
        return set(T.nd)
    ok = set(i for i, t in enumerate(T.dim) if t == 1)
    if T.k == "D":
        for i, (a, b, s) in enumerate(T.rows):
            if max(a + b) <= 1 or (
                p >= 5 and not b and (T.n, a) in [(8, (2, 2, 2, 1, 1)), (6, (2, 2, 2))]
            ):
                ok.add(i)
    elif T.k == "E":
        # Read (dimension, b) only from the action tests in this Weyl group.
        # The default is a certificate valid in every characteristic.
        minimum_prime = {
            ("E7", "2", 259): 3, ("E8", "1", 1356): 3,
            ("E8", "2", 2611): 3, ("E8", "2", 2794): 5,
        }
        for name, omit, cases in CENTRAL_CASES:
            if name != T.name:
                continue
            for idx, dim, degree in cases:
                if p >= minimum_prime.get((name, omit, idx), 2):
                    ok.add(T.rows.index((dim, degree)))
    for j in range(T.n):
        H = Sub(T, tuple(k for k in range(T.n) if k != j))
        mat = H.branch()
        for u in subvalid(H, p):
            ok.update(i for i, v in enumerate(mat[u]) if v and T.a[i] == H.a[u])
    return ok


def diag(T):
    k = T.k
    n = T.n
    if k == "A":
        for p in parts(n + 1):
            q = sorted((a - 1 - 2 * i for a in p for i in range(a)), reverse=True)
            yield tuple(i - j for i, j in zip(q, q[1:]))
    elif k == "D":
        for p in parts(2 * n):
            if any(i % 2 == 0 and a % 2 for i, a in Counter(p).items()):
                continue
            q = sorted((a - 1 - 2 * i for a in p for i in range(a)), reverse=True)[:n]
            for s in ([1, -1] if q[-1] else [1]):
                z = q[:-1] + [q[-1] * s]
                yield tuple(i - j for i, j in zip(z, z[1:])) + (z[-1] + z[-2],)
    else:
        yield (0,) * n
        f = Fold(T.name)
        for h, g, t in f.diagrams():
            if not f.rejected(h, g):
                yield h


def hstat(M):
    T = M.W
    n = T.n
    p = [T.rr[i] if i < n else T.rr[-1] for S, v in M.comp for i in v]
    # inverse of root bases
    inv = rational_eliminate(p, [[int(i == j) for j in range(n)] for i in range(n)])[1]
    for l in product(*(list(diag(H)) for H, w in M.comp)):
        g = sum(l, ())
        d = [dot(i, g) for i in inv]
        assert all(a.denominator == 1 for a in d)
        v = [abs(dot(r, list(map(int, d)))) for r in T.rr[: T.N]]
        assert not v.count(1) % 2
        yield v.count(0) + v.count(1) // 2, max(v)


def upper_tail_sum(histogram, cutoff):
    """Sum (degree - cutoff + 1)_+ with multiplicities, as in Section 19."""
    return sum(count * max(degree - cutoff + 1, 0)
               for degree, count in histogram.items())


def verify(n):
    """Compare the certified maxima m_list with the independent d histogram.

    The unrestricted m_p is bounded mathematically by (15a). It is never
    computed here. The value p=5 uses the common list for all p >= 5.
    """
    U, mat = matrix(n)
    T = U[-1].W
    hist = [list(hstat(M)) for M in U]
    cutoff = {p: min(a for a, h in hist[n] if h < 2 * p) for p in (2, 3)}
    assert cutoff == {7: {2: 28, 3: 18}, 8: {2: 56, 3: 36}}[n]
    assert sum(len(M.triv) for M in U) == {7: 352, 8: 567}[n]
    critical = set()
    print("cutoffs", n, cutoff)
    for p in (5, 3, 2):
        allowed = [subvalid(H, p) for H in U]
        counts = [len(s) for s in allowed]
        assert counts == {
            (7, 2): [72, 22, 33, 50, 33, 72, 56, 56],
            (7, 3): [72, 22, 33, 50, 33, 72, 57, 57],
            (7, 5): [74, 22, 33, 50, 33, 74, 58, 58],
            (8, 2): [94, 30, 44, 66, 49, 90, 75, 112, 95],
            (8, 3): [94, 30, 44, 66, 49, 90, 75, 114, 99],
            (8, 5): [97, 30, 44, 66, 49, 90, 75, 116, 101],
        }[n, p]
        print("certified blocks", p, counts)
        total = 0
        c = cutoff.get(p, 0)
        for i, M in enumerate(U):
            listed = Counter()
            for t in M.triv:
                a = max(
                    H.a[j]
                    for k, H in enumerate(U)
                    for j in allowed[k]
                    if mat[i, k][j][t]
                )
                if p == 5 and n == 8:
                    best = [
                        (k, j)
                        for k, H in enumerate(U)
                        for j in allowed[k]
                        if H.a[j] == a and mat[i, k][j][t]
                    ]
                    if len(best) == 1:
                        k, j = best[0]
                        if (k == 8 and U[k].rows[j] == ((175, 36),)) or (
                            k == 0 and U[k].rows[j] == (((2, 2, 2, 1, 1), (), 0),)
                        ):
                            critical.add((M.name, M.rows[t], a))
                            print(
                                "Unique maximizing source on the list",
                                U[k].name,
                                U[k].rows[j],
                                "at",
                                M.name,
                                M.rows[t],
                                "degree",
                                a,
                            )
                listed[a] += 1
            dimensions = Counter(a for a, h in hist[i])
            assert sum(listed.values()) == len(M.triv) == len(hist[i])
            # Test each vertex separately. There is no matching of individual
            # diagrams to types or inference of failure below the cutoff.
            d_tail = {a: v for a, v in dimensions.items() if a >= c}
            list_tail = {a: v for a, v in listed.items() if a >= c}
            assert list_tail == d_tail
            difference = upper_tail_sum(dimensions, c) - upper_tail_sum(listed, c)
            assert difference == 0
            keep = sum(d_tail.values())
            total += keep
            print(
                "vertex",
                n,
                i + 1 if i < n else 0,
                M.name,
                p,
                keep,
                len(M.triv),
                "tested. Tail sum difference", difference,
                "Below cutoff, excess counts for d / m_list",
                dict(dimensions - listed),
                dict(listed - dimensions),
            )

        assert total == {7: {2: 91, 3: 175, 5: 352}, 8: {2: 98, 3: 259, 5: 567}}[n][p]
        print(n, p, "required", total, "out of", sum(len(M.triv) for M in U))
    if n == 8:
        assert critical == {
            ("D8", (((3, 3), (1, 1), 0),), 24),
            ("D5+A3", (((3, 1), (1,), 0), (4,)), 24),
            ("E6+A2", ((10, 9), (3,)), 32),
            ("A2+A1+A5", ((3,), (2,), (3, 3)), 32),
        }
        for r, alpha, sp, degree in [
            (6, (2, 2, 2), ((2, 1, 1), (1, 1), 0), 10),
            (8, (2, 2, 2, 1, 1), ((2, 1, 1, 1, 1), (1, 1), 0), 24),
        ]:
            D = group("D", r)
            key = D.rows.index((alpha, (), 0))
            assert D.rows[D.sp[key]] == sp and D.a[key] == degree
            print("Pure D block", r, alpha, sp, degree)
        a = T.rows.index((175, 36))
        for name, row in [
            ("E6+A2", ((10, 9), (3,))),
            ("A2+A1+A5", ((3,), (2,), (3, 3))),
        ]:
            (H,) = [h for h in U if h.name == name]
            assert H.branch()[H.rows.index(row)][a] == 1
            print("175 restriction", name, row)


def odd_classical_controls():
    """Finite regression tests for the general formulas of §20, not an induction on rank."""
    from math import comb

    def choose(n, k):
        return comb(n, k) if 0 <= k <= n else 0

    def mult_rank(a, K, k, even):
        if k == 0:
            return 1
        m, u = divmod(K + int(even), 2)
        if not u:
            return 2**k * choose(a - m, k)
        return 2 ** (k - 1) * (choose(a - m, k) + choose(a - m - 1, k))

    examples = 0
    for A in range(1, 17):
        for K in range(1, A + 1):
            for even in (False, True):
                values = []
                for r in range(K + 1 - even):
                    size = 2**r * choose(A, r)
                    smaller = sum(
                        mult_rank(A - j, K - j, r - j, even) * v
                        for j, v in enumerate(values)
                    )
                    values.append(size - smaller)
                    assert values[-1] > 0
                if even:
                    assert 4 * values[-1] == (K + 1) * 2**K
                else:
                    assert values[-1] == 2 ** (K - 1)
                examples += 1
    print("Odd coefficient stalk recurrences", examples)

    def merge_heights(a, b):
        return tuple(sorted([x for x in a + b if x], reverse=True))

    def C(a, b):
        return (2 * b, 2 * a) if a <= b else (2 * a - 1, 2 * b + 1)

    def rows(a):
        return [sum(x >= i for x in a) for i in range(1, 16)]

    def cols(k, A, B):
        a, b = rows(A), rows(B)
        if k == "D":
            assert all(a[i] >= b[i] >= a[i + 1] - 2 for i in range(14)), (k, A, B)
            head = 2 * A[0] if A else 0
            A = A[1:]
        else:
            assert all(a[i] + 2 >= b[i] >= a[i + 1] for i in range(14)), (k, A, B)
            head = 2 * B[0] + 1 if B else 1
            B = B[1:]
        v = [head]
        for x, y in zip((*A, 0, 0, 0), (*B, 0, 0, 0)):
            v.extend(C(x, y))
        assert v == sorted(v, reverse=True), (A, B, v)
        return v

    cnt = 0
    for r, s, a, b, c, d in product(range(7), repeat=6):
        if s < max(c, d) or r < b or r < a - 1:
            continue
        X = sum(i[0] for i in [C(a, b), C(c, d)])
        t = (int(a > b), int(c > d))
        if t != (0, 1):
            p, q = (r, s) if t == (1, 0) else (b, c)
            z = r + b + s + c - p - q
            u, v = min(a + q, p + d + 1), max(p + d, a + q - 1)
            A, B = merge_heights([u], []), merge_heights([v], [z])
        else:
            u, v = min(a, d + 1), max(d, a - 1)
            A, B = merge_heights([b + c], [u]), merge_heights([r + s], [v])
        assert sum(cols("B", A, B)[:2]) == 2 * (r + s) + 1 + X
        cnt += 1
        if a > r:
            continue
        P = r + s
        if t == (0, 0):
            A, B = merge_heights([P], [max(a, c)]), merge_heights([b + d], [min(a, c)])
        if t == (1, 0):
            A, B = merge_heights([P], [a + d]), merge_heights([b], [c])
        if t == (0, 1):
            A, B = merge_heights([P], [b + c]), merge_heights([a], [d])
        if t == (1, 1):
            A, B = merge_heights([P, 1], [max(b, d)]), merge_heights(
                [a + c - 1], [min(b, d)]
            )
        assert sum(cols("D", A, B)[:2]) == 2 * P + X
        cnt += 1
    assert cnt == 42140
    print("Odd orthogonal and even orthogonal prefix checks", cnt)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O, assertions are required")
    independent_controls()
    exceptional()
    g2()
    classical()
    odd_classical_controls()
    for typ in ["F4", "E6", "E7"]:
        minuscule(typ)
    adjoint()
    for typ in ["E6", "E7", "E8"]:
        tensor_generation(typ)
    levi_checks()
    for typ in ["E7", "E8"]:
        prime_seven(typ)
    f4_product()
    f4_affine()
    final_forms()
    finite_full()
    finite_spherical()
    ordinary_actions()

    for n in (7, 8):
        verify(n)
    print(
        "PASS. Finite assertions verified. The mathematical implications are in main.tex."
    )
