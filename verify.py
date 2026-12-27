#!/usr/bin/env python3
"""Offline finite checks for sharp stability and low-rank comparison.

Use Python 3.8 or later with assertions enabled. The first suite checks
rank-three identities and finite group examples. The second suite tests
the general formulas and constructs the finite projective filling.
The final suite tests field extensions, filtration models and degree bounds.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import permutations, product, combinations, combinations_with_replacement
from math import gcd, comb, prod, factorial
from random import Random


if not __debug__:
    raise SystemExit("Run without -O so that all assertions execute.")


def nz(v):
    return {j: a for j, a in v.items() if a}


def add(v, w, m=1):
    for j, a in w.items():
        v[j] += m * a


def rank(cols, p):
    """Column rank over the prime field. Bitwise elimination for p=2."""
    piv = {}
    if p == 2:
        for c in cols:
            w = sum(1 << j for j, a in c.items() if a & 1)
            while w:
                k = w.bit_length() - 1
                if k not in piv:
                    piv[k] = w
                    break
                w ^= piv[k]
    else:
        for col in cols:
            w = {i: a % p for i, a in col.items() if a % p}
            while w:
                j = max(w)
                a = w[j]
                if j not in piv:
                    u = pow(a, -1, p)
                    piv[j] = {i: (v * u) % p for i, v in w.items()}
                    break
                for i, v in piv[j].items():
                    b = (w.get(i, 0) - a * v) % p
                    if b:
                        w[i] = b
                    else:
                        w.pop(i, None)
    return len(piv)


def matvec(d, v):
    r = Counter()
    for j, a in v.items():
        add(r, d[j], a)
    return nz(r)


def page(dims, ds, p):
    """ds[j] is the full column list for d_j. Includes the capped top cell."""
    assert len(dims) == len(ds)
    rr = []
    for i, d in enumerate(ds):
        assert len(d) == dims[i]
        if i:
            assert all(0 <= j < dims[i - 1] for col in d for j in col)
            assert all(all(a % p == 0 for a in matvec(ds[i - 1], c).values()) for c in d)
        rr.append(rank(d, p))
    betti = [n - r - s for n, r, s in zip(dims, rr, rr[1:] + [0])]
    assert min(betti) >= 0
    euler = lambda v: sum(a * (-1) ** i for i, a in enumerate(v))
    assert euler(dims) == euler(betti)
    return rr, betti


# Integral flag and symbol computations. Every object uses a fixed ordered basis.
def sign(s):
    return (-1) ** sum(a > b for a, b in combinations(s, 2))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def cross(a, b):
    return tuple(a[i - 2] * b[i - 1] - a[i - 1] * b[i - 2] for i in range(3))


def line(v):
    g = reduce(gcd, v, 0)
    assert g
    if next(a for a in v if a) < 0:
        g = -g
    return tuple(a // g for a in v)


def dual(B):
    x, y, z = B
    d = dot(x, cross(y, z))
    assert abs(d) == 1
    return tuple(tuple(d * t for t in a) for a in (cross(y, z), cross(z, x), cross(x, y)))


def apt(B):
    r = {}
    for s in permutations(range(3)):
        x, y, z = (B[i] for i in s)
        r[line(x), line(cross(x, y))] = sign(s)
    assert len(r) == 6
    for j in (0, 1):
        assert all(sum(a for f, a in r.items() if f[j] == g[j]) == 0 for g in r)
    return r


def pair(A, B):
    return {(f, g): a * b for f, a in apt(A).items() for g, b in apt(B).items()}


def C(a, b, c):
    return pair((a, b, c), (sub(a, b), sub(b, c), c))


def L(a, b, c):
    return pair((a, plus(a, b), plus(plus(a, b), c)), (a, b, c))


def symb(v):
    # Signed projection to opposite flags. The second flag is read backwards.
    r = {}
    for ((x, n), (z, m)), a in v.items():
        if dot(n, z) and dot(m, x):
            w = x, line(cross(n, m)), z
            assert w not in r
            r[w] = -a
    return r


def trees(v):
    if len(v) == 2:
        yield 1, (v,)
        return
    for s, t in trees(v[:-1]):
        yield s, t + ((v[0], v[-1]),)
    for i in range(1, len(v) - 1):
        for j, e in [(i, 1), (i + 1, -1)]:
            for s, t in trees(v[:j] + v[j + 1 :]):
                yield s * e, t + ((v[i], v[i + 1]),)


T = list(trees(tuple(range(4))))
Z, A, B, C0 = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
E = (A, B, C0)


def prefix_dual(b):
    x, y, z = dual(b)
    return plus(plus(x, y), z), plus(x, y), x


def symbol_tests():
    assert len(T) == 15 and sum(s for s, _ in T) == 1
    pts = (Z,) + E
    expect, psi = {}, Counter()
    table = {}
    for s, t in T:
        d = tuple(sub(pts[j], pts[i]) for i, j in t)
        du = dual(d)  # also proves each triple is a unimodular tree
        expect[tuple(map(line, d))] = s
        # evaluate prefix of dual(normalized edges) on e1 symbolically
        f = tuple(tuple(u[0] * v for v in edge) for u, edge in zip(du, d))
        psi[plus(plus(f[0], f[1]), f[2]), plus(f[0], f[1]), f[0]] += s
        key = (plus(f[0], f[1]), f[0])
        table.setdefault(key, [[], []])[int(s < 0)].append("".join(str(i) + str(j) for i, j in t))
    assert table == {
        (A, A): [
            ["010203", "011312", "010323", "011223"],
            ["011203", "010312", "011323", "010223"],
        ],
        (A, B): [["021203"], ["021223"]],
        (B, B): [["020312"], ["022312"]],
        (A, C0): [["031323"], ["031312"]],
        (B, C0): [["032312"], []],
    }
    assert len(expect) == 15 and nz(psi) == {E: 1}
    assert symb(C(*E)) == expect
    for a, b, c in permutations(E):
        assert sum(v for (f, g), v in C(a, b, c).items() if f == g) == 1
        assert C(*prefix_dual((a, b, c))) == pair(dual((sub(a, b), sub(b, c), c)), dual((a, b, c)))
        for op, rhs in [
            (C, pair((a, b, c), (a, sub(b, c), c))),
            (L, pair((a, b, plus(b, c)), (a, b, c))),
        ]:
            comb = Counter()
            for u in [(a, b, c), (b, a, c), (b, c, a)]:
                add(comb, op(*u))
            assert nz(comb) == rhs
        # opposite projection on a product inserts the line in all positions
        ins = Counter()
        for i, j, sg in [(b, c, 1), (b, sub(c, b), -1), (c, sub(c, b), 1)]:
            for u in [(a, i, j), (i, a, j), (i, j, a)]:
                ins[tuple(map(line, u))] += sg
        assert symb(pair((a, b, c), (a, sub(b, c), c))) == nz(ins)
    for p in (2, 3, 5, 7):
        words = list(permutations(range(3)))
        sh = [{words.index(w): 1 for w in ((a, b, c), (b, a, c), (b, c, a))} for a, b, c in words]
        assert rank(sh, p) == 4
    # A term for h=(1,1,1) is unique. For h=(0,0,1) it is the last star.
    active = lambda y: [(s, t) for s, t in T if all(y[i] != y[j] for i, j in t)]
    assert active((0, 1, 1, 1)) == [(1, ((0, 1), (0, 2), (0, 3)))]
    assert active((0, 0, 0, 1)) == [(1, ((0, 3), (1, 3), (2, 3)))]
    # Cyclic rotation is scaling on this tetrad of fourth roots (Gaussian pairs).
    rot = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    assert [(y, -x) for x, y in rot] == rot[-1:] + rot[:-1]
    print("Integral apartments, two shuffles, 15 signed trees, duality and stars OK")


def product_relation_tests():
    """Check the full kernel of the product-symbol map for two small planes."""
    for q in (2, 3):

        def canon(v):
            c = pow(next(a for a in v if a % q), -1, q)
            return tuple(x * c % q for x in v)

        lines = sorted({canon(v) for v in product(range(q), repeat=3) if any(v)})
        size = len(lines)
        assert size == q * q + q + 1
        # No characteristic-dependent change of the 15 opposite pairs.
        projected = {}
        for ((a, n), (b, m)), v in C(*E).items():
            if dot(a, m) % q and dot(b, n) % q:
                w = canon(a), canon(cross(n, m)), canon(b)
                assert w not in projected
                projected[w] = -v
        assert projected == {tuple(map(canon, w)): v for w, v in symb(C(*E)).items()}
        idx, cols = {}, []
        for normal in lines:
            P = [b for b in lines if dot(b, normal) % q == 0]
            assert len(P) == q + 1
            for a in lines:
                if a in P:
                    continue
                for b, c in product(P[1:], repeat=2):
                    # (b-P[0]) tensor (c-P[0]) is a basis element of D(P).
                    col = Counter()
                    for u, i in [(b, 1), (P[0], -1)]:
                        for v, j in [(c, 1), (P[0], -1)]:
                            if u != v:
                                for word in ((a, u, v), (u, a, v), (u, v, a)):
                                    col[idx.setdefault(word, len(idx))] -= i * j
                    cols.append(nz(col))
        assert len(cols) == size * q**4
        assert len(idx) == size * (size - 1) * q**2
        triples = len(idx) // 6
        for p in (2, 3, 5, 7):
            assert len(cols) - rank(cols, p) == 2 * triples
        print(f"Product-symbol kernel over F{q}: {len(cols)} columns, nullity {2 * triples}")


# Rational functions over Z[t] or Z[t,u]. No samples in the two-term proof.
def pmul(a, b):
    z = Counter()
    for (i, j), v in a.items():
        for (r, s), w in b.items():
            z[i + r, j + s] += v * w
    return nz(z)


class Rat:
    def __init__(self, n, d=None):
        self.n = nz(n) if isinstance(n, dict) else nz({(0, 0): n})
        self.d = {(0, 0): 1} if d is None else d
        assert self.d

    def __sub__(self, b):
        u = Counter(pmul(self.n, b.d))
        add(u, pmul(self.d, b.n), -1)
        return Rat(nz(u), pmul(self.d, b.d))

    def __truediv__(self, b):
        return Rat(pmul(self.n, b.d), pmul(self.d, b.n))

    def __eq__(self, b):
        return pmul(self.n, b.d) == pmul(b.n, self.d)


def raw_terms(x, y):
    for s, treeset in T:
        if all(y[i] != y[j] for i, j in treeset):
            yield s, tuple((x[j] - x[i]) / (y[j] - y[i]) for i, j in treeset)


def mod_two_identity():
    o, e, t, u = Rat(0), Rat(1), Rat({(1, 0): 1}), Rat({(0, 1): 1})

    def check(x, y):
        z = list(raw_terms((o,) + x, (o,) + y))
        assert len(z) == 6
        return [r for s, r in z]  # signs agree in the coefficient field only

    # Shared normal form for y=(1,b,0), b != 0,1.
    def special(a, b):
        r, v, w = e - a, (a - e) / (b - e), a / b
        assert check((e, a, a), (e, b, o)) == [
            (w, o, v),
            (e, r, v),
            (e, r, o),
            (e, w, o),
            (w, v, o),
            (e, v, o),
        ]
        return r, v, w

    special(t, u)
    assert special(e - t, e - t / u)[:2] == (t, u)
    for c in (t, Rat(-1)):
        b, y = e / (e - c), (o - e) / c
        assert check((e, o, e), (e, c, o)) == [
            (o, y, b),
            (e, o, b),
            (e, o, y),
            (e, o, y),
            (o, b, y),
            (e, b, y),
        ]
        a = e - b
        r, v, w = special(a, b)
        assert (r, v, w) == (b, y, o - c) and a / (a - e) == c and w / v == c / (e / c)

        def reduce2(terms):
            out = []
            for abc in terms:
                seq = (o,) + abc
                if seq[0] == seq[2] or seq[1] == seq[3]:
                    continue
                for i in range(4):
                    h, j, k, l = seq[i:] + seq[:i]
                    if h == j:
                        z = (k - h) / (l - h)
                        for j0, old in enumerate(out):
                            if z == old or z == e / old:
                                out.pop(j0)
                                break
                        else:
                            out.append(z)
                        break
                else:
                    raise AssertionError("uncancelled four-point term")
            return out

        # cancel the common X(1,b,-1/c) BEFORE reducing remaining terms
        first = check((e, o, e), (e, c, o))
        second = check((e, a, a), (e, b, o))
        assert first.pop() == second.pop(1)
        assert reduce2(first + second + [(e, o, e), (e, c, o), (e, a, a), (e, b, o)]) == [
            c / (e / c)
        ]
    print("Symbolic F2 cancellation over Q(t), c=-1, general Q(t,u) reduction OK")


@lru_cache(None)
def flags(n):
    # Chains of proper nonempty subsets (faces of the Coxeter complex).
    subsets = range(1, (1 << n) - 1)
    full = [()]
    for i in range(1, n):
        full.extend(
            f for f in permutations(subsets, i) if all((x & y) == x for x, y in zip(f, f[1:]))
        )
    return tuple(full)


def row(n, free, p):
    """Monomial row. In rank three the first two coordinates may be swapped."""

    def key(a, b):
        if free == 1:
            return a, b

        def swap(f):
            return tuple((i & ~3) | ((i & 1) << 1) | ((i & 2) >> 1) for i in f)

        return min((a, b), (swap(a), swap(b)))

    groups = [dict() for _ in range(2 * n - 1)]
    for a, b in product(flags(n), repeat=2):
        grp = groups[len(a) + len(b)]
        grp.setdefault(key(a, b), len(grp))
    ds = []
    for i, g in enumerate(groups):
        cols = []
        for a, b in g:
            col = Counter()
            for j in range(len(a)):
                col[groups[i - 1][key(a[:j] + a[j + 1 :], b)]] += (-1) ** j
            for j in range(len(b)):
                col[groups[i - 1][key(a, b[:j] + b[j + 1 :])]] += (-1) ** (j + len(a))
            cols.append(nz(col))
        ds.append(cols)
    dims = list(map(len, groups))
    rr, hh = page(dims, ds, p)
    assert hh == [0] * (2 * n - 2) + [1]
    if n == 3:
        # Top component of scalar x pair-apartments. Identify the summand
        # 'coordinate 3 marked' via the relative permutation of the two flags.
        top = Counter()
        for (f, g), c in C(*E).items():

            def position(f, g):
                a, n0 = f
                b, m0 = g
                return (
                    0 if a == b else 1 if not dot(a, m0) else 2,
                    0 if n0 == m0 else 1 if not dot(n0, b) else 2,
                )

            pos = position(f, g)
            base = (1, 3)
            choices = [
                b
                for b in flags(3)
                if len(b) == 2
                and (
                    0 if b[0] == 1 else 1 if 1 & b[1] else 2,
                    0 if b[1] == 3 else 1 if b[0] & 3 else 2,
                )
                == pos
            ]
            assert len(choices) == 1
            for j in (0, 1, 2):
                per = list(range(3))
                per[j], per[2] = per[2], per[j]

                def send(fl):
                    return tuple(sum(1 << per[t] for t in range(3) if i & (1 << t)) for i in fl)

                top[groups[-1][key(send(base), send(choices[0]))]] += c
        assert top[groups[-1][key(base, base)]] == 1
        assert not matvec(ds[-1], top)
    return dims, rr, hh


def flag_tests():
    for p in [2, 3, 5, 7, 11]:
        small = row(2, 1, p)
        big = row(3, 2, p)
    print("Flag rows (E1, differential ranks, E2)", small, big, "scalar cycle OK")


# Actual groups of unit quaternions. Pairs of integers encode (a+b*sqrt(d))/4.
def binary(kind):
    d = {"T": 2, "O": 2, "I": 5}[kind]

    def mul(x, y):
        v = [[0, 0] for _ in range(4)]
        for i, (a, b) in enumerate(x):
            for j, (c, e) in enumerate(y):
                s = 1 if i * j == 0 or (i, j) in ((1, 2), (2, 3), (3, 1)) else -1
                v[i ^ j][0] += s * (a * c + d * b * e)
                v[i ^ j][1] += s * (a * e + b * c)
        assert all(u % 4 == 0 for w in v for u in w)
        return tuple((a // 4, b // 4) for a, b in v)

    z = (0, 0)
    one = ((4, 0), z, z, z)
    gens = [(z, (4, 0), z, z), (z, z, (4, 0), z), ((2, 0),) * 4]
    if kind == "O":
        gens.append(((0, 2), (0, 2), z, z))
    if kind == "I":
        gens.append((z, (2, 0), (1, 1), (-1, 1)))
    elements = [one]
    idx = {one: 0}
    for x in elements:
        for y in gens:
            u = mul(x, y)
            if u not in idx:
                idx[u] = len(elements)
                elements.append(u)
                assert len(idx) <= 120
    assert len(elements) == {"T": 24, "O": 48, "I": 120}[kind]
    for a, *v in elements:
        x = (a, *v)
        assert mul(x, (a, *[(-b, -c) for b, c in v])) == one
    return [[idx[mul(x, y)] for y in elements] for x in elements]


def inverse(G):
    return [r.index(0) for r in G]


def powers(G, x):
    a = [0]
    while G[a[-1]][x]:
        a.append(G[a[-1]][x])
        assert len(a) <= len(G)
    return a


def finite_SL(q):
    E0 = (1, 0, 0, 1)
    mats = [E0] + [
        m for m in product(range(q), repeat=4) if m != E0 and (m[0] * m[3] - m[1] * m[2]) % q == 1
    ]
    assert len(mats) == q * (q * q - 1)
    idx = {m: i for i, m in enumerate(mats)}
    return [
        [
            idx[
                ((a * x + b * z) % q, (a * y + b * t) % q, (c * x + d * z) % q, (c * y + d * t) % q)
            ]
            for x, y, z, t in mats
        ]
        for a, b, c, d in mats
    ]


def check_iso(G, H):
    # Find matching generator pairs. Every multiplication in the proposed
    # isomorphism is checked, independent of any group presentation.
    n = len(H)
    assert len(G) == n

    def extend(gen, others):
        todo, m = [0], {0: 0}
        for a in todo:
            for b, d in zip(gen, others):
                u, v = G[a][b], H[m[a]][d]
                if u in m and m[u] != v:
                    return {}
                if u not in m:
                    m[u] = v
                    todo.append(u)
        return m

    def pairs(A):
        lens = [len(powers(A, i)) for i in range(n)]
        for i in range(n):
            if lens[i] == 4:
                for j in range(n):
                    if lens[j] == 6 and lens[A[i][j]] == (6 if n == 24 else 10):
                        yield i, j

    for a in pairs(G):
        for b in pairs(H):
            m = extend(a, b)
            if len(set(m.values())) == n:
                assert all(m[G[i][j]] == H[m[i]][m[j]] for i, j in product(range(n), repeat=2))
                return
    raise AssertionError("No isomorphism")


def abelian_order(G):
    inv = inverse(G)
    comm = {G[G[G[i][j]][inv[i]]][inv[j]] for i, j in product(range(len(G)), repeat=2)}
    h = list(sorted(comm))
    for a in h:
        for b in h[:]:
            if G[a][b] not in comm:
                comm.add(G[a][b])
                h.append(G[a][b])
    return len(G) // len(h)


def periodic(G, p):
    # For the free orientation-preserving action on the 3-sphere:
    # the Euler class is periodic when p divides |G|. The quotient's H_1
    # comes from the abelianization (here order 1 or prime).
    if len(G) % p:
        return [1] + [0] * 12
    b = int(abelian_order(G) % p == 0)
    return ([1, b, b, 1] * 4)[:13]


def cyclic_generator():
    # In the inhomogeneous bar complex, entries are exponents mod p.
    for p in (2, 3, 5, 7, 11, 13):

        def carry(i, j):
            return (i + j) // p

        assert all(
            carry(i, j) + carry((i + j) % p, k) == carry(j, k) + carry(i, (j + k) % p)
            for i, j, k in product(range(p), repeat=3)
        )
        bd = Counter()
        pairing = 0
        for i, j in product(range(p), repeat=2):
            t = (i, 1, j, 1)
            pairing += carry(i, 1) * carry(j, 1)
            for u in range(5):
                f = (
                    t[1:]
                    if u == 0
                    else t[:-1]
                    if u == 4
                    else t[: u - 1] + ((t[u - 1] + t[u]) % p,) + t[u + 1 :]
                )
                bd[f] += (-1) ** u
        assert nz(bd) == {(1, j, 1): p for j in range(p)}
        assert pairing == 1
    print("Bar generator, carry cocycle and Chern pairing OK")


def top():
    def coeff(degrees):
        v = [1] + [0] * 12
        for d in degrees:
            for j in range(d, len(v)):
                v[j] += v[j - d]
        return v

    for n in (2, 3, 4, 6):
        gl = coeff(range(2, 2 * n + 1, 2))
        sl = coeff(range(4, 2 * n + 1, 2))
        assert all(gl[i] == sum(sl[i::-2]) for i in range(len(gl)))
        print("top GL/SL", n, gl, sl)
    assert coeff([4])[:6] == [1, 0, 0, 0, 1, 0]
    assert coeff([2, 3])[:6] == [1, 0, 1, 1, 1, 1]
    print("top SO3 (ell=2)", coeff([2, 3]), "SU2 / SO3 (odd)", coeff([4]))


# Exact ordered configuration rows, capped in column 5.
def config(n, canon):
    reps, idx, ds = [], [], []
    for j in range(6):
        choices = (
            [(i,) for i in range(n)]
            if j == 0
            else (a + (i,) for a in reps[-1] for i in range(n) if i not in a)
        )
        v = sorted(set(canon(x) for x in choices))
        reps.append(v)
        idx.append({a: i for i, a in enumerate(v)})
        d = []
        for a in v:
            col = Counter()
            if j:
                for t in range(j + 1):
                    col[idx[j - 1][canon(a[:t] + a[t + 1 :])]] += (-1) ** t
            d.append(nz(col))
        ds.append(d)
    assert all(not matvec(ds[j - 1], col) for j in range(2, 6) for col in ds[j])
    return reps, idx, ds


def orbit_data(G, tag):
    inv = inverse(G)
    cyc = max((powers(G, i) for i in range(len(G))), key=len)
    m = len(cyc)
    assert m == {"T": 6, "O": 8, "I": 10}[tag]
    base = {}
    for a in range(len(G)):
        if a not in base:
            base.update({G[a][b]: a for b in cyc})
    cos = sorted(set(base.values()))
    # 2T has two opposite tetrahedra. Take both to get eight distinct points.
    size = len(cos)
    copies = 2 if tag == "T" else 1
    n = size * copies
    act = [
        [size * j + cos.index(base[G[a][x]]) for j in range(copies) for x in cos]
        for a in range(len(G))
    ]
    ctr = {0, cyc[m // 2]}
    assert all(
        (i in ctr) == (v == list(range(n)))
        and (i in ctr or sum(a == b for a, b in enumerate(v)) <= 2)
        for i, v in enumerate(act)
    )

    @lru_cache(None)
    def movers(start):
        best = min(a[start] for a in act)
        return [a for a in act if a[start] == best]

    def canon(t):
        return min(tuple(g[j] for j in t) for g in movers(t[0]))

    reps, idx, d = config(n, canon)

    def ptgen(i):
        a = cos[i % size]
        return G[G[a][cyc[1]]][inv[a]]

    order, gen = [], []
    for vs in reps:
        oo, gg = [], []
        for a in vs:
            stab = [j for j, g in enumerate(act) if all(g[x] == x for x in a)]
            assert len(stab) in [2, m]
            r = cyc[m // 2] if len(stab) == 2 else ptgen(a[0])
            assert set(powers(G, r)) == set(stab)
            oo.append(len(stab))
            gg.append(r)
        order.append(oo)
        gen.append(gg)

    # An inclusion C_a -> C_b sends g to h^((b/a)*u).
    # On H_{2j-1} it multiplies by (b/a)u^j, on H_{2j} by u^j.
    def higher(p, q):
        ids = [
            {i: t for t, i in enumerate(j for j, h in enumerate(o) if h % p == 0)} for o in order
        ]
        dims = list(map(len, ids))
        dd = []
        for j in range(6):
            if not q or q % 2 == 0 and p == 2:
                assert dims == list(map(len, reps))
                dd.append(d[j])
                continue
            out = []
            for i in ids[j]:
                a = reps[j][i]
                row0 = Counter()
                for t in range(j + 1 if j else 0):
                    face = a[:t] + a[t + 1 :]
                    z = canon(face)
                    ii = idx[j - 1][z]
                    h = order[j - 1][ii] // order[j][i]
                    e = 1
                    if order[j][i] > 2:
                        g = next(g for g, v in enumerate(act) if tuple(v[x] for x in face) == z)
                        im = G[G[g][gen[j][i]]][inv[g]]
                        e = powers(G, gen[j - 1][ii]).index(im) // h
                    row0[ids[j - 1][ii]] += (-1) ** t * (h if q % 2 else 1) * e ** ((q + 1) // 2)
                out.append({u: x % p for u, x in row0.items() if x % p})
            dd.append(out)
        return dims, dd

    return n, reps, d, higher


def poly2(v, w):
    """Multiply binary homogeneous forms, bit i = monomial with first exponent i."""
    out = 0
    while w:
        j = w & -w
        out ^= v << (j.bit_length() - 1)
        w ^= j
    return out


def stable_pgl(q, ell):
    cap = q - 1
    # PGL2 acts sharply triply transitively on P^1. Store actual permutations.
    pts = tuple(range(q + 1))

    def permute(a, b, c, d):
        def image(x):
            h, j = (a, c) if x == q else (a * x + b, c * x + d)
            return h * pow(j, -1, q) % q if j % q else q

        return tuple(map(image, pts))

    G = sorted(
        {
            permute(*x)
            for x in product(range(q), repeat=4)
            if (x[0] * x[3] - x[1] * x[2]) % q and next(t for t in x if t) == 1
        }
    )
    assert len(G) == q * (q * q - 1)

    def mul(g, h):
        return tuple(g[i] for i in h)

    def conj(g, h):
        v = [0] * (q + 1)
        for i in pts:
            v[g[i]] = g[h[i]]
        return tuple(v)

    def cycle(g):
        a = [pts]
        while (b := mul(a[-1], g)) != pts:
            a.append(b)
            assert len(a) <= q + 1
        return a

    order = 1
    while len(G) % (order * ell) == 0:
        order *= ell
    if order == 1:
        return [1] + [0] * cap, [1] + [0] * cap
    m = order if ell != 2 else order // 2
    R = next(a for g in G if len(a := cycle(g)) == m)
    if ell != 2:
        # All intersections induce identity or inversion on the cyclic Sylow.
        signs = set()
        for g in G:
            action = [(i, R.index(y)) for i, x in enumerate(R) if (y := conj(g, x)) in R]
            assert all(i == j for i, j in action) or all((i + j) % m == 0 for i, j in action)
            if len(action) == m:
                signs.add(action[1][1])
        assert signs == {1, m - 1}
        fixed = [int(((i + 1) // 2) % 2 == 0) for i in range(cap + 1)]
        split = (q - 1) % ell == 0
        return fixed, fixed if split else [1] + [0] * cap
    assert m in (4, 8)
    s = next(g for g in G if g not in R and mul(g, g) == pts and conj(g, R[1]) == R[-1])
    D = R + [mul(t, s) for t in R]
    w = R[m // 2]
    assert len(set(D)) == order and all(mul(a, b) in D for a, b in product(D, repeat=2))
    # For each conjugation from an intersection into D, either an inner
    # conjugation agrees on the intersection or that intersection is elementary.
    conditions = set()
    for g in G:
        maps = {a: y for a in D if (y := conj(g, a)) in D}
        if any(all(conj(h, a) == y for a, y in maps.items()) for h in D):
            continue
        assert len(maps) in (2, 4) and all(mul(a, a) == pts for a in maps)
        a, b = (list(maps)[1:] + [pts])[:2]
        conditions.add((a, b, maps[a], maps[b]))

    def restrict(a, b, mon):
        # Degree-one reflection characters x,y. The double dihedral extension
        # z is nonsplit on the central involution only. Polarize for xy term.
        def chars(t):
            i, j = divmod(D.index(t), m)
            return i ^ (j % 2), j % 2

        vals = [(u << 1) | v for u, v in zip(chars(a), chars(b))]
        aa, bb, ab = int(a == w), int(b == w), int(mul(a, b) == w)
        vals.append(4 * aa + 2 * (aa ^ bb ^ ab) + bb)
        f = 1
        for i, e in enumerate(mon):
            for _ in range(e):
                f = poly2(f, vals[i])
        return f

    betti, edge = [], []
    for d in range(cap + 1):
        mons = []
        for j in range(d // 2 + 1):
            i = d - 2 * j
            mons += [(i, 0, j)] + ([(0, i, j)] if i else [])
        assert len(mons) == d + 1

        def column(mon, pairs):
            col = {}
            for t, (a, b, c, e) in enumerate(sorted(pairs)):
                f = restrict(a, b, mon)
                if c is not None:
                    f ^= restrict(c, e, mon)
                for j in range(d + 1):
                    if (f >> j) & 1:
                        col[t * (d + 1) + j] = 1
            return col

        base = [(w, s, None, None), (w, D[m + 1], None, None)]
        assert rank([column(z, base) for z in mons], 2) == d + 1
        mat = [column(z, conditions) for z in mons]
        n = rank(mat, 2)
        betti.append(d + 1 - n)
        # Restriction to the Sylow of the split torus.
        if (q - 1) % 4 == 0:
            assert q == 5 and sum(a == b for a, b in enumerate(R[1])) == 2
            # Both characters restrict to the same exterior class on C4.
            res = [int(i + j <= 1) for i, j, t in mons]
        else:
            g = next(a for a in D if mul(a, a) == pts and sum(i == u for i, u in enumerate(a)) == 2)
            res = [int(bool(restrict(g, pts, z))) for z in mons]
        for v, r in zip(mat, res):
            v[len(conditions) * (d + 1)] = r
        edge.append(rank(mat, 2) - n)
    return betti, edge


def complete_orbit_series(n, effective, dims, dlow, hlow, middle):
    """Compute the top coefficient from Euler. The higher ranks use the formulas described in README.md."""
    chain = dims[:2]
    length = n
    for j in range(1, n):
        length *= n - j
        if j >= 2:
            assert length % effective == 0
            chain.append(length // effective)
    assert chain[:6] == dims
    h = hlow[:3] + [middle(j) for j in range(3, n - 1)]
    assert h[:5] == hlow[:5]
    rr = [0]
    for a, b in zip(chain, h):
        rr.append(a - b - rr[-1])
    h.append(chain[-1] - rr[-1])
    assert rr[:6] == dlow and len(rr) == len(h) == n
    assert min(rr + h) >= 0 and all(t <= min(a, b) for t, a, b in zip(rr[1:], chain, chain[1:]))
    assert sum((a - b) * (-1) ** j for j, (a, b) in enumerate(zip(chain, h))) == 0
    print("  orbit polynomial coefficients", h, "all differential ranks", rr)


def binary_orbit_series(s, p, n, dims, rr, h):
    def middle(i):
        if s == "O":  # only i=3,4 before the top
            return h[i]
        if p == 2:
            # Invariants on F2[x,y] under the C3 normalizer, diagonalized over F4.
            return sum((2 * j - i) % 3 == 0 for j in range(i + 1))
        if s == "T":
            return int(p == 3)
        assert s == "I"
        return int((i - (2 if p == 5 else 0)) % 4 in (0, 3))

    complete_orbit_series(n, dict(T=12, O=24, I=60)[s], dims, rr, h, middle)


def pgl_rows(q):
    # Coordinates q=infinity, a=(a,1), q=(1,0).
    def bracket(x, y):
        return 1 if x == q else -1 if y == q else x - y

    def canon(t):
        if len(t) <= 3:
            return (q, 0, 1)[: len(t)]
        a, b, c = t[:3]
        return (q, 0, 1) + tuple(
            bracket(x, b) * bracket(c, a) * pow(bracket(x, a) * bracket(c, b), -1, q) % q
            for x in t[3:]
        )

    reps, idx, ds = config(q + 1, canon)
    dims = list(map(len, reps))
    assert dims == [1, 1, 1, q - 2, (q - 2) * (q - 3), (q - 2) * (q - 3) * (q - 4)]
    for a, b in permutations(range(2, q), 2):
        col = Counter()
        for i in range(5):
            z = [q, 0, 1, a, b]
            z.pop(i)
            col[canon(tuple(z))[-1]] += (-1) ** i
        val = lambda x, y: x * pow(y, -1, q) % q
        # First three deleted coordinates send (infty,0,1,a) appropriately.
        alt = [val(a * (b - 1), b * (a - 1)), val(b - 1, a - 1), val(b, a), b, a]
        target = Counter()
        for i, x in enumerate(alt):
            target[x] += (-1) ** i
        assert nz(target) == nz(col)
        # Invert every generator, then put x=1/a and y=1/b.
        x, y = val(1, a), val(1, b)
        assert [val(1, t) for t in reversed(alt)] == [
            x,
            y,
            val(y, x),
            val(1 - a, 1 - b),
            val(1 - x, 1 - y),
        ]
    for ell in (2, 3, 5, 7):
        if q == ell:
            continue
        rr, h = page(dims, ds, ell)
        upper = []
        for t in range(1, 5):
            if (q - 1) % ell:
                upper.append([0, 0])
            else:
                # Two inclusions of the pointwise pair stabilizer differ by inversion.
                a = (-1) ** ((t + 1) // 2) - 1
                upper.append(page([1, 1], [[{}], [{0: a}]], ell)[1])
        bg, edge = stable_pgl(q, ell)
        if ell == 2:
            assert bg[:5] == [1, 1, 2, 3, 3] and edge[:5] == [1] * 5
            assert h[:5] == [1, 0, 0, 1, 1]
            assert all(v == [1, 1] for v in upper)
            assert [h[i] + int(i >= 1) + int(i >= 2) for i in range(5)] == bg[:5]
            print(f"PGL2(F{q}) ell=2 BG(0..4)={bg[:5]}, all higher ranks touching total <=4 zero")
        else:
            # Stable elements for the torus Sylow (odd cross characteristic).
            # If split, H4 is detected on column zero and d4 must kill (1,3).
            divides = int((q * q - 1) % ell == 0)
            split = int((q - 1) % ell == 0)
            assert bg[:5] == [1, 0, 0, divides, divides]
            assert edge[:5] == [1, 0, 0, split, split]
            assert h[:5] == [1, 0, 0, divides - split, divides - split]
            assert h[5] >= split
            assert all(x == [0, 0] for x in upper[:2])
            assert upper[2:] == [[split, split]] * 2
            assert [h[3] + upper[2][0], h[4] + upper[3][0] + upper[2][1] - split] == [divides] * 2
            print(f"PGL2(F{q}) ell={ell} BG(0..4)={[1, 0, 0, divides, divides]} d4 rank={split}")

        def middle(j):
            if ell == 2:
                return bg[j] - 2
            return bg[j - 2] if (q - 1) % ell == 0 else bg[j]

        complete_orbit_series(q + 1, q * (q * q - 1), dims, rr, h, middle)
        print(f"  q={q} ell={ell} E1={dims} d1={rr} orbit H(0..4)={h[:-1]} upper E2={upper}")


def finite_checks():
    top()
    for s in "TOI":
        G = binary(s)
        if s != "O":
            q = 3 if s == "T" else 5
            H = finite_SL(q)
            check_iso(G, H)
            print(f"SL2(F{q}) = 2{s}, every product verified")
        n, reps, d, higher = orbit_data(G, s)
        dims = list(map(len, reps))
        assert abelian_order(G) == dict(T=3, O=2, I=1)[s]
        for p in (2, 3, 5):
            rr, hh = page(dims, d, p)
            print(f"2{s} ell={p} BG(0..12)={periodic(G, p)}")
            binary_orbit_series(s, p, n, dims, rr, hh)
            print("  orbit E1, d1, H(0..4)", dims, rr, hh[:-1])
            # Period four in vertical degree. Columns 0..5 retained for Euler checks.
            # In characteristic two both positive even rows equal the base row.
            ans = []
            for i in range(1, 5):
                sizes, cols = higher(p, i)
                if i and cols == d and sizes == dims:
                    result = rr, hh
                else:
                    result = page(sizes, cols, p)
                ans.append((sizes, result[0], result[1][:-1]))
            if p == 2:
                assert ans[3] == ans[1]
            else:
                for i in range(1, 5):
                    assert higher(p, i) == higher(p, i + 4)
            if all(not sum(sizes) for sizes, _, _ in ans):
                assert periodic(G, p)[:5] == hh[:5]
            print("  positive rows E1,d1,E2 (q=1,2,3,4)", ans)
    for q in (5, 7, 11):
        pgl_rows(q)


# A second construction by merging consecutive blocks of two flags.


def clean(x):
    return {i: a for i, a in x.items() if a}


def axpy(x, c, y):
    for j, a in y.items():
        x[j] = x.get(j, 0) + c * a
        if not x[j]:
            del x[j]


def act(m, x):
    y = {}
    for j, a in x.items():
        axpy(y, a, m[j])
    return y


def unit_rank(vectors):
    """Unimodular pivot operations only. A nontrivial remainder is a failure."""
    rows = [dict(v) for v in vectors if v]
    r = 0
    while rows:
        i, k = next((i, k) for i, x in enumerate(rows) for k, c in x.items() if abs(c) == 1)
        x = rows.pop(i)
        for y in rows:
            if k in y:
                axpy(y, -y[k] * x[k], x)
        rows = [y for y in rows if y]
        r += 1
    return r


class Span:
    def __init__(self, p):
        self.p = p
        self.b = {}

    def reduce(self, x):
        p = self.p
        v = {i: c % p for i, c in x.items() if c % p}
        while v:
            i = max(v)
            if i not in self.b:
                break
            c = v[i]
            for j, w in self.b[i].items():
                val = (v.get(j, 0) - c * w) % p
                if val:
                    v[j] = val
                else:
                    v.pop(j, None)
        return v

    def add(self, x):
        v = self.reduce(x)
        if v:
            i = max(v)
            h = pow(v[i], -1, self.p)
            self.b[i] = {j: h * w % self.p for j, w in v.items()}


# Each cell of a contingency matrix stores the number of unmarked vectors,
# number of marked vectors, and number of distinguished 2-blocks.
def trans(m):
    return tuple(zip(*m))


def trdual(m):
    return tuple(tuple(reversed(w)) for w in reversed(trans(m)))


def merg(m, i):
    z = tuple(tuple(a + b for a, b in zip(u, v)) for u, v in zip(m[i], m[i + 1]))
    return m[:i] + (z,) + m[i + 2 :]


def matrix_orbits(n, marks, exception):
    cells = [set() for _ in range(2 * n - 1)]
    for a, b in product(range(1, n + 1), repeat=2):
        places = range(a * b)
        for entries in combinations_with_replacement(places, n):
            if len(set(i // b for i in entries)) != a or len(set(i % b for i in entries)) != b:
                continue
            cnt = Counter(entries)
            if exception:
                options = [((), j) for j, w in cnt.items() if w == 2]
            else:
                options = [(u, None) for u in set(combinations(entries, marks))]
            for u, j in options:

                def f(i):
                    return (cnt[i] - u.count(i), u.count(i), int(i == j))

                cells[a + b - 2].add(tuple(tuple(f(i * b + h) for h in range(b)) for i in range(a)))
    return cells


def matrices(n, marks=0, exception=False):
    cells = matrix_orbits(n, marks, exception)
    maps = {}
    dual = {}
    for p, plane_L in enumerate(cells):
        for m in plane_L:
            i, j = len(m) - 1, len(m[0]) - 1
            dual[m] = (trdual(m), (-1) ** (i * (i - 1) // 2 + j * (j - 1) // 2 + i * j))
            bd = Counter()
            for t in range(p):
                f = merg(m, t) if t < i else trans(merg(trans(m), t - i))
                if exception and any(w and a + b != 2 for row in f for a, b, w in row):
                    continue
                assert f in cells[p - 1]
                bd[f] += (-1) ** t
            maps[m] = clean(bd)

    def flip(v):
        return {dual[m][0]: a * dual[m][1] for m, a in v.items()}

    for m, d in maps.items():
        assert not act(maps, d)
        assert flip(flip({m: 1})) == {m: 1}
        assert flip(d) == act(maps, flip({m: 1}))
    c = [len(plane_L) for plane_L in cells]
    r = [unit_rank([maps[m] for m in plane_L]) for plane_L in cells]
    h = [a - b - d for a, b, d in zip(c, r, r[1:] + [0])]
    print("contingency", n, marks, exception, "E1", c, "rank", r, "E2", h)
    if exception:
        assert c == [0, 4, 4, 0, 0] and r == [0, 0, 3, 0, 0]
        assert h == [0, 1, 1, 0, 0]
        left = {m for m in cells[1] if len(m) == 2}
        right = cells[1] - left
        assert len(left) == len(right) == 2
        assert {frozenset(maps[e]) for e in cells[2]} == {
            frozenset((u, v)) for u, v in product(left, right)
        }
        assert all(dual[u][0] in right for u in left)
        assert all(sorted(maps[e].values()) == [-1, 1] for e in cells[2])
        assert len({frozenset(maps[e]) for e in cells[2]}) == 4
        assert all(dual[v][1] == 1 and dual[v][0] != v for v in cells[1])
        # Compare Dv-v to the integral incidence span along paths.
        edges = [maps[e] for e in cells[2]]
        for v in cells[1]:
            diff = {v: -1, dual[v][0]: 1}
            assert any(
                act(dict(enumerate(edges)), dict(enumerate(t))) == diff
                for t in product((-1, 0, 1), repeat=4)
            )
    else:
        assert h == [0] * (2 * n - 2) + [1]
    return maps


def det3(v):
    a, b, c = v
    return sum(
        a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] - b[(i + 2) % 3] * c[(i + 1) % 3]) for i in range(3)
    )


def vec(u, v, c=1):
    return tuple(x + c * y for x, y in zip(u, v))


def scale(c, v):
    return tuple(c * x for x in v)


origin = (0, 0, 0)


def plane_C(B):
    a, b, c = B
    return B, (vec(a, b, -1), vec(b, c, -1), c)


def plane_L(B):
    a, b, c = B
    return (a, vec(a, b), vec(vec(a, b), c)), B


# Finite projective geometry using sets of points. No normal-vector or cross-product rules.
class Plane:
    def __init__(self, q):
        self.q = q
        self.lines = sorted({self.pt(x) for x in product(range(q), repeat=3) if any(x)})
        self.horiz = frozenset(x for x in self.lines if x[2] == 0)
        self.opp = [
            (x, self.join(x, r))
            for x in self.lines
            if x not in self.horiz
            for r in self.horiz
            if r != E[0]
        ]
        assert len(self.opp) == q**3 and len(set(self.opp)) == q**3
        self.num = {f: i for i, f in enumerate(self.opp)}

    def pt(self, x):
        u = pow(next(t for t in x if t % self.q), -1, self.q)
        return tuple(t * u % self.q for t in x)

    @lru_cache(None)
    def join(self, x, y):
        assert x != y
        return frozenset([y] + [self.pt(vec(x, y, j)) for j in range(self.q)])

    @lru_cache(None)
    def flags(self, B):
        u = tuple(self.pt(x) for x in B)
        assert u[2] not in self.join(*u[:2])
        return {
            (x, self.join(x, y)): 1 if z == u[(u.index(x) + 2) % 3] else -1
            for x, y, z in permutations(u)
        }

    def pair(self, AB):
        A, B = AB
        return {(f, g): s * t for f, s in self.flags(A).items() for g, t in self.flags(B).items()}

    def reduced(self, A):
        return {self.num[f]: s for f, s in self.flags(A).items() if f in self.num}

    def tensor(self, A, B):
        l = self.reduced(A)
        r = self.reduced(B)
        return {i * self.q**3 + j: s * t for i, s in l.items() for j, t in r.items()}

    def perp(self, f):
        x, h = f

        def perp1(x):
            return frozenset(
                y for y in self.lines if sum(i * j for i, j in zip(x, y)) % self.q == 0
            )

        return next(iter(frozenset.intersection(*(perp1(t) for t in h)))), perp1(x)

    def wordlist(self, markmap):
        a, b, c = E
        P = (origin,) + E
        edges = {self.pt(vec(P[j], P[i], -1)): (i, j) for i, j in combinations(range(4), 2)}
        assert len(edges) == 6
        words = {}
        top = Counter()
        shared = []
        for (f, g), s in self.pair(plane_C(E)).items():
            x, h = f
            y, k = g
            if f == g:
                shared.append((f, s))
            if x not in k and y not in h:
                (z,) = h & k
                w = tuple(edges[i] for i in (x, z, y))
                assert w not in words
                words[w] = -s
            # Recover the relative permutation from all four intersection dimensions.
            h1 = (frozenset(), frozenset({x}), h, frozenset(self.lines))
            h2 = (frozenset(), frozenset({y}), k, frozenset(self.lines))
            d = [
                [{0: 0, 1: 1, self.q + 1: 2, len(self.lines): 3}[len(u & v)] for v in h2]
                for u in h1
            ]
            blocks = {
                (i, j)
                for i, j in product(range(1, 4), repeat=2)
                if d[i][j] - d[i - 1][j] - d[i][j - 1] + d[i - 1][j - 1] == 1
            }
            assert len(blocks) == 3
            for m in blocks:

                def tag(t):
                    return (int(t in blocks and m != t), int(t == m), 0)

                M = tuple(tuple(tag((i, j)) for j in range(1, 4)) for i in range(1, 4))
                top[M] += s
        assert shared == [((c, self.join(b, c)), 1)]
        assert len(words) == 15 and sum(words.values()) == 1
        assert not act(markmap, clean(top))
        diag = [v for M, v in top.items() if all(sum(M[i][i]) == 1 for i in range(3))]
        assert diag == [1, 1, 1]
        # Reverse annihilator plus tensor interchange on actual flags.
        B = (vec(vec(a, b), c), vec(a, b), a)
        assert {
            (self.perp(g), self.perp(f)): s for (f, g), s in self.pair(plane_C(E)).items()
        } == self.pair(plane_C(B))
        for fn, right in [(plane_C, (E, (a, vec(b, c, -1), c))), (plane_L, ((a, b, vec(b, c)), E))]:
            res = {}
            for t in (E, (b, a, c), (b, c, a)):
                axpy(res, 1, self.pair(fn(t)))
            assert res == self.pair(right)
        return words

    def products(self):
        # Use actual flag pairs restricted to opposite chambers, not the symbol matrix.
        lines = self.lines
        q = self.q
        planes = {self.join(x, y) for x, y in combinations(lines, 2)}
        cols = []
        for H in planes:
            z, *points = sorted(H)
            for x in set(lines) - H:
                for u, v in product(points, repeat=2):
                    cols.append(self.tensor((x, u, z), (x, v, z)))
        assert len(cols) == len(lines) * q**4
        triples = sum(z not in self.join(x, y) for x, y, z in combinations(lines, 3))
        aff = [x for x in lines if x[-1]]
        aff = [tuple(t * pow(x[2], -1, q) % q for t in x) for x in aff]
        extra = [self.tensor(*plane_C(t)) for t in permutations(aff, 3) if det3(t) % q]
        for p in (2, 3, 5):
            B = Span(p)
            for z in cols:
                B.add(z)
            assert len(cols) - len(B.b) == 2 * triples
            rank = len(B.b)
            for z in extra:
                B.add(z)
            assert len(B.b) == q**6
        print("actual products", q, len(cols), "rank", rank, "normalized + products", q**6)


# Weighted paths, not an inverse matrix or recursion on the deletion identity.
def tree_test(T):
    P = (origin,) + E
    tab = {}
    for w, s in T.items():
        cols = [vec(P[j], P[i], -1) for i, j in w]
        assert abs(det3(cols)) == 1
        # The edge coefficients of the unique oriented path 0->1.
        coeffs = [
            r
            for r in product((-1, 0, 1), repeat=3)
            if tuple(sum(t * x for t, x in zip(r, col)) for col in zip(*cols)) == E[0]
        ]
        (r,) = coeffs
        first = scale(r[0], cols[0])
        second = vec(first, cols[1], r[1])
        tab.setdefault((second, first), [set(), set()])[s < 0].add(
            "".join(str(i) + str(j) for i, j in w)
        )
    a, b, c = E
    assert tab == {
        (a, a): [
            {"010203", "011312", "010323", "011223"},
            {"011203", "010312", "011323", "010223"},
        ],
        (a, b): [{"021203"}, {"021223"}],
        (b, b): [{"020312"}, {"022312"}],
        (a, c): [{"031323"}, {"031312"}],
        (b, c): [{"032312"}, set()],
    }
    print("tree sign counts", [(len(l), len(r)) for l, r in tab.values()])
    # J_G in one distinguished-line orbit. Use the two adjacent differences.
    rel = []
    for pi in permutations(range(3)):
        for i in range(2):
            u = vec(E[i], E[i + 1], -1)
            t = vec(tuple(u[j] for j in pi), u, -1)
            rel.append(clean({0: t[0], 1: -t[2]}))
    assert unit_rank(rel) == 2


def full_symbol_test(T, q):
    """An independent quotient test. Work after scaling. Field q prime, coefficients F_2.
    Include *only* the rotation, shuffle and specified decomposition rows plus X(1,1,1).
    Do not assume inversion, repeated point reduction or vanishing on squares.
    """
    assert q > 2  # Rotation is imposed from the algebraic closure, including at q=3.

    def key(t):
        a = pow(next(v for v in t if v % q), -1, q)
        return tuple(x * a % q for x in t)

    def eqn(x, y):
        A, B = (0,) + x, (0,) + y
        r = Counter({key(A[1:]): 1})
        r[key(B[1:])] -= 1
        z = []
        for w, s in T.items():
            if any((B[j] - B[i]) % q == 0 for i, j in w):
                continue
            t = tuple((A[j] - A[i]) * pow(B[j] - B[i], -1, q) % q for i, j in w)
            z.append(t)
            r[key(t)] -= s
        return clean(r), z

    def L3(z):
        return (0, z % q, 1)

    def row(t):
        return {key(t): 1}

    F = Span(2)
    F.add(row((1, 1, 1)))
    triples = sorted({key(t) for t in product(range(q), repeat=3) if any(t)})
    for a, b, c in triples:
        F.add(Counter(map(key, [(a, b, c), (b, a, c), (b, c, a)])))
        F.add(Counter(map(key, [(a, b, c), (-c, a - c, b - c)])))
    for c in range(2, q):
        b = pow(1 - c, -1, q)
        y = -pow(c, -1, q) % q
        a = (1 - b) % q
        e1, z1 = eqn((1, 0, 1), (1, c, 0))
        e2, z2 = eqn((1, a, a), (1, b, 0))
        assert len(z1) == len(z2) == 6
        assert z1.count((1, b, y)) >= 1 and z2.count((1, b, y)) >= 1
        # Pick out the named *ordered* word, even when other terms degenerate.
        w1 = ((0, 1), (1, 2), (2, 3))
        w2 = ((0, 1), (1, 3), (1, 2))
        live = [w for w in T if (0, 3) not in w]
        assert z1[live.index(w1)] == z2[live.index(w2)] == (1, b, y)
        check = dict(e1)
        axpy(check, 1, row((1, b, y)))
        axpy(check, 1, row(L3(c)))
        assert not F.reduce(check)
        v = dict(e1)
        axpy(v, 1, e2)
        axpy(v, 1, row(L3(c * c)))
        assert not F.reduce(v)
    # Adjoin only the six-term specialization, then test generation via actual rank.
    for a, b in product(range(q), range(2, q)):
        r, z = eqn((1, a, a), (1, b, 0))
        assert len(z) == 6
        F.add(r)
    before = len(triples) - len(F.b)
    for c in range(1, q):
        F.add(row(L3(c)))
    assert len(F.b) == len(triples)
    print(
        "F2 coefficient, base",
        q,
        "tested",
        q - 2,
        "squares including c=-1, quotient before all L3",
        before,
    )


def lift3(T, q=23):
    # Test consequences of the proved sign and decomposition identities on projective
    # parameters. This is a quotient test and makes no assertion on finite GL groups.
    if q == 32:
        # F_2[x]/(x^5+x^2+1). Check the full nonzero cycle.
        exp = [1]
        for _ in range(31):
            u = exp[-1] << 1
            exp.append(u ^ 37 if u & 32 else u)
        assert exp[-1] == 1 and set(exp) == set(range(1, q))
        log = {x: i for i, x in enumerate(exp[:-1])}
        sub = lambda a, b: a ^ b
        div = lambda a, b: exp[(log[a] - log[b]) % 31] if a else 0
        add = sub
    else:
        sub = lambda a, b: (a - b) % q
        add = lambda a, b: (a + b) % q
        div = lambda a, b: a * pow(b, -1, q) % q

    def key(t):
        a = next(ti for ti in t if ti)
        return tuple(div(x, a) for x in t)

    def generic(x):
        return len(set((0,) + x)) == 4

    allx = (
        [(1, a, b) for a, b in product(range(q), repeat=2)]
        + [(0, 1, b) for b in range(q)]
        + [(0, 0, 1)]
    )
    pool = [(0,) + x for x in allx if generic(x)]
    # First lift duality on each generic triple, evaluating along paths.
    paths = {}
    for w in T:
        for coeff in product((-1, 0, 1), repeat=3):
            chain = Counter()
            for a, (i, j) in zip(coeff, w):
                chain[j] += a
                chain[i] -= a
            if clean(chain) == {0: -1, 1: 1}:
                paths[w] = coeff
                break
    F = Span(3)
    for X in pool:
        row = Counter([X[1:]])
        for w, s in T.items():
            t = 0
            prefix = []
            for (i, j), a in zip(w, paths[w]):
                if a:
                    t = add(t, sub(X[j], X[i]) if a == 1 else sub(X[i], X[j]))
                prefix.append(t)
            row[key(tuple(reversed(prefix)))] += s
        assert clean(row) == {X[1:]: 2}
        F.add(row)
    assert len(F.b) == len(pool)
    for y in allx:
        Y = (0,) + y
        available = {(i, j): sub(Y[j], Y[i]) for i, j in combinations(range(4), 2) if Y[i] != Y[j]}
        for X in pool:
            t = {e: div(sub(X[e[1]], X[e[0]]), w) for e, w in available.items()}
            if 0 not in t.values() and len(set(t.values())) == len(t):
                break
        else:
            raise AssertionError(y)
        row = Counter([X[1:]])
        row[y] -= 1
        for w, s in T.items():
            if set(w) <= t.keys():
                z = tuple(t[e] for e in w)
                assert generic(z)
                row[key(z)] -= s
        F.add(row)
    assert len(F.b) == len(allx)
    print("coefficient 3, base", q, "generic relations", len(pool), "full rank", len(F.b))


def cyclic(ell):
    # Normalized integral chains, identity slots removed.
    def bd(c):
        v = Counter()
        for t, m in c.items():
            terms = (
                [t[1:]]
                + [t[:j] + ((t[j] + t[j + 1]) % ell,) + t[j + 2 :] for j in range(len(t) - 1)]
                + [t[:-1]]
            )
            for i, u in enumerate(terms):
                if 0 not in u:
                    v[u] += (-1) ** i * m
        return clean(v)

    z = {(i, 1): 1 for i in range(1, ell)}
    assert bd(z) == {(1,): ell}
    z4 = {t + u: 1 for t, u in product(z, repeat=2)}
    y = {(1,) + t: 1 for t in z}
    assert bd(z4) == {t: ell for t in y}
    assert not bd(y)

    def cup(a, b):
        return (a + b) // ell

    assert sum(cup(*t) for t in z) == 1
    assert -sum(cup(*t[:2]) * cup(*t[2:]) for t in z4) == -1


def lattice(cap=512):
    """Auxiliary lower bound with improved cell degrees only in ranks 1 to 3."""

    def cell(m):
        return 2 * m + (m <= 3)

    # min-plus closure over *all* partitions into one or more proposed cells
    floor = [0]
    new = []
    for m in range(1, cap + 1):
        floor.append(min(cell(a) + floor[m - a] for a in range(1, m + 1)))
        assert all(cell(m) <= 2 * (m - b) + cell(b) for b in range(1, m + 1))
        assert 4 * (floor[m] - 1) >= 7 * m
        dmax = (7 * m - 1) // 4
        for s in range(1, m + 1):
            dleft = dmax + 1 - floor[s]
            assert dleft < dmax and 4 * dleft < 7 * (m - s)
        new.extend((m, d) for d in range((5 * m + 2) // 3, dmax + 1))
    assert floor[1:7] == [3, 5, 7, 8, 10, 12]
    assert new[:4] == [(3, 5), (6, 10), (7, 12), (9, 15)]
    assert [(n, (5 * (n + 1) - 1) // 3 - 1, (7 * (n + 1) - 1) // 4 - 1) for n in (2, 5, 6, 9)] == [
        (2, 3, 4),
        (5, 8, 9),
        (6, 10, 11),
        (9, 15, 16),
    ]
    print(
        "Restricted cell calculation (ranks 1 to 3 improved)",
        floor[1:11],
        "first gains",
        new[:9],
        "checked ranks through",
        cap,
    )


def menet():
    """Independent eight-point model. z=omega, order 3. D of order 12.
    The two digests compare normalized *mathematical data* with the public deposit.
    Each hash input is repr(sorted((tuple of pairs of reduced fraction strings, sign))).
    No archive access is needed at run time.
    """
    from fractions import Fraction
    from hashlib import sha256
    from itertools import permutations

    S = [None, (0, 0), (1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]
    rot = (0, 1, 3, 4, 2, 6, 7, 5)
    inv = (1, 0, 2, 4, 3, 5, 7, 6)
    neg = (0, 1, 5, 6, 7, 2, 3, 4)
    I = tuple(range(8))

    def send(g, w):
        return tuple(g[i] for i in w)

    A = (I, rot, send(rot, rot))
    reps = (I, inv, neg, send(neg, inv))
    D = tuple(send(a, b) for a in A for b in reps)
    assert len(set(D)) == 12 and all(send(g, h) in D for g, h in product(D, repeat=2))

    def canonical(w, G):
        return min(send(g, w) for g in G)

    def boundary(v, G):
        r = Counter()
        for w, c in v.items():
            for j in range(len(w)):
                r[canonical(w[:j] + w[j + 1 :], G)] += (-1) ** j * c
        return clean(r)

    F = {}
    for pre, s in [((0, 1, 2, 4), 1), ((0, 2, 4, 3), 1), ((2, 3, 1, 0), -1), ((2, 3, 4, 0), -1)]:
        for t in permutations((5, 6, 7)):
            F[pre + t] = s * (-1) ** sum(x > y for x, y in combinations(t, 2))
    b = boundary(F, D)
    assert len(b) == 36 and set(b.values()) == {-3, 3}
    Z = {w: c // 3 for w, c in b.items()}
    assert not boundary(Z, D)

    # Recompute cross ratios over Q[w]/(1+w+w^2).
    def mul(x, y):
        a, b = x
        c, d = y
        return a * c - b * d, a * d + b * c - b * d

    def wedge(x, y):
        if x is None:
            return 1, 0
        if y is None:
            return -1, 0
        return x[0] - y[0], x[1] - y[1]

    def normalized(t):
        a, b, c, *tail = [S[i] for i in t]

        def single(x):
            num = mul(wedge(x, b), wedge(c, a))
            u, v = mul(wedge(x, a), wedge(c, b))
            return tuple(str(Fraction(j, u * u - u * v + v * v)) for j in mul(num, (u - v, -v)))

        return tuple(map(single, tail))

    def digest(v):
        data = sorted((normalized(t), s) for t, s in v.items())
        assert len(set(t for t, _ in data)) == len(v)
        assert all(normalized(send(g, t)) == normalized(t) for t in v for g in D)
        return sha256(repr(data).encode()).hexdigest()

    assert digest(Z) == "6b8b420b0db66bb75c24baf733d1dcb529ec078870a4bb477caae9757ab1d6d0"
    assert digest(F) == "7371e5ab3d12e22de31b99cda29d0b2e435fa39f338d2ce77749dc5940445770"

    def detect(t):
        if 0 not in t or 1 not in t or t.index(0) > t.index(1):
            return 0
        a, b, c, d = ((x - 2) % 3 for x in t if x >= 2)
        return (
            (-1) ** (t.index(0) + t.index(1) - 1)
            * ((b - a) % 3)
            * (((c - b) % 3 + (d - c) % 3) // 3)
        )

    for t in permutations(I, 7):
        assert sum((-1) ** i * detect(t[:i] + t[i + 1 :]) for i in range(7)) % 3 == 0
    transfer = Counter()
    ev = []
    for g in reps:
        ev.append(sum(s * detect(send(g, t)) for t, s in Z.items()))
        for t, s in Z.items():
            u = send(g, t)
            assert detect(u) == detect(send(rot, u))
            transfer[canonical(u, A)] += s
    assert not boundary(transfer, A) and ev == [-2] * 4
    # Actual normalized bar boundaries over F_3. Check the generator in C3 and its
    # cube-subgroup image in C9 against every column of the two boundary maps.
    for n in (3, 9):
        B = Span(3)
        for a, b, c, d in product(range(1, n), repeat=4):
            bd = Counter()
            faces = (
                (b, c, d),
                ((a + b) % n, c, d),
                (a, (b + c) % n, d),
                (a, b, (c + d) % n),
                (a, b, c),
            )
            for i, t in enumerate(faces):
                if 0 not in t:
                    bd[t] += (-1) ** i
            B.add(bd)
        step = n // 3
        cycle = {(step, j * step, step): 1 for j in (1, 2)}
        assert bool(B.reduce(cycle)) == (n == 3)
    print(
        "Menet eight-point model. Boundary 3Z, both normalized lists matched, transfer evaluations",
        ev,
    )


def incidence_and_cycle_tests():
    matrices(2)
    matrices(2, 1)
    matrices(3)
    markmap = matrices(3, 1)
    matrices(3, 2)
    matrices(3, exception=True)
    seen_words = None
    for q in (2, 3, 5, 7, 11):
        geom = Plane(q)
        words = geom.wordlist(markmap)
        assert words == {w: s for s, w in T}
        if seen_words is not None:
            assert words == seen_words
        seen_words = words
        if q <= 3:
            geom.products()
    tree_test(seen_words)
    for q in (3, 5, 7, 11, 13, 17, 29):
        full_symbol_test(seen_words, q)
    lift3(seen_words)
    lift3(seen_words, 32)
    for ell in (2, 3, 5, 7, 11, 13, 17, 19):
        cyclic(ell)
    lattice()
    menet()


# General signed trees, divisor tensors and projective chains.
cache = lru_cache(maxsize=None)
rng = Random(102794)


@cache
def shuffle(a, b):
    if not a or not b:
        return (a + b,)
    return tuple((a[0],) + z for z in shuffle(a[1:], b)) + tuple(
        (b[0],) + z for z in shuffle(a, b[1:])
    )


def edge(i, j):
    return (i, j) if i < j else (j, i)


@cache
def signed_trees(points):
    # Head held fixed. A signed deletion appends one edge.
    if len(points) == 1:
        return {(): 1}
    out = Counter()
    for i in range(1, len(points)):
        j = (i + 1) % len(points)
        for k, sign in ((i, 1), (j, -1)):
            if k != 0:
                for w, c in signed_trees(points[:k] + points[k + 1 :]).items():
                    out[w + (edge(points[i], points[j]),)] += c * sign
    return clean(out)


def tree(n):
    return signed_trees(tuple(range(n + 1)))


def forest(word):
    # Components describe the span of these graphic lines, in every characteristic.
    blocks = []
    for e in word:
        a = set(e)
        for b in blocks[:]:
            if a & b:
                assert len(a & b) == 1
                a.update(b)
                blocks.remove(b)
        blocks.append(a)
    return tuple(sorted(tuple(sorted(b)) for b in blocks))


def verify_balance(z, span):
    diff = Counter()
    for w, c in z.items():
        for i in range(len(w) - 1):
            a, b = w[i : i + 2]
            key = (w[:i], span(a, b), w[i + 2 :])
            diff[key, a] -= c
            diff[key, b] += c
    assert not clean(diff)


def check_trees():
    for n in range(1, 7):
        z = tree(n)
        assert len(z) == prod(range(1, 2 * n, 2)) and sum(z.values()) == 1
        assert set(map(abs, z.values())) == {1}
        assert all(forest(w) == (tuple(range(n + 1)),) for w in z)
        verify_balance(z, lambda a, b: forest((a, b)))
        for k in range(1, n):
            left, right = tuple(range(1, k + 1)), tuple(range(k + 1, n + 1))
            a, b = Counter(), Counter()
            for w in shuffle(left, right):
                add(a, signed_trees((0,) + w))
            for u, c in signed_trees((0,) + left).items():
                for v, d in signed_trees((0,) + right).items():
                    for w in shuffle(u, v):
                        b[w] += c * d
            assert clean(a) == clean(b)
        # Antipode cancellation with multiplicities, including coincident letters.
        for w in [tuple(range(n)), (1,) * n, tuple(i % 2 for i in range(n))]:
            a = Counter()
            for i in range(n + 1):
                for v in shuffle(w[:i][::-1], w[i:]):
                    a[v] += (-1) ** i
            assert not clean(a)
    print(
        "Trees, two-slot balance, integral shuffles and antipode through rank 6:",
        [len(tree(n)) for n in range(1, 7)],
    )


def span2(b):
    a = {0}
    for x in b:
        a |= {x ^ y for y in a}
    return frozenset(a)


def apartment_pair(n):
    # Opposite full flags over F_2, retaining integer orientation.
    e = tuple(1 << i for i in range(n))
    f = tuple(e[i] ^ e[i + 1] for i in range(n - 1)) + (e[-1],)
    ps = list(permutations(range(n)))

    def flags(b):
        return [(sign(p), [span2(tuple(b[i] for i in p[:j])) for j in range(n + 1)]) for p in ps]

    out = Counter()
    for s, a in flags(e):
        for t, b in flags(f):
            if all(len(a[j] & b[n - j]) == 1 for j in range(1, n)):
                lines = tuple((a[j] & b[n + 1 - j]) - {0} for j in range(1, n + 1))
                assert all(len(x) == 1 for x in lines)
                out[tuple(next(iter(x)) for x in lines)] += s * t * (-1) ** comb(n, 2)
    return clean(out)


def f2word(basis):
    b = (0,) + basis
    return {tuple(b[i] ^ b[j] for i, j in w): c for w, c in tree(len(basis)).items()}


def flag_blocks(w):
    # Normal form order from high layers to low layers.
    return tuple(x.bit_length() for x in w)


def normal(w):
    return flag_blocks(w) == tuple(sorted(flag_blocks(w), reverse=True))


def f2section(w):
    # Canonical lift of the product indexed by a sorted word.
    result = [()]
    for i in sorted(set(flag_blocks(w)), reverse=True):
        block = tuple(x for x in w if x.bit_length() == i)
        result = [z for v in result for z in shuffle(v, block)]
    return result


def check_section_product(w, indices):
    # Evaluate (4) from the two sections. On the right expand every
    # interleaving; on the left first choose the internal orders per level.
    a = tuple(x for i, x in enumerate(w) if i in indices)
    b = tuple(x for i, x in enumerate(w) if i not in indices)
    lhs = Counter()
    choices = []
    for j in sorted(set(flag_blocks(w)), reverse=True):
        u = tuple(x for x in a if x.bit_length() == j)
        v = tuple(x for x in b if x.bit_length() == j)
        choices.append(shuffle(u, v))
    for parts in product(*choices):
        lhs.update(f2section(sum(parts, ())))
    rhs = Counter()
    for u, v in product(f2section(a), f2section(b)):
        rhs.update(shuffle(u, v))
    assert lhs == rhs and all(c == 1 for c in lhs.values())


def check_flags():
    for n in range(1, 6):
        assert apartment_pair(n) == f2word(tuple(1 << i for i in range(n)))
    print("Independent chamber-pair enumeration over F_2 through rank 5")
    for n in range(1, 5):
        good = [
            w for w in permutations(range(1, 1 << n), n) if normal(w) and len(span2(w)) == (1 << n)
        ]
        assert len(good) == 2 ** (n * (n - 1))
        # Product has a single leading sorted word. The remaining ones
        # lower at least one layer in the sorted list, without division.
        touched = 0
        patterns = set()
        for w in good:
            if flag_blocks(w) not in patterns:
                for k in range(1, n):
                    for indices in combinations(range(n), k):
                        check_section_product(w, indices)
                patterns.add(flag_blocks(w))
            b = Counter()
            for v in f2section(w):
                add(b, f2word(v))
                touched += 1
            assert b[w] == 1
            for u, c in b.items():
                if c and u != w and normal(u):
                    assert flag_blocks(u) < flag_blocks(w)
                    assert sum(flag_blocks(u)) < sum(flag_blocks(w))
            if n < 4 or rng.randrange(50) == 0:
                verify_balance(clean(b), lambda x, y: tuple(sorted((x, y, x ^ y))))
        assert touched == prod(2**n - 2**i for i in range(n))
        print(
            "Binary flag basis rank",
            n,
            "pivots",
            len(good),
            "ordered bases",
            touched,
            "level patterns",
            len(patterns),
        )


@lru_cache(maxsize=512)
def supported_trees(n, active):
    # Drop only summands having a zero tensor factor.
    return {w: c for w, c in tree(n).items() if active.issuperset(w)}


def tensor(z, letter):
    """Expand the full signed list before imposing any shuffle relations."""
    out = Counter()
    for w, c in z.items():
        if len(w) == 5:
            # Rank-five comparisons substitute five short sparse
            # vectors millions of times. Reuse the four prefix products.
            a, b, d, e, f = (letter[x].items() for x in w)
            for i, x in a:
                cx = c * x
                for j, y in b:
                    cxy = cx * y
                    for k, u in d:
                        cxyu = cxy * u
                        for r, v in e:
                            cxyuv = cxyu * v
                            for h, t in f:
                                out[i, j, k, r, h] += cxyuv * t
        else:
            for slots in product(*(letter[e].items() for e in w)):
                out[tuple(i for i, _ in slots)] += c * prod(m for _, m in slots)
    return clean(out)


def minus(*args):
    out = Counter(args[0])
    for a in args[1:]:
        add(out, a, -1)
    return clean(out)


def comparison(n, X, Y, R, missing):
    # R contains letters for the ratios and their differences.
    # Evaluate both sides of the exact (pre-shuffle-quotient) identity.
    outer = tree(n)
    edges = tuple(combinations(range(n + 1), 2))
    left, right = Counter(), Counter()
    for w, c in outer.items():
        if not missing.intersection(w):
            a = (None,) + w
            aa = {(i, j): R[frozenset((a[i], a[j]))] for i, j in edges}
            active = frozenset(e for e in edges if aa[e])
            add(left, tensor(supported_trees(n, active), aa), c)
        for split in range(n + 1):
            s = c * (-1) ** split
            if any(not Y[e] for e in w[:split]) or any(not X[e] for e in w[split:]):
                continue
            aa = tensor({w[:split][::-1]: 1}, Y)
            bb = tensor({w[split:]: 1}, X)
            for v, m in aa.items():
                for u, k in bb.items():
                    # Do not cache all one-off shuffles of formal letters.
                    for perm in shuffle(tuple(range(split)), tuple(range(split, n))):
                        right[tuple((v + u)[i] for i in perm)] += s * m * k
    assert clean(left) == clean(right), (n, missing, list(minus(left, right).items())[:3])
    return len(clean(right))


def formal(n, partition):
    # X and D are formal independent letters, with determinant letters shared
    # on the plane. A collapsed y-edge takes the actual X letter on both sides.
    edges = tuple(combinations(range(n + 1), 2))
    missing = {e for e in edges if partition[e[0]] == partition[e[1]]}
    X = {e: {("x", e): 1} for e in edges}
    Y = {
        e: X[e] if e in missing else {("y", edge(partition[e[0]], partition[e[1]])): 1}
        for e in edges
    }
    R = {frozenset((None, e)): minus(X[e], Y[e]) for e in edges if e not in missing}
    for e, f in combinations(edges, 2):
        if e in missing or f in missing:
            continue
        P = forest((e, f))
        miss = [a for a in missing if any(set(a) <= set(b) for b in P)]
        if miss:
            assert len(miss) == 1
            d = Counter(X[miss[0]])
            add(d, Y[e])
            assert Y[e] == Y[f]
        else:
            d = {("det", P): 1}
        R[frozenset((e, f))] = minus(d, Y[e], Y[f])
    return comparison(n, X, Y, R, missing)


# Small polynomials are tuples of coefficients, in increasing order.
def poly(v, p):
    v = [a % p for a in v]
    while v and v[-1] == 0:
        v.pop()
    return tuple(v)


def poly_sub(a, b, p):
    return poly(
        [
            (a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))
        ],
        p,
    )


def mul(a, b, p):
    v = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i + j] += x * y
    return poly(v, p)


def divide(a, b, p):
    assert b
    c = [0] * (len(a) - len(b) + 1)
    while a and len(a) >= len(b):
        i = len(a) - len(b)
        c[i] = a[-1] * pow(b[-1], -1, p) % p
        a = poly_sub(a, mul(b, (0,) * i + (c[i],), p), p)
    return poly(c, p), a


def linear(r, p):
    return ((-r) % p, 1)


def split(roots, p):
    f = (1,)
    for r in roots:
        f = mul(f, linear(r, p), p)
    return f


@cache
def divs(f, p):
    # Project the free divisor group onto the rational roots, with multiplicities.
    if not f:
        return {}
    d = Counter()
    for r in range(p):
        while len(f) > 1:
            q, rem = divide(f, linear(r, p), p)
            if rem:
                break
            d[r] += 1
            f = q
    return dict(d)


def differences(x, p):
    return {(i, j): poly_sub(x[j], x[i], p) for i, j in combinations(range(len(x)), 2)}


def symbol(x, p):
    return tensor(tree(len(x) - 1), {e: divs(a, p) for e, a in differences(x, p).items()})


def poly_comparison(x, y, p, quotient_bound=None):
    n = len(x) - 1
    a, b = differences(x, p), differences(y, p)
    missing = {e for e in b if not b[e]}
    assert all(a[e] or e in missing for e in a)
    X = {e: divs(v, p) for e, v in a.items()}
    Y = {e: (X[e] if e in missing else divs(b[e], p)) for e in b}
    R = {}
    active = set(a) - missing
    Q = {}
    for e in active:
        R[frozenset((None, e))] = minus(X[e], Y[e])
        if quotient_bound is not None:
            q, rem = divide(a[e], b[e], p)
            assert not rem and 0 < len(q) <= quotient_bound + 1
            Q[e] = q
            assert divs(q, p) == R[frozenset((None, e))]
    for e, f in combinations(sorted(active), 2):
        r = poly_sub(mul(a[e], b[f], p), mul(a[f], b[e], p), p)
        R[frozenset((e, f))] = minus(divs(r, p), Y[e], Y[f]) if r else {}
        if quotient_bound is not None:
            assert R[frozenset((e, f))] == divs(poly_sub(Q[e], Q[f], p), p)
    comparison(n, X, Y, R, missing)
    return tensor(tree(n), Y), Q


def check_polys():
    sizes = []
    for n in (2, 3, 4):
        sizes.append(formal(n, tuple(range(n + 1))))
        formal(n, tuple(i // 2 for i in range(n + 1)))
        formal(n, (0,) + (1,) * n)
        assert formal(n, (0,) * (n + 1)) == 0  # constant denominator tuple
    assert sizes == [12, 120, 1680]
    print("Exact tensor comparison with formal letters through rank 4, generic supports", sizes)
    cases = Counter()
    for p in [2, 3, 5, 7]:
        for n in [2, 3, 4, 5]:
            for j in range(4 if n < 5 else 1):
                d = 2 + j
                roots = [tuple(rng.randrange(p) for _ in range(d)) for i in range(n)]
                if n > 2:
                    roots[1] = (roots[0][0],) + roots[1][1:]
                    roots[2] = roots[0]
                monic = ((),) + tuple(split(row, p) for row in roots)
                chosen = {}
                for f, row in zip(monic[1:], roots):
                    chosen.setdefault(f, row[0])
                y = ((),) + tuple(linear(chosen[u], p) for u in monic[1:])
                sy, Q = poly_comparison(monic, y, p, d - 1)
                assert sy == {tuple(chosen[u] for u in monic[1:]): 1}
                cases["root"] += 1
                # Equal leading coefficients, repeated polynomials, different lower parts.
                x = list(monic)
                x[-1] = poly_sub(x[-1], (0,) * d + (1,), p)
                lead = tuple(f[d:] for f in x)
                sy, Q = poly_comparison(x, lead, p, d)
                assert not sy and all(len(q) == d + 1 and q[-1] == 1 for q in Q.values())
                cases["lead"] += 1
                # Rational ratios, including accidental proportionalities.
                x = [
                    split(tuple(rng.randrange(p) for _ in range(3)), p) + (i + 1,)
                    for i in range(n + 1)
                ]
                x = [poly(a, p) for a in x]
                y = [linear(i % p, p) if i % 2 else (1,) for i in range(n + 1)]
                if len(set(x)) == len(x):
                    poly_comparison(x, y, p)
                    cases["rational"] += 1
            # Include a derivative-zero and several inseparable input examples as algebra tests.
            for ell in [2, 3, 5]:
                for j in range(n + 1):
                    data = [poly((i,), p) for i in range(n + 1)]
                    k = (j + 1) % (n + 1)
                    data[j] = poly(data[k] + (0,) * (ell - len(data[k])) + (1,), p)
                    a = symbol(data, p)
                    assert all(m % ell == 0 for m in a.values())
                    cases["power"] += 1
    print("Polynomial and power substitutions over prime fields", dict(cases))


def check_cells():
    # Minimum degree contributed by a nonempty cell partition.
    best = [0]
    for m in range(1, 513):
        best.append(min(2 * r + 1 + best[m - r] for r in range(1, m + 1)))
        assert best[m] == 2 * m + 1
        for r in range(1, m + 1):
            assert 2 * m - best[r] < 2 * (m - r)
    assert 4 * 7 == 7 * 4 and 7 < 2 * 4 and 6 == 2 * 3
    print("Cell-degree and strict-boundary arithmetic through rank 512")


def check_scalar():
    # Common chambers and orientations of the two rank-three apartments.
    def chambers(v):
        return {
            tuple(span2(w[:j]) for j in (1, 2)): sign(p)
            for p in permutations(range(3))
            for w in [tuple(v[i] for i in p)]
        }

    a, b = chambers((1, 2, 4)), chambers((1 ^ 2, 2 ^ 4, 4))
    flag = (span2((4,)), span2((2, 4)))
    assert a.keys() & b.keys() == {flag} and a[flag] * b[flag] == 1
    for ell in (2, 3, 5, 7, 11, 13):
        bd = Counter()
        carry = 0
        for i in range(1, ell):
            bd[1] += 1
            bd[(i + 1) % ell] -= 1
            bd[i] += 1
            carry += (i + 1) // ell
        assert all(bd[i] % ell == 0 for i in range(1, ell))  # normalized bars
        assert carry == 1
        # Evaluation on the determinant need not detect the scalar at three.
        det = sum(((3 * i) % ell + 3 % ell) // ell for i in range(1, ell)) % ell
        assert det == 3 % ell
    print("Common chamber sign and normalized cyclic bar carry at 2,3,5,7,11,13")


def boundary(chain, norm=lambda w: w):
    out = Counter()
    for w, c in chain.items():
        for i in range(len(w)):
            out[norm(w[:i] + w[i + 1 :])] += (-1) ** i * c
    return clean(out)


def mod3(chain):
    return {w: c % 3 for w, c in chain.items() if c % 3}


def push(chain, fun):
    out = Counter()
    for w, c in chain.items():
        out[fun(w)] += c
    return clean(out)


def six_point():
    # Labels 0,1 are infinity and zero, then 1,w,w^2,-1,-w,-w^2.
    I = tuple(range(8))
    rot = (0, 1, 3, 4, 2, 6, 7, 5)
    neg = (0, 1, 5, 6, 7, 2, 3, 4)
    inv = (1, 0, 2, 4, 3, 5, 7, 6)

    def act(g, w):
        return tuple(g[i] for i in w)

    reps = (I, inv, neg, act(neg, inv))
    D = tuple(act(a, b) for a in (I, rot, act(rot, rot)) for b in reps)
    assert len(set(D)) == 12 and all(act(g, h) in D for g, h in product(D, repeat=2))

    def canon(w):
        return min(act(g, w) for g in D)

    F = {}
    for h, c in [((0, 1, 2, 4), 1), ((0, 2, 4, 3), 1), ((2, 3, 1, 0), -1), ((2, 3, 4, 0), -1)]:
        for t in permutations((5, 6, 7)):
            F[h + t] = c * sign(t)
    triples = boundary(F, canon)
    assert len(triples) == 36 and set(triples.values()) == {-3, 3}
    Z = {w: c // 3 for w, c in triples.items()}
    assert not boundary(Z, canon)
    # Match the signed lists in the public Menet deposit via exact normalized tails.
    from fractions import Fraction
    from hashlib import sha256

    points = (None, (0, 0), (1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1))

    def delta(x, y):
        if x is None:
            return (1, 0)
        if y is None:
            return (-1, 0)
        return (x[0] - y[0], x[1] - y[1])

    def times(z, w):
        a, b = z
        u, v = w
        return (a * u - b * v, a * v + b * u - b * v)

    def coords(word):
        a, b, c, *tail = [points[i] for i in word]
        result = []
        for x in tail:
            m = times(delta(x, b), delta(c, a))
            u, v = times(delta(x, a), delta(c, b))
            result.append(
                tuple(str(Fraction(k, u * u - u * v + v * v)) for k in times(m, (u - v, -v)))
            )
        return tuple(result)

    def digest(chain):
        entries = sorted((coords(w), c) for w, c in chain.items())
        return sha256(repr(entries).encode()).hexdigest()

    assert digest(F) == "7371e5ab3d12e22de31b99cda29d0b2e435fa39f338d2ce77749dc5940445770"
    assert digest(Z) == "6b8b420b0db66bb75c24baf733d1dcb529ec078870a4bb477caae9757ab1d6d0"

    def detect(w):
        if 0 not in w or 1 not in w or w.index(0) > w.index(1):
            return 0
        a, b, c, d = [(i - 2) % 3 for i in w if i >= 2]
        return (
            (-1) ** (w.index(0) + w.index(1) - 1)
            * ((b - a) % 3)
            * (((c - b) % 3 + (d - c) % 3) // 3)
        )

    for w in permutations(I, 7):
        assert sum((-1) ** i * detect(w[:i] + w[i + 1 :]) for i in range(7)) % 3 == 0
    T = Counter()
    values = []
    for g in reps:
        u = push(Z, lambda w: act(g, w))
        values.append(sum(detect(w) * c for w, c in u.items()))
        add(T, u)
    assert values == [-2] * 4
    print("Menet signed lists and C3 transfer evaluations", values)
    return Z, T


def check_projective_boundary(chain, target):
    """Recompute all faces in full PGL2 orbits over Q[z]/(z^6-z^3+1)."""
    from fractions import Fraction

    one = (1, 0, 0, 0, 0, 0)
    zero = (0,) * 6
    z = (0, 1, 0, 0, 0, 0)

    @cache
    def times(a, b):
        c = [0] * 11
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    c[i + j] += x * y
        for i in range(10, 5, -1):
            c[i - 3] += c[i]
            c[i - 6] -= c[i]
        return tuple(c[:6])

    roots = [one]
    for _ in range(17):
        roots.append(times(roots[-1], z))
    assert len(set(roots)) == 18 and times(roots[-1], z) == one
    # Labels 0 and 1 represent infinity and zero, respectively.
    points = [None, zero] + roots

    @cache
    def wedge(i, j):
        assert i != j
        if i == 0:
            return one
        if j == 0:
            return (-1, 0, 0, 0, 0, 0)
        return tuple(x - y for x, y in zip(points[i], points[j]))

    @cache
    def inverse_num(a):
        # Multiply the other five Galois conjugates. The denominator is the norm.
        b = one
        for power in (5, 7, 11, 13, 17):
            t = tuple(sum(a[i] * roots[(power * i) % 18][j] for i in range(6)) for j in range(6))
            b = times(b, t)
        norm = times(a, b)
        assert norm[0] and not any(norm[1:])
        return b, norm[0]

    @cache
    def ratio(x, a, b, c):
        u = times(wedge(x, b), wedge(c, a))
        v = times(wedge(x, a), wedge(c, b))
        t, d = inverse_num(v)
        return tuple(Fraction(j, d) for j in times(u, t))

    def normalize(word):
        a, b, c, *tail = word
        return tuple(ratio(x, a, b, c) for x in tail)

    goal = mod3(push(target, normalize))
    assert len(goal) == 36 and len(push(chain, normalize)) == len(chain)
    assert mod3(boundary(chain, normalize)) == goal
    print("Exact projective boundary over Q(zeta_18) verified")


def nine_fill():
    # The output certificate is an explicit seven-letter chain over F3.
    # Z maps to its indicated representatives, T to their four translates.
    Z, T = six_point()
    old = (0, 1, 2, 8, 14, 11, 17, 5)

    def embed(w):
        return tuple(old[i] for i in w)

    def move(w, h):
        return tuple(i if i < 2 else 2 + (i - 2 + 2 * h) % 18 for i in w)

    def cyclic(x, *hs):
        out = Counter()
        for h in hs:
            add(out, push(x, lambda w: move(w, h)))
        return mod3(out)

    def diff(x, h):
        return mod3(minus(cyclic(x, h), x))

    def d(x):
        return mod3(boundary(x))

    def solve(x, h, norm=False):
        # Solve (g^h-1)y=x or N_h y=x on each orbit. Fixed letters are a
        # genuine obstruction here, so their coefficients must vanish.
        out = {}
        seen = set()
        for w in x:
            if w in seen:
                continue
            orb = [move(w, j) for j in range(0, 9, h)]
            assert len(set(orb)) == len(orb)
            seen.update(orb)
            if norm:
                out[w] = x[w]
            else:
                a = 0
                for v in orb:
                    a = (a - x.get(v, 0)) % 3
                    out[v] = a
                assert not a
        out = mod3(out)
        assert x == (cyclic(out, *range(0, 9, h)) if norm else diff(out, h))
        return out

    beta = {5: mod3(push(T, embed))}
    beta[4] = solve(d(beta[5]), 3)
    beta[3] = solve(d(beta[4]), 3, True)
    beta[2] = solve(d(beta[3]), 3)
    for i in [4, 2]:
        beta[i] = cyclic(beta[i], 0, 1, 2)
    beta[1] = solve(d(beta[2]), 1, True)
    bd = d(beta[1])
    assert (bd.get((0,), 0) + bd.get((1,), 0)) % 3 == 0
    beta[1][(0, 1)] = bd.get((0,), 0)
    beta[1] = mod3(beta[1])
    beta[0] = solve(d(beta[1]), 1)
    beta[0][(0,)] = (-sum(beta[0].values())) % 3
    beta[0] = mod3(beta[0])

    def op(i, x):
        return diff(x, 1) if i % 2 else cyclic(x, *range(9))

    assert not d(beta[0])
    for i in range(1, 6):
        assert d(beta[i]) == op(i, beta[i - 1])

    def fill(x):
        # Cone each cycle at a fresh point. If every label occurs, first
        # eliminate the words missing a chosen letter by a partial cone.
        assert not d(x)
        y = Counter()
        for a in range(20):
            if not x:
                break
            u = {(a,) + w: c for w, c in x.items() if a not in w}
            add(y, u)
            x = mod3(minus(x, d(u)))
        assert not x
        return mod3(y)

    y = {}
    for i in range(6):
        z = mod3(minus(beta[i], op(i, y))) if i else beta[0]
        y = fill(z)
        assert d(y) == z
    assert all(len(w) == len(set(w)) == 7 for w in y)

    # Compare modulo D and C9 together using the dihedral order-36 action.
    def orbit(w):
        def act(i, s, r):
            if i < 2:
                return i if s == 1 else 1 - i
            return 2 + (s * (i - 2) + r) % 18

        return min(tuple(act(i, s, r) for i in w) for s in (1, -1) for r in range(18))

    z = mod3(push(push(Z, embed), orbit))
    cf = mod3(push(y, orbit))
    assert (len(y), len(cf)) == (1342, 1272)
    assert len(z) == 36 and mod3(boundary(cf, orbit)) == z
    print(
        "Direct mod-3 filling on 20 labels:",
        len(y),
        "terms,",
        len(cf),
        "dihedral orbits, boundary exactly",
        len(z),
        "terms",
    )
    check_projective_boundary(cf, push(Z, embed))
    return cf


def polynomial_descent(ell, p, fixed):
    # Only equation (9), translations and scaling. No tensor comparison or
    # divisor evaluations. Collect the reduced linear variations and check
    # membership in the shuffle span by finite linear algebra.
    assert all(p % i for i in range(2, int(p**0.5) + 1))
    n = len(fixed)
    exceptional = set()
    counts = Counter()

    def eval_at(f, t):
        return sum(c * pow(t, i, p) for i, c in enumerate(f)) % p

    @cache
    def root(f):
        if len(f) == 2:
            return (-f[0] * pow(f[1], -1, p)) % p
        for t in range(p):
            if not eval_at(f, t):
                return t
        raise ValueError((p, f))

    @cache
    def zeros(f):
        if len(f) == 2:
            return (root(f),)
        return tuple(t for t in range(p) if not eval_at(f, t))

    @cache
    def expand(x):
        counts["nodes"] += 1
        d = max(map(len, x)) - 1
        if d <= 0:
            return {}
        assert x[0] == ()
        if d >= 2 and all(len(u) == d + 1 and u[-1] == 1 for u in x[1:]):
            y = ((),) + tuple(linear(root(f), p) for f in x[1:])
        else:
            y = tuple(f[d:] for f in x)
        # Avoid a constant tuple and any zero of a retained denominator.
        # For simultaneous zeros, first test a nonzero component.
        chosen = next(a for a in x if a)
        if len(chosen) > 1:
            for t in zeros(chosen):
                if all(eval_at(a, t) == 0 for a in x):
                    exceptional.add(t)
        den = differences(y, p)
        num = differences(x, p)
        quotients = {}
        for e, v in den.items():
            if not v:
                continue
            if len(v) == 2:
                exceptional.add(root(v))
            q, rem = divide(num[e], v, p)
            assert q and not rem
            quotients[e] = q
        ans = Counter()
        if d > 1:
            add(ans, expand(y))
        for w, c in tree(n).items():
            if any(e not in quotients for e in w):
                continue
            q = tuple(quotients[e] for e in w)
            if d == 1:
                assert all(len(f) == 2 and f[1] == 1 for f in q)
                rr = tuple((-f[0]) % p for f in q)
                if len(set(rr)) == 1:
                    exceptional.add(rr[0])
                ans[rr] += c
            else:
                add(ans, expand(((),) + q), c)
        return clean(ans)

    tpow = (0,) * ell + (1,)
    # Original list has the variable slot first. Translate that slot to zero.
    x = ((),) + tuple(poly_sub(poly((i,), p), tpow, p) for i in fixed)
    z = expand(x)
    ok = [t for t in range(p) if t not in exceptional and pow(t, ell, p) not in fixed]
    u, v = next((u, v) for u, v in combinations(ok, 2) if pow(u, ell, p) != pow(v, ell, p))
    assert not {u, v} & exceptional
    blocks = defaultdict(Counter)
    for w, c in z.items():
        if c % ell:
            blocks[tuple(sorted(w))][w] = c % ell

    def reduce_mod(arr, pivots):
        arr = {w: c % ell for w, c in arr.items() if c % ell}
        while arr and min(arr) in pivots:
            t = min(arr)
            amt = arr[t]
            for w, c in pivots[t].items():
                m = (arr.get(w, 0) - amt * c) % ell
                if m:
                    arr[w] = m
                else:
                    arr.pop(w, None)
        return arr

    for group, target in blocks.items():
        pivots = {}
        for w in sorted(set(permutations(group))):
            for i in range(1, n):
                a = reduce_mod(Counter(shuffle(w[:i], w[i:])), pivots)
                if a:
                    lead = min(a)
                    m = pow(a[lead], -1, ell)
                    pivots[lead] = {w: c * m % ell for w, c in a.items()}
        assert not reduce_mod(target, pivots)
    print(
        "Direct descent",
        ell,
        p,
        fixed,
        "endpoints",
        u,
        v,
        "nodes",
        counts["nodes"],
        "words",
        len(z),
        "nonzero blocks mod ell",
        len(blocks),
    )
    return len(blocks)


def main():
    symbol_tests()
    product_relation_tests()
    mod_two_identity()
    flag_tests()
    cyclic_generator()
    incidence_and_cycle_tests()
    finite_checks()

    check_trees()
    signed_trees.cache_clear()
    shuffle.cache_clear()
    check_flags()
    shuffle.cache_clear()
    check_polys()
    assert polynomial_descent(2, 37, (0, 1, 4, 9)) == 7
    assert polynomial_descent(2, 37, (0, 1, 1, 9)) == 5
    assert polynomial_descent(3, 2539, (0, 1, 27, 216)) == 26
    assert polynomial_descent(3, 139, (0, 1, 1, 8)) == 17
    check_cells()
    check_scalar()
    nine_fill()


# Field extensions, filtration models and the next comparison kernel.
@lru_cache(None)
def edge_trees(order):
    """Integer recurrence for the signed edge words, retaining each signed term."""
    if len(order) == 1:
        return (((), 1),)
    result = []

    def leaf(i, j, sign):
        edge = tuple(sorted((order[i], order[j])))
        for word, c in edge_trees(order[:i] + order[i+1:]):
            result.append((word + (edge,), sign*c))

    leaf(len(order)-1, 0, 1)
    for i in range(1, len(order)-1):
        leaf(i, i+1, 1)
        leaf(i+1, i, -1)
    return tuple(result)


@lru_cache(None)
def word_shuffles(a, b):
    if not a or not b:
        return (a+b,)
    return (tuple((a[0],)+w for w in word_shuffles(a[1:], b)) +
            tuple((b[0],)+w for w in word_shuffles(a, b[1:])))


def check_edge_trees():
    cases = 0
    for n in range(1, 7):
        I = tuple(range(n+1))
        ts = edge_trees(I)
        assert sum(c for w, c in ts) == 1
        assert [(w, c) for w, c in ts if all(0 in e for e in w)] == [
            (tuple((0, i) for i in I[1:]), 1)]
        balances = Counter()
        for w, c in ts:
            # Leaf removal checks the unimodular tree coordinate change.
            edges = list(w)
            assert len(set(edges)) == n
            while edges:
                deg = Counter(i for e in edges for i in e)
                leaf = next(i for i in deg if i != 0 and deg[i] == 1)
                edges.remove(next(e for e in edges if leaf in e))
            for j in range(n-1):
                a, b = w[j:j+2]
                union = tuple(sorted(set(a+b)))
                plane = union if len(union) == 3 else tuple(sorted((a, b)))
                env = (w[:j], w[j+2:], plane)
                balances[env, a] -= c
                balances[env, b] += c
            cases += 1
        assert not any(balances.values())
        if n <= 5:
            for j in range(1, n):
                x, y = I[1:j+1], I[j+1:]
                check = Counter()
                for p in word_shuffles(x, y):
                    for w, c in edge_trees((0,)+p):
                        check[w] += c
                for u, a in edge_trees((0,)+x):
                    for v, b in edge_trees((0,)+y):
                        for w in word_shuffles(u, v):
                            check[w] -= a*b
                assert not any(check.values())
    print("Signed trees, balance and leaf removal:", cases, "terms. Shuffle splits through rank 5.")


@lru_cache(None)
def valuations(x):
    if not x:
        return ()
    res = []
    for p in (2, 3, 5):
        a, b = abs(x.numerator), x.denominator
        v = 0
        while a % p == 0:
            v += 1
            a //= p
        while b % p == 0:
            v -= 1
            b //= p
        if v:
            res.append((p, v))
    return tuple(res)


def tensors(letters):
    for choice in product(*letters):
        c = 1
        for p, v in choice:
            c *= v
        yield tuple(p for p, v in choice), c


def tensor_identity(x, y):
    # Check the exact integer identity BEFORE quotienting by shuffles.
    n = len(x)-1
    edges = tuple(combinations(range(n+1), 2))
    dif = lambda z: {(i, j): z[j]-z[i] for i, j in edges}
    X, Y = dif(x), dif(y)
    assert all(X[e] or not Y[e] for e in edges)
    ts = edge_trees(tuple(range(n+1)))
    err = Counter()
    for word, c in ts:
        if all(Y[e] for e in word):
            R = dif((0,)+tuple(Fraction(X[e], Y[e]) for e in word))
            for sub, s in ts:
                for label, d in tensors([valuations(R[e]) for e in sub]):
                    err[label] += c*s*d
        for i in range(n+1):
            letters = ([valuations(Y[e] or X[e]) for e in word[:i][::-1]] +
                       [valuations(X[e]) for e in word[i:]])
            for label, d in tensors(letters):
                for z in word_shuffles(label[:i], label[i:]):
                    err[z] -= c*(-1)**i*d
    assert not any(err.values()), (x, y, err.most_common(2))


def check_tensors():
    rng = Random(771220)
    cases = 0
    for n in range(1, 5):
        for i in range(45 if n < 4 else 14):
            x = tuple(rng.sample(range(-20, 30), n+1))
            y = tuple(rng.randrange(1+i % (n+2)) for _ in x)
            tensor_identity(x, y)
            tensor_identity(y, tuple(3*a-1 for a in y))
            cases += 2
    print("Integral decomposition with rational valuations:", cases, "pairs.")


# F_2[t] is represented by bit vectors, with t coded by 2.
def binary_product(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
    return r


def square(a):
    return binary_product(a, a)


def binary_divide(a, b):
    assert b
    q = 0
    while a.bit_length() >= b.bit_length():
        shift = a.bit_length()-b.bit_length()
        q ^= 1 << shift
        a ^= b << shift
    return q, a


@lru_cache(None)
def factors(a):
    """Parity vector of all monic irreducible factors, exact trial division."""
    assert a
    b = 2
    parity = set()
    while 2*(b.bit_length()-1) <= a.bit_length()-1:
        q, rem = binary_divide(a, b)
        if rem == 0:
            parity.symmetric_difference_update((b,))
            a = q
        else:
            b += 1
    if a != 1:
        parity.symmetric_difference_update((a,))
    return frozenset(parity)


def check_imperfect():
    # pi=t. Choose b,c in K=F_2(t^2), a=(t^2+bc)/(b+c).
    # Clear the common square denominator D=b+c for the input and every edge.
    K = tuple(square(i) for i in range(8))
    cases = distinct = repeated = 0
    for b, c in combinations(K, 2):
        D = b ^ c
        N = square(2) ^ binary_product(b, c)
        assert binary_product(D, 2) ^ N == binary_product(2 ^ b, 2 ^ c)
        assert not factors(D)
        assert factors(binary_product(D, 2) ^ N) == factors(2 ^ b) ^ factors(2 ^ c)
        for n in range(1, 6):
            ts = edge_trees(tuple(range(n+1)))
            for slot in range(n):
                for mode in (0, 1):
                    tail = [K[(i if mode else 0)] for i in range(n)]
                    tail[slot] = None
                    if any(binary_product(D, d) == N for d in tail if d is not None):
                        continue
                    # At t=pi every cross-edge at the moving slot is nonzero.
                    values = [binary_product(D, 2)] + [N if d is None else binary_product(D, d) for d in tail]
                    assert all(values[j] != N for j in range(n+1) if j != slot+1)
                    for i in range(1, n+1):
                        if i != slot+1:
                            assert not factors(values[i] ^ N)
                    # Divisor of the T-deformation mod 2, including all
                    # moving-to-fixed edges with an inseparable double root.
                    labels = {}
                    for i, j in combinations(range(n+1), 2):
                        if i == 0:
                            labels[i, j] = (b, c) if j == slot+1 else (tail[j-1],)
                        else:
                            if slot+1 in (i, j):
                                d = tail[(j if i == slot+1 else i)-1]
                                # D*(a + (T^2 - pi^2)/D - d) = T^2 + bc + Dd.
                                k0 = binary_product(b, c) ^ binary_product(D, d)
                                assert not k0 or not factors(k0)
                            labels[i, j] = ()
                    actual = Counter()
                    for w, sign in ts:
                        for z in product(*(labels[e] for e in w)):
                            actual[z] += sign
                    expected = Counter(tuple(x if z is None else z for z in tail)
                                       for x in (b, c))
                    assert actual == expected
                    distinct += int(len(set(values)) == n+1)
                    repeated += int(len(set(values)) != n+1)
                    cases += 1
    assert distinct and repeated
    print("Quadratic deformation over F2(t):", cases,
          "cases including", repeated, "with repeated fixed entries.")


def sparse_rank(rows, p):
    basis = {}
    for row in rows:
        row = {i: a % p for i, a in row.items() if a % p}
        while row:
            i = min(row)
            if i not in basis:
                inv = pow(row[i], -1, p)
                basis[i] = {j: (a*inv) % p for j, a in row.items()}
                break
            mul0 = row[i]
            for j, v in basis[i].items():
                t = (row.get(j, 0)-mul0*v) % p
                if t:
                    row[j] = t
                else:
                    row.pop(j, None)
    return len(basis)


def check_shuffles():
    # Compare with primitive rank in the tensor Hopf algebra: transpose
    # the reduced unshuffle coproduct computed by separate subset enumeration.
    dims = []
    for n in range(1, 8):
        words = tuple(product(range(2), repeat=n))
        rows = []
        for i in range(1, n):
            for w in words:
                rows.append(Counter(word_shuffles(w[:i], w[i:])))
        a = len(words)-sparse_rank(rows, 2)
        coproduct = []
        for w in words:
            row = Counter()
            for mask in range(1, 2**n-1):
                u = tuple(t for j, t in enumerate(w) if (mask >> j) & 1)
                v = tuple(t for j, t in enumerate(w) if not (mask >> j) & 1)
                row[u, v] += 1
            coproduct.append(row)
        assert a == len(words)-sparse_rank(coproduct, 2)
        dims.append(a)
    assert dims == [2, 3, 2, 6, 6, 11, 18]
    print("Binary shuffle quotient dimensions, lengths 1..7:", dims)


@lru_cache(None)
def hopf_words(m):
    if m == 0:
        return ((),)
    return tuple(((a, r-a),)+rest
                 for r in range(1, m+1) for a in (0, 1)
                 for rest in hopf_words(m-r))


def bar_diff(w, mode):
    # Example H=exterior(s) tensor polynomial(t), |s|=1, |t|=2.
    # mode 'bar' merges, mode 'cobar' splits with binomial coefficients.
    out = Counter()
    sign = 1
    for i, (a, b) in enumerate(w):
        if mode == "bar":
            if i+1 < len(w):
                c, d = w[i+1]
                if a+c < 2:
                    z = w[:i]+((a+c, b+d),)+w[i+2:]
                    out[z] += sign*(-1)**a
        else:
            for u in range(a+1):
                for v in range(b+1):
                    if u+v == 0 or u+v == a+b:
                        continue
                    z = w[:i]+((u, v), (a-u, b-v))+w[i+1:]
                    if z[0] != (1, 0):
                        out[z] += sign*(-1)**u*comb(b, v)
        sign *= (-1)**(a+1)
    return out


def check_hopf():
    tests = 0
    for m in range(1, 8):
        for mode in ("bar", "cobar"):
            chains = defaultdict(list)
            diff = {}
            for w in hopf_words(m):
                if mode == 'cobar' and w[0] == (1, 0):
                    continue
                letters_s = sum(a for a, b in w)
                chains[letters_s, len(w)].append(w)
                diff[w] = bar_diff(w, mode)
            for w in diff:
                square0 = Counter()
                for z, c in diff[w].items():
                    for t, d in diff[z].items():
                        square0[t] += c*d
                assert not any(square0.values())
            direction = -1 if mode == 'bar' else 1
            for p in (2, 3, 5):
                ranks = {k: sparse_rank([diff[w] for w in ws], p)
                         for k, ws in chains.items()}
                for (s, r), ws in chains.items():
                    dim = len(ws)-ranks[s, r]-ranks.get((s, r-direction), 0)
                    assert dim >= 0
                    if mode == 'cobar':
                        # Positive s is precisely the kernel of projection to L.
                        if s:
                            assert dim == 0
                    else:
                        # Tor_exterior = divided powers. Tor_polynomial = exterior.
                        assert dim == int((s == m or s == m-1) and r == m)
                    tests += 1
    print("Bar and relative cobar model over primes 2,3,5:", tests, "graded dimensions.")


def check_filtration():
    cases = 0
    for n in range(1, 129):
        h = n.bit_length()
        assert 2**(h-1) <= n < 2**h
        # Tor page: result of taking r divided-power letters and t L-letters.
        for r in range(n+1):
            for t in range(n-r+1):
                if not t and r != n:
                    continue
                minimum = 2*n+t
                if minimum <= 2*n+2 and r+t >= 3:
                    assert r > 0 and t <= 2
                if minimum <= 2*n+1 and t:
                    assert t == 1
                cases += 1
        for d in range(2*n):
            for length in range(1, n+1):
                # If the sum of nonnegative excesses is smaller
                # than the number of letters, one factor is diagonal.
                excess = d+length-2*n
                if excess >= 0:
                    assert excess < length
                    assert length >= 2*n-d
        b = n*h
        previous = 0
        for d in range(2*n):
            assert (1 << d)*(b+1) == b+1+previous
            previous += (1 << d)*(b+1)
        # A shift on an n-step decreasing filtration can persist for n-1 steps.
        start = tuple(range(n))
        for _ in range(n-1):
            start = tuple(a+1 for a in start if a+1 < n)
        assert start == (n-1,)
        assert not tuple(a+1 for a in start if a+1 < n)
    print("Tor source, cobar excess and determinant recurrences through rank 128:", cases, "lengths.")


def normalized_boundary(w, p):
    row = Counter()
    if 0 in w:
        return row
    for i in range(len(w)+1):
        if i == 0:
            z = w[1:]
        elif i == len(w):
            z = w[:-1]
        else:
            z = w[:i-1] + ((w[i-1]+w[i]) % p,) + w[i+1:]
        if 0 not in z:
            row[z] += (-1)**i
    return row


def check_carries():
    checks = 0
    for p in (2, 3, 5, 7, 11):
        for a, b, c in product(range(p), repeat=3):
            assert ((a+b)//p + ((a+b) % p+c)//p ==
                    (b+c)//p + (a+(b+c) % p)//p)
        for d in range(1, 4):
            boundary, total = Counter(), 0
            for indices in product(range(p), repeat=d):
                w = tuple(z for j in indices for z in (j, 1))
                boundary.update(normalized_boundary(w, p))
                total += int(all((j+1)//p for j in indices))
            assert total == 1 and all(a % p == 0 for a in boundary.values())
            if d == 1:
                assert +boundary == Counter({(1,): p}) and not -boundary
            if d == 2:
                assert +boundary == Counter({(1, j, 1): p for j in range(1, p)})
                assert not -boundary
            checks += 1
        # SL polynomial as a formal monomial sum even over the two-element field.
        for b in range(2, 25):
            poly = Counter()
            for i in range(b-1):
                power = [1]*(b-1)
                power[i] += 1
                poly[tuple(power)] -= 1
            assert poly[(2,)+(1,)*(b-2)] % p != 0
    print("Normalized bar cycles with carry powers:", checks, "and SL monomials through 24.")


def order(q, p):
    x = 1
    for n in range(1, p):
        x = x*q % p
        if x == 1:
            return n
    raise ValueError("not a unit")


def valuation_int(x, p):
    assert x
    n = 0
    while x % p == 0:
        x //= p
        n += 1
    return n


def check_finite():
    count = 0
    for q, p in product((2, 3, 4, 5, 7, 8, 9, 11, 16, 25, 27, 49),
                        (2, 3, 5, 7, 11, 13, 17)):
        if not q % p:
            continue
        e = order(q, p)
        weights = [pow(q, i, p) for i in range(e)]
        if e > 1:
            assert sum(weights) % p == 0
        # Single mixed coefficient is the sum over the e possible lines.
        mixed = 0
        for i, a in enumerate(weights):
            value = a
            for j, w in enumerate(weights):
                if i != j:
                    value = value*w % p
            mixed += value
        assert mixed % p
        # Reconstruct the low ranks of the stabilization cokernel algebra.
        bound = 20
        series = Counter({(0, 0): 1})
        for i in range(1, bound//e+1):
            for exterior in (False, True):
                step = 2*i*e - int(exterior)
                nxt = Counter()
                for (n, d), v in series.items():
                    top = min((bound-n)//e, (2*bound-d)//step)
                    if exterior:
                        top = min(top, 1)
                    for j in range(top+1):
                        nxt[n+e*j, d+step*j] += v
                series = nxt
        for m in range(1, bound+1):
            for d in range(2*m):
                assert series[m, d] == int(m % e == 0 and d == 2*m-1)
            if e > 1:
                h = m//e
                assert sum(valuation_int(q**i-1, p) for i in range(1, m+1)) == (
                    h*valuation_int(q**e-1, p)+valuation_int(factorial(h), p))
            if m % e == 0:
                for r in range(1, 25):
                    assert order(q**r, p) == e//gcd(r, e)
                    assert sum(pow(q, j*m, p) for j in range(r)) % p == r % p
                    count += 1
    print("Cross-characteristic finite-field rank and restriction tests:", count)



def check_finite_power():
    """Dual of the first relative equalizer, with prime powers and tower maps."""
    cases = killed = 0
    for q, ell in product((2, 3, 4, 5, 7, 9, 16, 25), (2, 3, 5, 7)):
        if q % ell == 0:
            continue
        for h in range(1, 4):
            mod = ell**h
            for m in range(1, 10):
                a = pow(q, m, mod)
                src = gcd(a-1, mod)
                ker = {v for v in range(mod) if (a-1)*v % mod == 0}
                assert ker == set(range(0, mod, mod//src))
                for r in range(1, 13):
                    b = pow(a, r, mod)
                    dst = gcd(b-1, mod)
                    N = sum(pow(a, j, mod) for j in range(r)) % mod
                    assert N*(a-1) % mod == (b-1) % mod
                    # Pullback on annihilators, dual map on quotients.
                    ker2 = [v for v in range(mod) if (b-1)*v % mod == 0]
                    assert len(ker2) == dst
                    assert N*src % dst == 0
                    assert all(N*v % mod in ker for v in ker2)
                    # Recover the image of 1 purely from paired characters.
                    image = [u for u in range(dst)
                             if all((u*v - (N*v % mod)) % mod == 0 for v in ker2)]
                    assert image == [N % dst]
                    if src > 1:
                        assert (image[0] == 0) == (N == 0)
                        if h == 1:
                            assert image[0] == r % ell
                        killed += int(image[0] == 0)
                    for s in (2, 3, 5):
                        via = N*sum(pow(b, j, mod) for j in range(s))
                        direct = sum(pow(a, j, mod) for j in range(r*s))
                        assert (direct-via) % mod == 0
                    cases += 1
    assert killed
    print("Prime-power equalizer, duality and tower maps:", cases,
          "including", killed, "zero maps from nonzero sources.")


def check_lang():
    """Test the twisted-action map on all 2 by 2 invertible matrices over F4."""
    def times(a, b):
        v = binary_product(a, b)
        return v ^ 7 if v & 4 else v  # t^2+t+1=0

    def mm(M, N):
        a, b, c, d = M
        e, f, g, h = N
        return (times(a, e) ^ times(b, g), times(a, f) ^ times(b, h),
                times(c, e) ^ times(d, g), times(c, f) ^ times(d, h))

    def phi(M):
        return tuple(times(x, x) for x in M)

    def det(M):
        a, b, c, d = M
        return times(a, d) ^ times(b, c)

    def inv(M):
        a, b, c, d = M
        s = times(det(M), det(M))
        return tuple(times(s, x) for x in (d, b, c, a))

    G = [v for v in product(range(4), repeat=4) if det(v)]
    one = (1, 0, 0, 1)
    assert len(G) == 180 and sum(det(v) == 1 for v in G) == 60
    assert sum(phi(v) == v for v in G) == 6
    norm = {x: mm(x, phi(x)) for x in G}
    count = 0
    for g in G:
        z = inv(g)
        assert mm(g, z) == one and phi(phi(g)) == g
        for x in G:
            y = mm(mm(g, x), phi(z))
            assert norm[y] == mm(mm(g, norm[x]), z)
            count += 1
    print("Twisted-conjugation norm identity for GL2(F4):", count, "pairs.")


def check_characteristic():
    # Minimum number of p-powers summing to zero in Z/(p^f-1).
    # Test by iterating reachable residues, independently of cyclic carries.
    from collections import deque
    cases = 0
    for p in (2, 3, 5, 7):
        for f in range(1, 11):
            n = p**f - 1
            if n > 15000:
                break
            costs = {}
            queue = deque([(0, 0)])
            steps = [p**i for i in range(f)]
            while queue and 0 not in costs:
                x, dist = queue.popleft()
                for s in steps:
                    y = (x+s) % n
                    if y not in costs:
                        costs[y] = dist+1
                        queue.append((y, dist+1))
            assert costs[0] == f*(p-1)
            cases += 1
    print("Defining-characteristic weight bounds by shortest paths:", cases, "fields.")


def check_subfield():
    # X^5 - 4X + 2, three sign changes and Eisenstein at 2.
    coeffs = (2, -4, 0, 0, 0, 1)
    assert coeffs[-1] % 2 and all(v % 2 == 0 for v in coeffs[:-1])
    assert coeffs[0] % 4 == 2
    values = [sum(c*x**i for i, c in enumerate(coeffs)) for x in range(-2, 3)]
    assert all(values) and sum(x*y < 0 for x, y in zip(values, values[1:])) == 3
    # The derivative 5X^4-4 has exactly two real roots.
    assert [i*a for i, a in enumerate(coeffs)][1:] == [-4, 0, 0, 0, 5]
    for n in (5, 7):
        cycle = tuple(range(1, n))+(0,)
        for gap in range(1, n):
            trans = list(range(n))
            trans[0], trans[gap] = gap, 0
            seen = set()
            todo = [tuple(range(n))]
            while todo:
                w = todo.pop()
                if w not in seen:
                    seen.add(w)
                    for generator in (cycle, trans):
                        todo.append(tuple(generator[i] for i in w))
            assert len(seen) == factorial(n)
    print("Solvable-field example: Eisenstein, signs and permutation closures in S5, S7.")


def check_next_degree():
    """Check the degree bounds and exterior signs for the next comparison kernel."""
    # Enumerate compositions after removing the zero factor B_2.
    @lru_cache(None)
    def parts(n):
        if n == 0:
            return ((),)
        return tuple((i,)+rest for i in range(1, n+1) if i != 2
                     for rest in parts(n-i))

    cases = 0
    for n in range(1, 18):
        for word in parts(n):
            assert sum((2*i+1)-1 for i in word) == 2*n
            assert (len(word) == n) == (set(word) == {1})
            if len(word) not in (1, n):
                assert any(3 <= i < n for i in word)
            cases += 1
        for j in range(n+1):
            for t in range(n-j+1):
                if not t and j != n:
                    continue
                # j divided-power letters and t positive L letters.
                if 2*n + 2*t <= 2*n + 3:
                    assert t <= 1
    assert set(parts(3)) == {(3,), (1, 1, 1)}
    assert set(parts(4)) == {(4,), (1, 3), (3, 1), (1, 1, 1, 1)}
    for ell in (2, 3, 5, 7):
        for dim in range(1, 16):
            # Primitive classes of odd degrees 3 and 7, reduced coproduct
            # of their product in a graded tensor product algebra.
            relations = []
            for i in range(dim):
                rel = Counter()
                for l, r in product((0, 1), repeat=2):
                    if l != r:
                        rel[l*dim+i] += (-1)**(3*7*int(l > r))
                relations.append(rel)
            assert sparse_rank(relations, ell) == dim
            first_order = [{i: 1} for i in range(dim)]
            assert sparse_rank(relations+first_order, ell) == 2*dim
    print("Next-degree cobar lengths and primitive product signs:", cases,
          "compositions through rank 17.")


def check_fields():
    check_edge_trees()
    check_tensors()
    check_imperfect()
    check_shuffles()
    check_hopf()
    check_filtration()
    check_carries()
    check_finite()
    check_finite_power()
    check_lang()
    check_characteristic()
    check_subfield()
    check_next_degree()


if __name__ == "__main__":
    main()
    check_fields()
    print("PASS")
