#!/usr/bin/env python3
"""Small-case checks for "A quadratic bound for lifting certificate complexity
to parity certificate complexity with the OR gadget".

Standard library only; all arithmetic is exact (integers).  Exit code 0 means
every check passed.

What this script checks (by brute force, on small instances only):

  * Lemmas 2.2, 2.3, 2.4 on every affine subspace of F_2^{2n}, n <= 3, and on
    every function f : {0,1}^n -> {0,1}, n <= 3 (Lemma 2.4), together with a
    detection-power test: the version relaxed by 1 has violations.
  * Theorem 2 (a) for every non-constant f with n <= 3, every x_0 and every
    lift z of x_0, with the same detection-power test.
  * Theorem 1 and Theorem 2 (b) for every f with n <= 3.  These instances
    cannot violate the theorems (see Remark 4.3 of PROOF.md); they are run as
    consistency checks only.  The support for Theorems 1 and 2 (b) is the
    written proof, not this script.
  * The equality examples of Remark 4.2.
  * The functions f_m of [AFS, Theorem 5.5] for m = 2 (and m = 3 with --deep):
    C(f_m) = m^2, and the explicit row certificates of Proposition 4.7 give
    C_xor(f_m o OR) <= 2m; the facts of Remark 4.5.
  * Proposition 4.6 for the AND/OR gadget MAJ_3 and every f with n <= 2;
    Corollary 4 for several gadgets and every f with n <= 2;
    Proposition 4.7 (explicit certificates) for several gadgets with m = 2
    (m = 3 on a sample with --deep).

Usage:
  python3 verify.py          # about 10-30 seconds
  python3 verify.py --deep   # adds m = 3 checks, a few minutes
"""

import itertools
import random
import sys
import time

FAILURES = []


def check(cond, msg):
    if not cond:
        FAILURES.append(msg)
        print("  FAIL:", msg)
    return cond


def popcount(v):
    return bin(v).count("1")


# ---------------------------------------------------------------------------
# Linear algebra over F_2 on bit vectors (ints)
# ---------------------------------------------------------------------------

def span(basis):
    s = {0}
    for b in basis:
        s |= {v ^ b for v in s}
    return frozenset(s)


def all_subspaces(N):
    """All linear subspaces of F_2^N, as frozensets of ints, with a basis."""
    seen = {frozenset([0]): []}
    frontier = [frozenset([0])]
    while frontier:
        nxt = []
        for S in frontier:
            basis = seen[S]
            for v in range(1, 1 << N):
                if v in S:
                    continue
                T = frozenset(S | {x ^ v for x in S})
                if T not in seen:
                    seen[T] = basis + [v]
                    nxt.append(T)
        frontier = nxt
    return seen


def dot(a, b):
    return popcount(a & b) & 1


def annihilator(basis, N):
    return [v for v in range(1 << N) if all(dot(v, b) == 0 for b in basis)]


def subspace_data(N):
    """For every linear subspace V of F_2^N: codimension r, the minimum weight
    W of the row space R = V^perp (None if r = 0), and all cosets z + V as
    bitmasks over the 2^N points."""
    subs = all_subspaces(N)
    data = []
    for V, basis in subs.items():
        R = annihilator(basis, N)
        r = N - len(basis)
        W = min((popcount(v) for v in R if v), default=None)
        cosets = []
        covered = 0
        for z in range(1 << N):
            if covered >> z & 1:
                continue
            m = 0
            for v in V:
                m |= 1 << (z ^ v)
            covered |= m
            cosets.append(m)
        data.append((r, W, cosets))
    data.sort(key=lambda t: t[0])
    return data


def bits_of(mask):
    out = []
    i = 0
    while mask:
        if mask & 1:
            out.append(i)
        mask >>= 1
        i += 1
    return out


# ---------------------------------------------------------------------------
# Composition with gadgets; certificate complexity; parity certificate complexity
# ---------------------------------------------------------------------------

def block_values(z, n, w, g):
    return tuple(g((z >> (w * i)) & ((1 << w) - 1)) for i in range(n))


def x_index(x):
    return sum(b << i for i, b in enumerate(x))


def compose(f, n, w, g):
    """Truth table (list) of f o g on n blocks of width w."""
    return [f[x_index(block_values(z, n, w, g))] for z in range(1 << (n * w))]


def OR2(u):
    return 1 if u else 0


def cert_all(f, n):
    """C(f, x) for every x (list), by brute force over subsets."""
    subsets = sorted(range(1 << n), key=popcount)
    res = []
    for x in range(1 << n):
        for S in subsets:
            if all(f[y] == f[x] for y in range(1 << n) if (y ^ x) & S == 0):
                res.append(popcount(S))
                break
    return res


def pcert_all(F, data):
    """C_xor(F, z) for every z: least codimension of an affine subspace through
    z on which F is constant."""
    N1 = len(F)
    fmask = 0
    for z, v in enumerate(F):
        if v:
            fmask |= 1 << z
    res = [None] * N1
    remaining = (1 << N1) - 1
    for r, W, cosets in data:
        for cm in cosets:
            if cm & remaining:
                t = fmask & cm
                if t == 0 or t == cm:
                    for z in bits_of(cm & remaining):
                        res[z] = r
                    remaining &= ~cm
        if remaining == 0:
            break
    return res


def mono_cosets(F, data):
    """Yield (r, W, coset mask, value) for every coset on which F is constant."""
    fmask = 0
    for z, v in enumerate(F):
        if v:
            fmask |= 1 << z
    for r, W, cosets in data:
        for cm in cosets:
            t = fmask & cm
            if t == 0:
                yield r, W, cm, 0
            elif t == cm:
                yield r, W, cm, 1


def zeros_of_or(z, n):
    return sum(1 for i in range(n) if (z >> (2 * i)) & 3 == 0)


def or_image(z, n):
    return x_index(tuple(1 if (z >> (2 * i)) & 3 else 0 for i in range(n)))


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_lemmas_2_2_2_3(n, data):
    N = 2 * n
    viol_relaxed_22 = 0
    viol_relaxed_23 = 0
    for r, W, cosets in data:
        for cm in cosets:
            pts = bits_of(cm)
            imgs = {or_image(z, n) for z in pts}
            # Lemma 2.3
            mz = min(zeros_of_or(z, n) for z in pts)
            check(mz <= r // 2, f"Lemma 2.3 n={n} r={r}")
            if r // 2 >= 1 and mz > r // 2 - 1:
                viol_relaxed_23 += 1
            # Lemma 2.2 (strongest case k = r)
            if r >= 1:
                for x0 in range(1 << n):
                    zc = sum(1 for i in range(n) if not (x0 >> i) & 1)
                    if 2 * zc <= W - r:
                        check(x0 in imgs, f"Lemma 2.2 n={n} r={r} W={W} x0={x0}")
                    elif 2 * zc <= W - r + 1 and x0 not in imgs:
                        viol_relaxed_22 += 1
    check(viol_relaxed_22 > 0 or n == 0, f"Lemma 2.2 relaxed by 1 has violations (n={n})")
    check(viol_relaxed_23 > 0, f"Lemma 2.3 relaxed by 1 has violations (n={n})")
    return viol_relaxed_22, viol_relaxed_23


def check_functions_or(n, data):
    """Lemma 2.4, Theorem 2 (a), Theorem 2 (b), Theorem 1 for all f on n bits."""
    eq24 = 0
    eq2a = 0
    nfun = 0
    for idx in range(1 << (1 << n)):
        f = [(idx >> x) & 1 for x in range(1 << n)]
        F = compose(f, n, 2, OR2)
        pc = pcert_all(F, data)
        k = max(pc)
        C = cert_all(f, n)
        Cf = max(C)
        # Theorem 1 and Theorem 2 (b) (consistency only)
        check(2 * Cf <= 3 * k * k - k, f"Theorem 2(b) n={n} f={idx}")
        check(Cf <= 2 * k * k, f"Theorem 1 n={n} f={idx}")
        if len(set(f)) == 1:
            check(k == 0 and Cf == 0, f"constant f n={n}")
            continue
        nfun += 1
        check(k >= 2, f"non-constant f has C_xor(f o OR) >= 2 (n={n}, f={idx})")
        # Lemma 2.4 (dimension form, which implies the size form)
        mins = {0: None, 1: None}
        monos = list(mono_cosets(F, data))
        for r, W, cm, b in monos:
            if mins[b] is None or r < mins[b]:
                mins[b] = r
        for r, W, cm, b in monos:
            rp = mins[1 - b]
            bound = r + 2 * (rp // 2) - 1
            check(r >= 1 and W <= bound, f"Lemma 2.4 n={n} f={idx}")
            if W == bound:
                eq24 += 1
        # Theorem 2 (a)
        kmax = {0: 0, 1: 0}
        for z in range(len(F)):
            kmax[F[z]] = max(kmax[F[z]], pc[z])
        for z in range(len(F)):
            x0 = or_image(z, n)
            b = f[x0]
            kb, knb = pc[z], kmax[1 - b]
            s = sum(j + 2 * (knb // 2) - 1 for j in range(1, kb + 1))
            check(s == kb * (kb + 1) // 2 + kb * (2 * (knb // 2) - 1), "Theorem 2(a) closed form")
            check(C[x0] <= s <= kb * (kb + 1) // 2 + kb * (knb - 1),
                  f"Theorem 2(a) n={n} f={idx} z={z}")
            if C[x0] == s:
                eq2a += 1
    check(eq24 > 0, f"Lemma 2.4 relaxed by 1 has violations (n={n})")
    check(eq2a > 0, f"Theorem 2(a) relaxed by 1 has violations (n={n})")
    return nfun, eq24, eq2a


def check_remark_4_2(data_by_N):
    # Lemma 2.2: n = 1, A = {z11 + z12 = 1}: r = 1, W = 2, x0 = (0) not covered.
    A = [z for z in range(4) if popcount(z) == 1]
    check(all(or_image(z, 1) == 1 for z in A), "Remark 4.2 (Lemma 2.2 example)")
    # Lemma 2.3: explicit subspaces with every point having >= floor(r/2) zero blocks.
    for n in (1, 2, 3):
        N = 2 * n
        for r in range(N + 1):
            fixed = []
            for i in range(r // 2):
                fixed += [2 * i, 2 * i + 1]
            if r % 2:
                fixed.append(2 * (r // 2))
            pts = [z for z in range(1 << N) if all(not (z >> v) & 1 for v in fixed)]
            check(len(pts) == 1 << (N - r), "Remark 4.2 (Lemma 2.3 example, codimension)")
            check(min(zeros_of_or(z, n) for z in pts) == r // 2, f"Remark 4.2 (Lemma 2.3 example) n={n} r={r}")
    # Lemma 2.4: f = OR_n; parity of all 2n variables = 1 certifies 1, W = 2n;
    # the 2n equations z = 0 certify 0; W = k + 2*floor(k'/2) - 1.
    for n in (1, 2, 3):
        N = 2 * n
        A = [z for z in range(1 << N) if popcount(z) % 2 == 1]
        check(all(or_image(z, n) != 0 for z in A), f"Remark 4.2 (Lemma 2.4 example certifies 1) n={n}")
        k, W, kp = 1, N, N
        check(W == k + 2 * (kp // 2) - 1, f"Remark 4.2 (Lemma 2.4 equality) n={n}")
    # Theorem 2 (a): f = OR_1, x0 = 0: k_0 = 2, k_1 = 1, C = 1, sum = 1, last expression = 3.
    f = [0, 1]
    F = compose(f, 1, 2, OR2)
    pc = pcert_all(F, data_by_N[2])
    check(pc[0] == 2 and max(pc[z] for z in range(4) if F[z] == 1) == 1, "Remark 4.2 (OR_1 values of k)")
    kb, knb = 2, 1
    s = sum(j + 2 * (knb // 2) - 1 for j in range(1, kb + 1))
    last = kb * (kb + 1) // 2 + kb * (knb - 1)
    check(cert_all(f, 1)[0] == 1 and s == 1 and last == 3, "Remark 4.2 (Theorem 2(a) example)")


# ----- the functions f_m of [AFS, Theorem 5.5] and Proposition 4.7 ---------

def fm_value(rows):
    """rows: list of row bit-tuples; 1 iff no row has Hamming weight 1."""
    return 0 if any(sum(row) == 1 for row in rows) else 1


def solve_points(eqs, N):
    """All solutions of a system of affine equations (mask, rhs) over F_2^N.
    Returns None if inconsistent; otherwise (rank, generator of solutions)."""
    piv = []  # list of (pivot bit, mask, rhs) in reduced form
    for m, c in eqs:
        for p, pm, pc in piv:
            if m >> p & 1:
                m ^= pm
                c ^= pc
        if m == 0:
            if c:
                return None
            continue
        p = m.bit_length() - 1
        newpiv = []
        for q, qm, qc in piv:
            if qm >> p & 1:
                qm ^= m
                qc ^= c
            newpiv.append((q, qm, qc))
        piv = newpiv + [(p, m, c)]
    pivbits = {p for p, _, _ in piv}
    free = [v for v in range(N) if v not in pivbits]

    def gen():
        for vals in itertools.product((0, 1), repeat=len(free)):
            z = 0
            for v, b in zip(free, vals):
                if b:
                    z |= 1 << v
            for p, pm, pc in piv:
                rest = pm & ~(1 << p)
                bit = pc ^ dot(rest, z)
                if bit:
                    z |= 1 << p
            yield z
    return len(piv), gen()


def disjunction_gadget(forms, w):
    """g = L_1 or ... or L_d, each L = (mask, const) an affine form on w bits."""
    def g(u):
        return 1 if any(dot(m, u) ^ c for m, c in forms) else 0
    return g


def prop47_certificate(z, m, w, forms):
    """Row certificates of Proposition 4.7 for f_m o g at input z, g the
    disjunction of `forms` (blocks of width w; block (i, j) of the m x m matrix
    is block number i*m + j).  Returns list of (mask, rhs) equations over
    F_2^{m*m*w}, of size <= max(2, d) * m."""
    def form_at(i, j, s):
        mk, c = forms[s]
        shift = w * (i * m + j)
        return mk << shift, c

    def Lval(i, j, s):
        mk, c = forms[s]
        u = (z >> (w * (i * m + j))) & ((1 << w) - 1)
        return dot(mk, u) ^ c

    g = disjunction_gadget(forms, w)
    entries = [[g((z >> (w * (i * m + j))) & ((1 << w) - 1)) for j in range(m)] for i in range(m)]
    d = len(forms)

    def row_cert(i):
        ones = [j for j in range(m) if entries[i][j]]
        eqs = []
        if not ones:
            for s in range(d):
                M, C = 0, 0
                for j in range(m):
                    mk, c = form_at(i, j, s)
                    M ^= mk
                    C ^= c
                eqs.append((M, C))  # sum_j L_s = 0, i.e. linear part = sum of constants
            return eqs
        if len(ones) >= 2:
            for j in ones[:2]:
                s = next(s for s in range(d) if Lval(i, j, s))
                mk, c = form_at(i, j, s)
                eqs.append((mk, 1 ^ c))
            return eqs
        j1 = ones[0]
        s = next(s for s in range(d) if Lval(i, j1, s))
        mk, c = form_at(i, j1, s)
        eqs.append((mk, 1 ^ c))
        for j in range(m):
            if j != j1:
                for s in range(d):
                    mk, c = form_at(i, j, s)
                    eqs.append((mk, c))
        return eqs

    value = fm_value(entries)
    if value == 1:
        eqs = []
        for i in range(m):
            eqs += row_cert(i)
        return eqs, value
    i = next(i for i in range(m) if sum(entries[i]) == 1)
    return row_cert(i), value


def check_prop47(m, w, forms, sample=None, rng=None, negate=False):
    """Check that the Proposition 4.7 certificates are valid parity certificates
    for f_m o g (or f_m^dagger o g' with g' the negation, if negate) and have
    size <= max(2, d) * m."""
    d = len(forms)
    N = m * m * w
    g = disjunction_gadget(forms, w)
    if negate:
        def G(u):
            return 1 - g(u)
    else:
        G = g

    def Fval(z):
        ent = [[G((z >> (w * (i * m + j))) & ((1 << w) - 1)) for j in range(m)] for i in range(m)]
        if negate:
            ent = [[1 - e for e in row] for row in ent]  # f_m^dagger(x) = f_m(not x)
        return fm_value(ent)

    pts = range(1 << N) if sample is None else [rng.randrange(1 << N) for _ in range(sample)]
    worst = 0
    for z in pts:
        eqs, val = prop47_certificate(z, m, w, forms)
        check(Fval(z) == val, "Prop 4.7 value")
        check(all(dot(mk, z) == c for mk, c in eqs), "Prop 4.7 certificate passes through z")
        check(len(eqs) <= max(2, d) * m, f"Prop 4.7 size m={m} d={d}")
        worst = max(worst, len(eqs))
        res = solve_points(eqs, N)
        check(res is not None, "Prop 4.7 consistent")
        rank, gen = res
        for y in gen:
            if Fval(y) != val:
                check(False, f"Prop 4.7 certificate not monochromatic (m={m}, forms={forms}, z={z})")
                break
    return worst


def check_fm(m, deep_sample=None, rng=None):
    n = m * m
    # C(f_m) = m^2: at the all-zero matrix (value 1) every entry must be fixed.
    f = [fm_value([[(x >> (i * m + j)) & 1 for j in range(m)] for i in range(m)]) for x in range(1 << n)]
    if n <= 9:
        x0 = 0
        ok = True
        for e in range(n):
            # flipping a single entry of the zero matrix creates a row of weight 1
            if f[x0 ^ (1 << e)] == f[x0]:
                ok = False
        check(ok, f"C(f_{m}, 0) = m^2 (every single flip changes the value)")
        if n <= 4:
            check(max(cert_all(f, n)) == n, f"C(f_{m}) = m^2 by brute force")
    # Row certificates for g = OR (forms z1, z2): C_xor(f_m o OR) <= 2m.
    forms_or = [(0b01, 0), (0b10, 0)]
    worst = check_prop47(m, 2, forms_or, sample=deep_sample, rng=rng)
    check(worst <= 2 * m, f"C_xor(f_{m} o OR) <= 2m")
    return worst


def check_remark_4_5():
    """m = 2: 0-inputs of f_2 o OR need more than m = 2 parity constraints at
    some point; a row of weight 1 is certified by 2m - 1 = 3 constraints."""
    m, n, N = 2, 4, 8
    f = [fm_value([[(x >> (i * m + j)) & 1 for j in range(m)] for i in range(m)]) for x in range(1 << n)]
    F = compose(f, n, 2, OR2)
    zeros = [z for z in range(1 << N) if F[z] == 0]
    full = (1 << (1 << N)) - 1
    ones = 0
    for z in range(1 << N):
        if F[z]:
            ones |= 1 << z
    half = {}
    for a in range(1, 1 << N):
        m0 = 0
        for z in range(1 << N):
            if not dot(a, z):
                m0 |= 1 << z
        half[a] = (m0, full & ~m0)
    covered = 0
    # all affine subspaces of codimension 1 and 2 (codimension 0 is excluded: F is not constant)
    for a in half:
        for cm in half[a]:
            if cm & ones == 0:
                covered |= cm
    for a, b in itertools.combinations(list(half), 2):
        for ma in half[a]:
            for mb in half[b]:
                cm = ma & mb
                if cm & ones == 0:
                    covered |= cm
    check(any(not (covered >> z) & 1 for z in zeros), "Remark 4.5: m = 2 constraints do not suffice for m = 2")
    # 2m - 1 constraints certify a row of weight 1 at every 0-input
    for z in zeros:
        eqs, val = prop47_certificate(z, m, 2, [(0b01, 0), (0b10, 0)])
        check(val == 0 and len(eqs) <= 2 * m - 1, "Remark 4.5: 2m - 1 constraints")


def check_gadgets(data6):
    """Proposition 4.6 (MAJ_3), Corollary 4, pull-back inequality, n <= 2,
    gadgets on 3 bits (so f o g has 6 inputs)."""
    def maj3(u):
        return 1 if popcount(u) >= 2 else 0
    gadgets = {
        "MAJ3 (AND/OR)": maj3,
        "z1 or z2 or z3": disjunction_gadget([(1, 0), (2, 0), (4, 0)], 3),
        "z1 or (z2 xor z3)": disjunction_gadget([(1, 0), (6, 0)], 3),
        "z1 and z2 and z3": lambda u: 1 if u == 7 else 0,
        "z1 and (z2 xor z3 xor 1)": lambda u: 1 if (u & 1) and not (((u >> 1) ^ (u >> 2)) & 1) else 0,
    }
    count = 0
    for name, g in gadgets.items():
        for n in (1, 2):
            N = 3 * n
            data = data6[N]
            for idx in range(1 << (1 << n)):
                f = [(idx >> x) & 1 for x in range(1 << n)]
                Cf = max(cert_all(f, n))
                kg = max(pcert_all(compose(f, n, 3, g), data))
                check(2 * Cf <= 3 * kg * kg, f"Corollary 4 ({name}) n={n} f={idx}")
                if name.startswith("MAJ3"):
                    check(Cf <= kg, f"Proposition 4.6 (MAJ3) n={n} f={idx}")
                count += 1
    return count


def check_pullback(data_by_N):
    """C_xor(f o OR) <= C_xor(f o g) for g projecting to OR (MAJ_3 with third
    input fixed to 1 is OR; z1 or z2 or z3 with z3 = 0 is OR), n <= 2."""
    def maj3(u):
        return 1 if popcount(u) >= 2 else 0
    g2 = disjunction_gadget([(1, 0), (2, 0), (4, 0)], 3)
    for n in (1, 2):
        for idx in range(1 << (1 << n)):
            f = [(idx >> x) & 1 for x in range(1 << n)]
            k_or = max(pcert_all(compose(f, n, 2, OR2), data_by_N[2 * n]))
            for g in (maj3, g2):
                k_g = max(pcert_all(compose(f, n, 3, g), data_by_N[3 * n]))
                check(k_or <= k_g, f"pull-back C_xor(f o OR) <= C_xor(f o g), n={n}")


def main():
    deep = "--deep" in sys.argv[1:]
    t0 = time.time()
    rng = random.Random(20261208)

    print("Enumerating all linear subspaces of F_2^N for N <= 6 ...")
    data_by_N = {N: subspace_data(N) for N in range(1, 7)}
    for N in range(1, 7):
        print(f"  N={N}: {len(data_by_N[N])} subspaces, "
              f"{sum(len(c) for _, _, c in data_by_N[N])} affine subspaces")

    print("Lemmas 2.2 and 2.3 on every affine subspace of F_2^{2n}, n <= 3 ...")
    for n in (1, 2, 3):
        v22, v23 = check_lemmas_2_2_2_3(n, data_by_N[2 * n])
        print(f"  n={n}: pass; relaxed-by-1 violations: Lemma 2.2: {v22}, Lemma 2.3: {v23}")

    print("Lemma 2.4, Theorem 2 (a), Theorem 2 (b), Theorem 1 for every f, n <= 3 ...")
    for n in (1, 2, 3):
        nf, e24, e2a = check_functions_or(n, data_by_N[2 * n])
        print(f"  n={n}: {nf} non-constant functions; equality cases (relaxed-by-1 violations): "
              f"Lemma 2.4: {e24}, Theorem 2 (a): {e2a}")

    print("Remark 4.2 examples ...")
    check_remark_4_2(data_by_N)

    print("Functions f_m of [AFS, Theorem 5.5], m = 2 ...")
    w = check_fm(2)
    print(f"  m=2: C(f_2) = 4, largest row certificate for f_2 o OR: {w} <= 4")

    print("Remark 4.5 (m = 2) ...")
    check_remark_4_5()

    print("Proposition 4.7 certificates, m = 2 ...")
    cases = [
        ("z1 or z2 or z3", 3, [(1, 0), (2, 0), (4, 0)], False),
        ("z1 or (z2 xor z3)", 3, [(1, 0), (6, 0)], False),
        ("(z1 xor 1) or z2", 2, [(1, 1), (2, 0)], False),
        ("not of (z1 or z2 or z3) = conjunction, f_m^dagger", 3, [(1, 0), (2, 0), (4, 0)], True),
    ]
    for name, wd, forms, neg in cases:
        worst = check_prop47(2, wd, forms, sample=None if wd == 2 else 3000, rng=rng, negate=neg)
        print(f"  {name}: largest certificate {worst} <= max(2, d)*m = {max(2, len(forms)) * 2}")

    print("Corollary 4 and Proposition 4.6 for 3-bit gadgets, every f with n <= 2 ...")
    c = check_gadgets(data_by_N)
    print(f"  {c} (gadget, f) pairs")
    check_pullback(data_by_N)

    print("Arithmetic: (3k^2 - k)/2 <= (3/2) k^2 <= 2 k^2; Corollary 3 constants ...")
    for k in range(0, 200):
        check((3 * k * k - k) % 2 == 0 and 3 * k * k - k <= 3 * k * k <= 4 * k * k, "constants")
        s2a = sum(j + 2 * (k // 2) - 1 for j in range(1, k + 1))
        check(2 * s2a <= 3 * k * k - k, "Theorem 2(b) from Theorem 2(a)")
    for m in range(1, 200):
        # C(f_m) = m^2 >= (2m)^2 / 4
        check(4 * m * m >= (2 * m) ** 2, "Corollary 3: m^2 >= (2m)^2/4")

    if deep:
        print("[deep] f_3 of [AFS, Theorem 5.5]: C(f_3, 0) = 9 and row certificates on a sample ...")
        w = check_fm(3, deep_sample=200, rng=rng)
        print(f"  m=3: largest row certificate on the sample: {w} <= 6")
        print("[deep] Proposition 4.7, m = 3, on samples ...")
        for name, wd, forms, neg in cases:
            if wd != 2:
                continue  # m = 3 with 3-bit blocks has 27 inputs: too large to enumerate cosets
            worst = check_prop47(3, wd, forms, sample=200, rng=rng, negate=neg)
            print(f"  {name}: largest certificate {worst} <= {max(2, len(forms)) * 3}")

    dt = time.time() - t0
    if FAILURES:
        print(f"FAILED: {len(FAILURES)} check(s) failed ({dt:.1f} s)")
        sys.exit(1)
    print(f"ALL CHECKS PASSED ({dt:.1f} s)")


if __name__ == "__main__":
    main()
