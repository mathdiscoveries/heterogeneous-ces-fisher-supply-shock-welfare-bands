"""Checks behind the paper on supply shocks in CES Fisher markets.

Exact part: identities of the cascade and the worked example, in rational
arithmetic. Floating-point part: equilibria of random positive markets and of
the chain markets from the proof of sharpness. The proofs use none of it.
"""
from fractions import Fraction as Q
from itertools import combinations
import math
import random


def need(condition, text):
    if not condition:
        raise ArithmeticError(text)


def ratio(sigma):
    return (1 - sigma) / sigma


def cascade(m, others):
    """Return the jumps delta_0..delta_{m-1} and the sum L."""
    r = sorted(others, reverse=True)
    k = min(len(r) + 1, m)
    prod = [Q(1)]
    for t in range(1, k):
        prod.append(prod[-1] * r[t - 1])
    level = [(-1) ** d * prod[d] for d in range(k)]
    level += [Q(0)] * (m + 1 - k)
    jumps = [level[d] - level[d + 1] for d in range(m)]
    return jumps, sum(prod[1:], Q(0))


# ---------------------------------------------------------------- exact part

PROFILES = [
    (2, [Q(1, 2), Q(3, 4)]),
    (3, [Q(3, 4), Q(1, 4), Q(1, 2)]),
    (4, [Q(2, 5), Q(1, 3), Q(3, 5)]),
    (3, [Q(1, 5), Q(2, 3), Q(1, 2), Q(4, 5)]),
    (5, [Q(1, 4), Q(1, 2), Q(3, 5), Q(2, 3)]),
    (4, [Q(1, 6), Q(1, 2), Q(2, 3), Q(3, 4), Q(4, 5)]),
]


def exact_identities():
    """Unit sum, absolute mass and positive mass for each profile and buyer."""
    cases = 0
    for m, sigma in PROFILES:
        r = [ratio(s) for s in sigma]
        for i in range(len(r)):
            jumps, total = cascade(m, r[:i] + r[i + 1:])
            need(sum(jumps) == 1, 'unit sum')
            need(sum(map(abs, jumps)) == 1 + 2 * total, 'absolute mass')
            need(sum(x for x in jumps if x > 0) == 1 + total, 'positive mass')
            w = sorted(jumps, reverse=True)
            for q in range(1, m):
                best = max(sum(c) for c in combinations(jumps, q))
                need(sum(w[:q]) == best, 'largest q-sum')
            cases += 1
    return cases


# ------------------------------------------------------- numerical equilibria


def solve(A, b):
    """Gaussian elimination with partial pivoting."""
    m = len(b)
    M = [list(A[r]) + [b[r]] for r in range(m)]
    for c in range(m):
        p = max(range(c, m), key=lambda r: abs(M[r][c]))
        M[c], M[p] = M[p], M[c]
        for r in range(c + 1, m):
            f = M[r][c] / M[c][c]
            for l in range(c, m + 1):
                M[r][l] -= f * M[c][l]
    x = [0.0] * m
    for r in reversed(range(m)):
        x[r] = (M[r][m] - sum(M[r][l] * x[l] for l in range(r + 1, m))) / M[r][r]
    return x


def spend_after(E, sigma, x):
    """Spending and log welfare changes when log prices fall by x."""
    after, y = [], []
    for row, s in zip(E, sigma):
        budget = sum(row)
        den = sum(e / budget * math.exp(-(1 - s) * t) for e, t in zip(row, x))
        after.append([e * math.exp(-(1 - s) * t) / den for e, t in zip(row, x)])
        y.append(-math.log(den) / (1 - s))
    return after, y


def matrix(E, sigma):
    """Derivative of log(spending / price) in x, one row for each good."""
    m = len(E[0])
    A = [[0.0] * m for _ in range(m)]
    for row, s in zip(E, sigma):
        budget = sum(row)
        for j in range(m):
            A[j][j] += s * row[j]
            for l in range(m):
                A[j][l] += (1 - s) * row[j] * row[l] / budget
    for j in range(m):
        total = sum(row[j] for row in E)
        A[j] = [v / total for v in A[j]]
    return A


def response(E, sigma, z):
    """Log welfare changes when log supplies change by z, prices starting at 1.

    Newton's method on log clearing, along eight equal parts of the shock."""
    m = len(z)
    start = [sum(row[j] for row in E) for j in range(m)]
    x = [0.0] * m
    for part in range(1, 9):
        goal = [t * part / 8 for t in z]
        for _ in range(60):
            now, y = spend_after(E, sigma, x)
            gap = [goal[j] - x[j]
                   - math.log(sum(row[j] for row in now) / start[j])
                   for j in range(m)]
            if max(map(abs, gap)) < 1e-12:
                break
            step = solve(matrix(now, sigma), gap)
            size = max(1.0, max(map(abs, step)))
            x = [a + b / size for a, b in zip(x, step)]
        need(max(map(abs, gap)) < 1e-10, 'market clearing')
    return y


def elasticities(E, sigma):
    """Welfare elasticities M, one row for each buyer, from the linear system."""
    m = len(E[0])
    A = matrix(E, sigma)
    cols = [solve(A, [float(r == j) for r in range(m)]) for j in range(m)]
    return [[sum(row[l] * cols[j][l] for l in range(m)) / sum(row)
             for j in range(m)] for row in E]


def chain(n, m, eps):
    """Spending matrix of the sharpness proof, buyers listed by depth."""
    k = min(n, m)

    def degree(r, c):
        if r == c < k:
            return 2 * (k - r)
        if r == c + 1 < k:
            return 2 * (k - r) + 1
        return 2 * k + 2

    return [[eps ** degree(r, c) for c in range(m)] for r in range(n)]


def random_markets(count=400, seed=20261229):
    """Compare random markets with the strict bounds of the two theorems."""
    rng = random.Random(seed)
    closest = math.inf
    for _ in range(count):
        n, m = rng.randint(2, 5), rng.randint(2, 5)
        sigma = [rng.uniform(0.1, 0.9) for _ in range(n)]
        E = [[math.exp(rng.uniform(-6, 6)) for _ in range(m)] for _ in range(n)]
        z = [rng.uniform(-1, 1) for _ in range(m)]
        M, y = elasticities(E, sigma), response(E, sigma, z)
        small = response(E, sigma, [1e-5 * t for t in z])
        up = sorted(z, reverse=True)
        for i in range(n):
            r = [ratio(s) for u, s in enumerate(sigma) if u != i]
            jumps, _ = cascade(m, r)
            w = sorted(jumps, reverse=True)
            row = sorted(M[i], reverse=True)
            need(abs(sum(row) - 1) < 1e-9, 'row sum')
            need(abs(small[i] * 1e5 - sum(a * b for a, b in zip(M[i], z)))
                 < 1e-3, 'difference quotient')
            for q in range(1, m):
                slack = sum(w[:q]) - sum(row[:q])
                need(slack > 0, 'majorization')
                closest = min(closest, slack)
            high = sum(a * b for a, b in zip(w, up))
            low = sum(a * b for a, b in zip(w, reversed(up)))
            need(low < y[i] < high, 'band')
    return count, closest


EXAMPLE = [Q(3, 4), Q(1, 4), Q(1, 2)]
SHOCK = [Q(1, 2), Q(1), Q(2)]
FIGURE_COUNT, FIGURE_SEED = 60, 7


def figure_rows():
    """Sorted rows of buyer 1 in the random markets of the figure.

    Three buyers with the profile of the example and three goods. The logs
    of the amounts spent are independent and uniform on [-6, 6]."""
    rng = random.Random(FIGURE_SEED)
    sigma = [float(s) for s in EXAMPLE]
    rows = []
    for _ in range(FIGURE_COUNT):
        E = [[math.exp(rng.uniform(-6, 6)) for _ in range(3)]
             for _ in range(3)]
        row = sorted(elasticities(E, sigma)[0], reverse=True)
        need(row[0] < 4 and row[0] + row[1] < 7, 'figure below the bound')
        rows.append(row)
    return rows


def example(eps=1e-6):
    """Table: the profile (3/4, 1/4, 1/2), with chain markets near the bound."""
    r = [ratio(s) for s in EXAMPLE]
    rows = []
    for i in range(3):
        others = [u for u in range(3) if u != i]
        others.sort(key=lambda u: -r[u])
        jumps, total = cascade(3, [r[u] for u in others])
        w = sorted(jumps, reverse=True)
        # log2 of the upper end: shock levels are 2, 1, 1/2
        power = w[0] - w[2]
        order = sorted(range(3), key=lambda d: -jumps[d])
        z = [0.0] * 3
        for level, d in zip((1, 0, -1), order):
            z[d] = level * math.log(2)
        sigma = [float(EXAMPLE[u]) for u in [i] + others]
        E = chain(3, 3, eps)
        M = elasticities(E, sigma)[0]
        got = response(E, sigma, z)[0] / math.log(2)
        need(got < power and power - got < Q(1, 50), 'chain close to the end')
        need(max(abs(a - b) for a, b in zip(M, jumps)) < 0.02, 'chain row')
        rows.append((i + 1, EXAMPLE[i], w, 1 + 2 * total, power, got,
                     sum(map(abs, M))))
    return rows


def separating(last=300):
    """Products and sums for r_u = 1 + 1/u^2."""
    prod, total = 1.0, 0.0
    for u in range(1, last):
        prod *= 1 + 1 / u ** 2
        total += prod
    limit = math.sinh(math.pi) / math.pi
    need(prod < limit and total > last - 1, 'separating sequence')
    return prod, total, limit


def tex(q):
    if q.denominator == 1:
        return str(q.numerator)
    return f'{q.numerator}/{q.denominator}'


def main():
    cases = exact_identities()
    count, closest = random_markets()
    rows = example()
    prod, total, limit = separating()
    drawn = figure_rows()
    print(f'exact identities: {cases} pairs of a profile and a buyer')
    print(f'random markets: {count}, smallest slack {closest:.3g}')
    for row in rows:
        print(row)
    print(f'figure: {len(drawn)} random markets, seed {FIGURE_SEED}')
    print(f'r_u = 1 + 1/u^2: {prod:.4f} {total:.2f} {limit:.4f}')
    try:
        from ouropen_emit import Emitter
    except ModuleNotFoundError as error:
        if error.name != 'ouropen_emit':
            raise
        return
    out = Emitter()
    out.emit('exact_cases', cases, note='pairs of a profile and a buyer')
    out.emit('random_count', count, note='random positive markets')
    out.emit('figure_count', len(drawn), note='random markets in the figure')
    out.emit('figure_seed', FIGURE_SEED, note='seed for the figure')
    out.emit('limit_product', limit, fmt='.4f', note='sinh(pi)/pi')
    lines = [
        rf'${i}$ & ${tex(s)}$ & $({",".join(map(tex, w))})$ & ${tex(l1)}$ & '
        rf'${norm:.3f}$ & ${tex(power)}$ & ${got:.3f}$'
        for i, s, w, l1, power, got, norm in rows]
    out.emit_table('example', '\n'.join(line + r'\\' for line in lines))
    out.check('random markets keep the bounds', closest > 0,
              'smallest slack in the strict inequalities')
    out.save()


if __name__ == '__main__':
    main()
