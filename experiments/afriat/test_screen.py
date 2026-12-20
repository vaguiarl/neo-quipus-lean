"""Compare both engines with an independent simple-cycle oracle."""
from fractions import Fraction
from itertools import permutations
from random import Random

from screen import Panel, dense, screened, certificate, outer_table


def oracle(p, x):
    cost = [[sum(a*b for a, b in zip(row, basket)) for basket in x] for row in p]
    ratios = [[Fraction(c, row[i]) for c in row] for i, row in enumerate(cost)]
    passes, value = True, Fraction(1)
    for k in range(2, len(x)+1):
        for cycle in permutations(range(len(x)), k):
            if cycle[0] != min(cycle):
                continue
            edges = [ratios[i][j] for i, j in zip(cycle, cycle[1:]+cycle[:1])]
            value = min(value, max(edges))
            if max(edges) <= 1 and min(edges) < 1:
                passes = False
    return passes, value


def check(p, x):
    expected = oracle(p, x)
    panel = Panel(p, x)
    for result in [dense(panel)] + [screened(panel, w, credit)
                                   for w in (1, 2, len(p[0])) for credit in (False, True)]:
        assert (result.garp, result.ccei) == expected, (p, x, result, expected)
    for w, credit in [(None, False), (2, False), (len(p[0]), True)]:
        cert = certificate(panel, w, credit)
        assert (cert is not None) == expected[0]
        if cert is None:
            continue
        u, scale = cert.expand()
        if w is not None:
            lower, _, groups = outer_table(panel, w, credit)
        for t, prices in enumerate(p):
            bill = lambda basket: sum(a*b for a, b in zip(prices, basket))
            assert scale[t] > 0
            for j, basket in enumerate(x):
                lhs = u[j] + scale[t]*bill(x[t])
                assert lhs <= u[t] + scale[t]*bill(basket)
                if w is not None and not any(t in g and j in g for g in groups):
                    assert lhs <= u[t] + scale[t]*int(lower[t, j])
    return expected


if __name__ == "__main__":
    demo = Panel([[2, 3], [3, 2]], [[1, 1], [3, 3]])
    assert certificate(demo, 2).expand() == ([240, 255], [16, 1])
    eye = [[1, 0], [0, 1]]
    assert check([[1, 1], [1, 1]], eye) == (True, 1)
    assert check([[2, 1], [1, 1]], eye) == (False, 1)
    assert check([[4, 1], [2, 3]], eye) == (False, Fraction(2, 3))
    assert check([[10, 7, 12], [12, 10, 6], [8, 12, 10]],
                 [[1, 0, 0], [0, 1, 0], [0, 0, 1]]) == (False, Fraction(4, 5))
    m = 2**50
    assert check([[m, m-1], [m-2, m-1]], eye) == (False, Fraction(m-1, m))
    rng = Random(318)
    for i in range(300):
        n = 1+i % 6
        p = [[rng.randint(1, 7) for _ in range(8)] for _ in range(n)]
        x = [[1]+[rng.randrange(5) for _ in range(7)] for _ in range(n)]
        check(p, x)
    print("305 panels agree with integer simple-cycle enumeration: both bounds, three widths; Afriat witnesses checked")
