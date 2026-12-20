"""Regression checks for Uniform.lean and the 5n-position reduction.

The small instances use the independent generic solver. The graph checks
test the encoding and constructive direction, not all hidden diagrams.
"""
from itertools import combinations, permutations, product

from solve import Table, decide


def proper(k, edges):
    return Table(k, frozenset(r for r in product(range(2), repeat=k)
                              if not all(r) and all(r[i] <= r[j] for i, j in edges)))


def small_orders():
    # All labeled height-two bipartite orders on three points with at
    # least one strict relation and no least element.
    edges = tuple(permutations(range(3), 2))
    for count in (1, 2):
        for pairs in combinations(edges, count):
            if len({i for i, j in pairs}) == count and len({j for i, j in pairs}) == 1:
                yield pairs


def tiny_checks():
    checks = 0
    for p, q in product(small_orders(), repeat=2):
        mins = set(range(3)) - {j for i, j in q}
        cover = any(mins <= set(g) and
                    all(g[i] == g[j] or (g[i], g[j]) in q for i, j in p)
                    for g in product(range(3), repeat=3))
        assert decide([proper(3, p)], proper(3, q)).yes == cover, (p, q)
        checks += 1
    print(f"{checks} small one-rule instances: placement vs generic cuts agree")


def arrows(n, graph):
    """Nonreflexive order pairs in the integer indexing of Embedding.lean."""
    for i in range(n):
        for j in range(n):
            if j != i:
                for c in range(3):
                    yield 5*j+c, 5*i+3
            count = 3 if i == j else 2 if (i, j) in graph else 1
            for c in range(count):
                yield 5*j+c, 5*i+4


def rows(n, edges):
    """List proper upsets as integers. First choose the pins, then free tops."""
    top = (1 << (5*n)) - 1
    tops = sum(24 << (5*i) for i in range(n))
    forced = {5*i+c: 0 for i in range(n) for c in range(3)}
    for b, a in edges:
        forced[b] |= 1 << a
    for mask in range(1 << (3*n)):
        fixed = 0
        for i, (b, above) in enumerate(forced.items()):
            if mask >> i & 1:
                fixed |= (1 << b) | above
        free = tops & ~fixed
        s = free
        while True:
            if fixed | s != top:
                yield fixed | s
            if not s:
                break
            s = (s-1) & free


def recover(k, table):
    """Read nontrivial implications directly from a list of accepted rows."""
    common = [(1 << k)-1] * k
    for r in table:
        for i in range(k):
            if r >> i & 1:
                common[i] &= r
    return {(i, j) for i in range(k) for j in range(k)
            if i != j and common[i] >> j & 1}


def graph_checks():
    n = 5
    path = {(i, i+1) for i in range(n-1)}
    tests = {
        "path": path,
        "cycle": {(2, 4), (4, 0), (0, 3), (3, 1), (1, 2)},
        "star": {(0, j) for j in range(1, n)},
    }
    tables = {}
    for name, graph in tests.items():
        p = set(arrows(n, graph))
        table = list(rows(n, p))
        assert len(set(table)) == len(table)
        assert (1 << (5*n))-1 not in table
        assert recover(5*n, table) == p
        tables[name] = set(table)
        print(f"{name}: {len(table)} distinct 25-bit rows; implications recovered")
    # Test every row of the relabeled host, with no inference from graph edges.
    perm = (2, 4, 0, 3, 1)
    for r in tables["cycle"]:
        translated = sum(((r >> (5*j)) & 31) << (5*i) for i, j in enumerate(perm))
        assert translated in tables["path"]
    # Each candidate labeling of the star is refuted by one actual listed row.
    star = tables["star"]
    for perm in permutations(range(n)):
        missing = next(i for i in range(n-1) if (perm[i], perm[i+1]) not in tests["star"])
        a, b = 5*perm[missing+1]+1, 5*perm[missing]+4
        assert any((r >> a & 1) and not (r >> b & 1) for r in star)
    print("cycle: all rows pass; star: all 120 vertex permutations refuted")


if __name__ == "__main__":
    tiny_checks()
    graph_checks()
