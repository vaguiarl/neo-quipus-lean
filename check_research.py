"""Independent finite checks: enumerate archives, not just the optimizing formula."""

from itertools import combinations, product


def subsets(seq):
    items = tuple(seq)
    for k in range(len(items) + 1):
        for s in combinations(items, k):
            yield frozenset(s)


def closure(edges, names):
    reach = set(edges)
    for k in names:
        for x in names:
            for y in names:
                if (x, k) in reach and (k, y) in reach:
                    reach.add((x, y))
    return frozenset(reach)


def trace(edges, sessions, names):
    return frozenset((x, y) for x, y in closure(edges, names)
                     if any(x in b and y in b for b in sessions))


def visible_diagrams():
    # Numbering in advance enumerates every graph respecting this topological order.
    names = range(4)
    pairs = list(combinations(names, 2))
    graphs = list(subsets(pairs))
    comparisons = continuations = 0
    for sessions in subsets(pairs):
        minima = {}
        for s in subsets(sessions):
            key = trace(s, sessions, names)
            minima[key] = minima.get(key, s) & s
        for r in graphs:
            a = trace(r, sessions, names)
            reach = closure(a, names)
            cover = frozenset((x, y) for x, y in reach
                              if not any((x, z) in reach and (z, y) in reach for z in names))
            assert minima[a] == cover and trace(cover, sessions, names) == a
            comparisons += 1
    for r in graphs:
        for ports in combinations(names, 3):
            a = trace(r, (ports,), names)
            # Later edges may contradict old comparisons. Include self-reachability.
            for future in subsets([(x, y) for x in ports for y in ports if x != y]):
                assert trace(r | future, (ports,), names) == trace(a | future, (ports,), names)
                continuations += 1
    print("Canonical diagrams:", comparisons, "continuations:", continuations)


def exhaustive(rows, sources, cap):
    """Retain arbitrary original knots; omit roots with no retained knot."""
    failures = [s for s in subsets(sources) if len(s) <= cap]
    best = sum(map(len, rows)) + len(sources)
    for retained in product(*(subsets(r) for r in rows)):
        cost = len(frozenset().union(*retained)) + sum(map(len, retained))
        if cost >= best:
            continue
        if all(bool(t - loss) == bool(r - loss)
               for r, t in zip(rows, retained) for loss in failures):
            best = cost
    return best


def formula(rows, sources, cap):
    demand = [min(cap + 1, len(r)) for r in rows]
    return sum(demand) + min(len(s) for s in subsets(sources)
                             if all(len(r & s) >= d for r, d in zip(rows, demand)))


def archives():
    sources = range(3)
    count = 0
    for rows in product(subsets(sources), repeat=3):
        for cap in range(4):
            assert exhaustive(rows, sources, cap) == formula(rows, sources, cap)
            count += 1
    print("Archive budgets:", count)
    example = [frozenset(x) for x in ["ab", "bc", "ac", "abcd", "d"]]
    costs = [exhaustive(example, "abcd", f) for f in range(5)]
    assert costs == [8, 13, 14, 15, 15]
    print("Four-source example:", costs)


if __name__ == "__main__":
    visible_diagrams()
    archives()
