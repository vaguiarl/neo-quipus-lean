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


def reference_composition():
    """One endpoint pair, two middle addresses, all two-source antichains."""
    archives = tuple(subsets("ab"))

    def trim(family):
        sets = set(family)
        return frozenset(a for a in sets if not any(b < a for b in sets))

    def live(family, e):
        return any(a <= e for a in family)

    def check(left, right, survivors):
        pairs = tuple(zip(left, right, strict=True))
        routes = trim(a | b for l, r in pairs for a in l for b in r)
        mixed = [a | b for l in left for r in right for a in l for b in r]
        blocks = trim(frozenset().union(*chosen) for chosen in
                      product(*(l | r for l, r in pairs)))
        for e in survivors:
            yes = any(live(l, e) and live(r, e) for l, r in pairs)
            no = all(live(l, e) or live(r, e) for l, r in pairs)
            assert yes == live(routes, e)
            assert no == live(blocks, e)
            assert live(mixed, e) == (any(live(l, e) for l in left)
                                      and any(live(r, e) for r in right))
        failures = [e for e in survivors if live(mixed, e) and not live(routes, e)]
        assert bool(failures) == any(not live(routes, e) for e in mixed)
        assert not failures or any(e in mixed for e in failures)
        return routes, trim(mixed), failures

    families = {trim(f) for f in subsets(archives)}
    assert len(families) == 6
    total = unsafe = 0
    for cells in product(families, repeat=4):
        _, _, failures = check(cells[:2], cells[2:], archives)
        total += 1
        unsafe += bool(failures)
    print("Reference tables:", total, "unsafe early projections:", unsafe)

    def one(name):
        return frozenset([frozenset(name)])

    a, b, c = map(one, "abc")
    routes, mixed, failures = check((a, c), (c, b), tuple(subsets("abc")))
    assert routes == one("ac") | one("bc")
    assert mixed == c | one("ab")
    assert set(failures) == {frozenset("ab"), frozenset("c")}
    # A third intermediate can repair both crossed bundles without new sources.
    assert not check((a, c, a | c), (c, b, b | c), tuple(subsets("abc")))[2]


if __name__ == "__main__":
    visible_diagrams()
    archives()
    reference_composition()
