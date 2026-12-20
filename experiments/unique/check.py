"""Small independent checks: all subscopes versus every legal pruning order."""
from collections import Counter
from itertools import combinations, product


def subsets(s):
    for n in range(len(s) + 1):
        yield from map(frozenset, combinations(s, n))


def check(base, target):
    rows = sorted(target)
    columns = frozenset(product((0, 1), repeat=len(rows)))
    ports = tuple(tuple(r[j] for r in rows) for j in range(2))
    visible = frozenset(ports)
    # The constraint on a pair of columns holds if it holds in every row.
    edges = [(a, b) for a, b in product(columns, repeat=2)
             if all(pair in base for pair in zip(a, b))]
    cuts, witnesses, outputs = {}, set(), {}
    for extra in subsets(columns - visible):
        scope = visible | extra
        arcs = [(a, b) for a, b in edges if a in scope and b in scope]
        cuts[scope] = set()
        counts = Counter()
        for values in product((0, 1), repeat=len(scope)):
            f = dict(zip(scope, values))
            if any((f[a], f[b]) not in base for a, b in arcs):
                continue
            read = tuple(f[p] for p in ports)
            counts[read] += 1
            for i, row in enumerate(rows):
                if read == row:
                    keep = frozenset(c for c in scope if f[c] == c[i])
                    if keep != scope:
                        cuts[scope].add(keep)
        outputs[scope] = set(counts)
        # Direct test: exactly one assignment per target row and none elsewhere.
        if counts == Counter(target):
            witnesses.add(scope)

    todo, seen, ends = [columns], set(), set()
    while todo:
        s = todo.pop()
        if s not in seen:
            seen.add(s)
            if cuts[s]:
                todo.extend(cuts[s])
            else:
                ends.add(s)
    assert len(ends) == 1, (base, target, ends)
    terminal = ends.pop()
    assert all(s <= terminal for s in cuts if not cuts[s])
    assert (outputs[terminal] <= target) == bool(witnesses)
    assert not witnesses or terminal in witnesses
    return bool(witnesses), len(cuts), len(seen)


def main():
    pairs = tuple(product((0, 1), repeat=2))
    # Limiting the number of target rows to three limits the power to 8 columns.
    stats = [check(g, r) for g in subsets(pairs) for r in subsets(pairs) if len(r) <= 3]
    yes, scopes, reached = map(sum, zip(*stats))
    print(f"{len(stats)} cases: {yes} yes, {len(stats)-yes} no; "
          f"{scopes} scopes, {reached} reachable. All checks passed.")


if __name__ == "__main__":
    main()
