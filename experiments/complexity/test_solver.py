"""Compare the compressed solver with the original, plus independent small checks."""
import sys
from itertools import product
from pathlib import Path

from solve import Table, decide, first_missing

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "unique"))
from check import check, subsets


def full_trace(base, target):
    """Materialize the whole power, enumerate readings, apply just one cut at a time."""
    rows = sorted(target.rows)
    ports = list(zip(*rows)) if rows else [()]*target.arity
    scope = list(product((0, 1), repeat=len(rows)))
    atoms = [v for v in product(scope, repeat=base.arity)
             if set(zip(*v)) <= base.rows]
    while True:
        ok = True
        for vals in product((0, 1), repeat=len(scope)):
            f = dict(zip(scope, vals))
            if any(tuple(f[c] for c in a) not in base.rows for a in atoms):
                continue
            out = tuple(f[p] for p in ports)
            if out not in target.rows:
                ok = False
            else:
                i = rows.index(out)
                keep = [c for c in scope if f[c] == c[i]]
                if len(keep) != len(scope):
                    scope = keep
                    atoms = [a for a in atoms if set(a) <= set(scope)]
                    break
        else:
            return ok


def cascade():
    # Lagerkvist--Nordh, Table 2, E weak base, projected onto a 3-input AND.
    weak = Table(4, frozenset((x & y, x, y, d) for x, y, d in product((0, 1), repeat=3)
                              if (x | y) <= d))
    target = Table(4, frozenset((min(x),)+x for x in product((0, 1), repeat=3)))
    result = decide([weak], target)
    assert not result.yes and result.sizes == (9, 7, 4)
    assert decide([weak, Table(1, frozenset({(1,)}))], target).yes
    # Independently enumerate all readings on each of the three small scopes.
    rows = sorted(target.rows)
    ports = tuple(zip(*rows))
    scope = [(0,)*8] + [tuple(int(all(a <= b for a,b in zip(x,y))) for y in rows)
                        for x in rows]
    for size in result.sizes:
        assert len(scope) == size
        constraints = [a for a in product(scope, repeat=4) if set(zip(*a)) <= weak.rows]
        outputs, drop = set(), set()
        for vals in product((0, 1), repeat=len(scope)):
            f = dict(zip(scope, vals))
            if all(tuple(f[c] for c in a) in weak.rows for a in constraints):
                out = tuple(f[p] for p in ports)
                outputs.add(out)
                if out in rows:
                    drop.update(c for c in scope if f[c] != c[rows.index(out)])
        print(f"cascade: {size} cords; extra outputs {sorted(outputs-target.rows)}")
        assert outputs - target.rows == (set() if size == 9 else {(0, 1, 1, 1)})
        scope = [c for c in scope if c not in drop]


def main():
    pairs = tuple(product((0, 1), repeat=2))
    targets = [Table(2, r) for r in subsets(pairs) if len(r) <= 3]
    binary = [Table(2, g) for g in subsets(pairs)]
    assert all(decide([g], r).yes == check(g.rows, r.rows)[0]
               for g in binary for r in targets)
    print("240 binary cases agree with direct multiplicities on all subscopes.")
    ternary = [Table(3, g) for g in subsets(tuple(product((0, 1), repeat=3)))]
    for g in ternary:
        for r in targets:
            assert decide([g], r).yes == full_trace(g, r), (g, r)
    print("3840 ternary-rule cases agree with uncompressed sequential traces.")
    for r in ternary:
        absent = list(first_missing(r.rows, 3))
        for t in product((0, 1), repeat=3):
            assert sum(t[:len(p)] == p for p in absent) == int(t not in r.rows)
    assert decide([], Table(2, frozenset(pairs))).yes
    assert decide([], Table(2, frozenset({(0, 0), (1, 1)}))).yes
    assert not decide([], Table(2, frozenset())).yes
    cascade()
    # 64 distinct rows; every nonempty conjunction is determined.
    meet = Table(3, frozenset((x, y, x & y) for x, y in pairs))
    large = Table(7, frozenset(x+(min(x),) for x in product((0, 1), repeat=6)))
    ans = decide([meet], large)
    assert ans.yes and ans.sizes == (65, 63), ans
    print("64-row AND:", ans)


if __name__ == "__main__":
    main()
