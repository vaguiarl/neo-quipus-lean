"""Independent ranking, questionnaire and adaptive-tree checks."""
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from cuts import Record, questionnaire, triples


def orders(n, rows):
    # r[x] is the rank of x, larger is better. A triple winner cannot be last.
    return [r for r in permutations(range(n))
            if all(r[x] > min(r[y], r[z]) for x, y, z in rows)]


def check_four():
    n = 4
    menus = list(combinations(range(n), 3))
    pairs = list(combinations(range(n), 2))
    queries = range(1 << len(pairs))
    good = impossible = checks = 0
    for selected in product(*[(None,) + m for m in menus]):
        rows = [(x, *[i for i in m if i != x]) for x, m in zip(selected, menus)
                if x is not None]
        ranks = orders(n, rows)
        try:
            index = dict(Record(n, triples(rows)).index())
        except ValueError:
            assert not ranks
            impossible += 1
            continue
        assert ranks
        good += 1
        answers = [sum(1 << i for i, (x, y) in enumerate(pairs) if r[x] > r[y])
                   for r in ranks]
        for mask in range(1, 1 << n):
            menu = {i for i in range(n) if mask >> i & 1}
            winners = [max(menu, key=r.__getitem__) for r in ranks]
            conflicts = {answers[i] ^ answers[j] for i, j in combinations(range(len(ranks)), 2)
                         if winners[i] != winners[j]}
            need = questionnaire(index, menu)
            required = sum(1 << pairs.index(pair) for pair in need)
            for q in queries:
                exact = all(q & d for d in conflicts)
                assert exact == (q & required == required), (rows, menu, q)
                checks += 1
    print(f"4 options: {good} feasible, {impossible} infeasible; {checks} questionnaire tests")


def depth(ranks, n):
    """Exhaustive minimax over informative pair queries, with a depth cutoff."""
    answers = [sum(1 << i for i, r in enumerate(ranks) if r[x] > r[y])
               for x, y in combinations(range(n), 2)]
    peaks = [sum(1 << i for i, r in enumerate(ranks) if r[x] == n-1)
             for x in range(n)]

    @lru_cache(None)
    def possible(worlds, cost):
        count = sum(bool(p & worlds) for p in peaks)
        if count <= 1:
            return True
        if count > 1 << cost:
            return False
        for a in answers:
            u, v = worlds & a, worlds & ~a
            if u and v and possible(u, cost-1) and possible(v, cost-1):
                return True
        return False

    return next(k for k in range(n) if possible((1 << len(ranks))-1, k))


def example(n):
    for kind in ("linked", "endpoints"):
        rows = [(i, i-1, i+1) if kind == "linked" else (i, 0, n-1)
                for i in range(1, n-1)]
        index = dict(Record(n, triples(rows)).index())
        needed = questionnaire(index, set(range(n)))
        assert len(index) == comb(n, 2)
        assert len(needed) == (n-1 if kind == "linked" else comb(n, 2)-1)
        if kind == "linked":
            for (i, j), ceiling in index.items():
                assert set(range(n)) - ceiling == set(range(i+1, j))
            for d in range(n-1):
                size = sum(n-len(ceiling) <= d for ceiling in index.values())
                assert size == (d+1)*n - comb(d+2, 2)
        if n <= 6:
            ranks = orders(n, rows)
            assert {r.index(n-1) for r in ranks} == set(range(n))
            k = depth(ranks, n)
            assert k == ((n-1).bit_length() if kind == "linked" else n-1)
            print(f"{n} {kind}: fixed {len(needed)}, minimax {k}")
        else:
            print(f"{n} {kind}: fixed {len(needed)} (cuts only)")


if __name__ == "__main__":
    check_four()
    for n in (3, 4, 5, 6, 8, 64):
        example(n)
