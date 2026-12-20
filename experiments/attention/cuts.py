"""Minimum fixed binary questionnaire for any family of future choice menus.

Options are indices 0,...,n-1. Each episode gives the chosen option and a
list of possible bundles of considered losers (at least one such bundle).
Inside a bundle all names are required; one bundle suffices per episode.
"""
from collections import deque
from itertools import combinations


def triples(rows):
    """Each row is (winner, rival, rival); attention floor two."""
    return [(x, ((y,), (z,))) for x, y, z in rows]


class Record:
    def __init__(self, n, episodes):
        self.items = frozenset(range(n))
        self.owners = []
        self.wait = [0] * n
        self.needs = []
        self.links = [[] for _ in range(n)]
        for x, bundles in episodes:
            if x not in self.items:
                raise ValueError("winner outside the universe")
            self.wait[x] += 1
            t = len(self.owners)
            self.owners.append(x)
            for bundle in bundles:
                names = frozenset(bundle)
                if x in names or not names <= self.items:
                    raise ValueError("invalid loser in bundle")
                for y in names:
                    self.links[y].append((t, len(self.needs)))
                self.needs.append((t, len(names)))
        if self.cut(())[0] != self.items:
            raise ValueError("history has no rationalizing order")

    def cut(self, protected):
        """Return the bottom set and all ready items, including protected ones."""
        wait = self.wait.copy()
        missing = [k for _, k in self.needs]
        resolved = set()
        queue = deque(x for x, count in enumerate(wait) if not count)

        def unlock(t):
            if t not in resolved:
                resolved.add(t)
                x = self.owners[t]
                wait[x] -= 1
                if not wait[x]:
                    queue.append(x)

        for t, count in self.needs:
            if count == 0:
                unlock(t)
        bottom = set()
        while queue:
            x = queue.popleft()
            if x in protected:
                continue
            bottom.add(x)
            for t, k in self.links[x]:
                missing[k] -= 1
                if not missing[k]:
                    unlock(t)
        return frozenset(bottom), {x for x in self.items if wait[x] == 0}

    def index(self):
        """A pair is required exactly on menus between itself and its ceiling."""
        for a, b in combinations(sorted(self.items), 2):
            bottom, ready = self.cut((a, b))
            if a in ready and b in ready:
                yield (a, b), bottom | {a, b}


def questionnaire(index, menu):
    return {pair for pair, ceiling in index.items()
            if set(pair) <= menu <= ceiling}
