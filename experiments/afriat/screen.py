"""Ordinary GARP and the supremum CCEI. Nonnegative integer observations.

Input validation is shared; both backends operate on a prepared Panel.
BLAS computes exact integer sums under the checked binary64 bound. There
is no tolerance, no approximate decision and no assumption of generic ties.
"""
from dataclasses import dataclass
from fractions import Fraction

import numpy as np
from scipy.sparse.csgraph import connected_components


class Panel:
    def __init__(self, prices, quantities):
        p, x = map(np.asarray, (prices, quantities))
        if p.shape != x.shape or p.ndim != 2 or not p.size:
            raise ValueError("use conformable, nonempty observation by good arrays")
        if any(a.dtype.kind not in "iu" or a.min() < 0 for a in (p, x)):
            raise ValueError("use nonnegative integer units")
        if p.min() == 0 or np.any(x.max(axis=1) == 0):
            raise ValueError("need positive prices and nonzero baskets")
        if p.shape[1] * int(p.max()) * int(x.max()) >= 2**53:
            raise ValueError("scale exceeds exact dot-product range")
        self.p, self.x = (np.ascontiguousarray(a, dtype=np.float64) for a in (p, x))


@dataclass(frozen=True)
class Result:
    garp: bool
    ccei: Fraction
    # Number of full-length products, including diagonals and rectangular padding.
    products: int
    largest: int


def components(adj):
    """Nontrivial strongly connected components. Transposing does not change them."""
    _, labels = connected_components(adj, directed=True, connection="strong")
    counts = np.bincount(labels)
    groups = np.argsort(labels)
    ends = counts.cumsum()
    for c in np.flatnonzero(counts > 1):
        yield groups[ends[c]-counts[c]:ends[c]]


def cyclic(adj):
    np.fill_diagonal(adj, False)
    return np.any(adj & adj.T) or next(components(adj), None) is not None


def bottleneck(cost):
    """Minimum largest ratio around a cycle, capped at 1.

    Approximate ratios choose pivots only. Membership on both sides and
    equality are determined by integer cutoffs; no float decides a tie.
    """
    d = cost.diagonal().astype(np.int64)
    below = cost < d[:, None]
    if not cyclic(below):
        return Fraction(1)
    i, j = np.nonzero(below)
    answer = Fraction(1)
    while i.size:
        keys = cost[i, j] / d[i]
        k = np.argpartition(keys, len(keys)//2)[len(keys)//2]
        a, b = int(cost[i[k], j[k]]), int(d[i[k]])
        limits = np.array([divmod(a * int(t), b) for t in d], dtype=np.int64)
        if cyclic(cost <= limits[:, 0, None]):
            answer = Fraction(a, b)
            strict = limits[:, 0] - (limits[:, 1] == 0)
            keep = cost[i, j] <= strict[i]
        else:
            keep = cost[i, j] > limits[i, 0]
        i, j = i[keep], j[keep]
    return answer


def evaluate(cost):
    """Same postprocessing for both methods. A tie-only cycle passes GARP."""
    d = cost.diagonal()
    passes, value = True, Fraction(1)
    for ix in components(cost <= d[:, None]):
        sub = cost[np.ix_(ix, ix)]
        if np.any(sub < d[ix, None]):
            passes = False
            value = min(value, bottleneck(sub))
    return passes, value


def dense(data):
    n = len(data.p)
    return Result(*evaluate(data.p @ data.x.T), n*n, n)


def summarize(data, width):
    p, x = data.p, data.x
    n, m = p.shape
    if width <= 0:
        raise ValueError("use a positive block width")
    if m % width:
        starts = np.arange(0, m, width)
        low = np.minimum.reduceat(p, starts, axis=1)
        mass = np.add.reduceat(x, starts, axis=1)
    else:
        low = p.reshape(n, -1, width).min(axis=2)
        mass = x.reshape(n, -1, width).sum(axis=2)
    outlay = np.einsum("ij,ij->i", p, x)
    return low, mass, outlay


def outer_table(data, width, credit):
    p, x = data.p, data.x
    low, mass, d = summarize(data, width)
    # A component is a conservative tile. We also pay for all products
    # inside a tile, even when an individual edge could have been ruled out.
    bound = low @ mass.T
    if credit:
        sizes = np.full(low.shape[1], float(width))
        sizes[-1] = p.shape[1] - width * (len(sizes)-1)
        residual = p.sum(axis=1) - low @ sizes
        bound += residual[:, None] * x.min(axis=1)
    np.fill_diagonal(bound, d)
    return bound, d, list(components(bound <= d[:, None]))


def tile(ix):
    # Consecutive observations can use a view instead of a copy.
    ix.sort()
    return slice(ix[0], ix[-1]+1) if ix[-1]-ix[0]+1 == len(ix) else ix


def screened(data, width, credit=False):
    p, x = data.p, data.x
    n = len(p)
    _, _, tiles = outer_table(data, width, credit)
    if len(tiles) == 1 and len(tiles[0]) == n:
        return Result(*evaluate(p @ x.T), n+n*n, n)
    passes, value, count, largest = True, Fraction(1), n, 1
    for ix in tiles:
        rows = tile(ix)
        ok, index = evaluate(p[rows] @ x[rows].T)
        passes &= ok
        value = min(value, index)
        count += len(ix)**2
        largest = max(largest, len(ix))
    return Result(passes, value, count, largest)


@dataclass(frozen=True)
class Certificate:
    base: int
    exponent: tuple[int, ...]

    def expand(self):
        # Big integers are needed only to print or inspect a numerical witness.
        top = self.base ** len(self.exponent)
        multipliers = [self.base ** r for r in self.exponent]
        return [top - m for m in multipliers], multipliers


def support(cost):
    """A compact Afriat certificate or None. cost[t,s] is the bill at t.

    The cost adjacency is transposed relative to the book: t points to
    affordable s. Topological position therefore *increases* toward s.
    """
    d = cost.diagonal()
    adj = cost <= d[:, None]
    count, group = connected_components(adj, directed=True, connection="strong")
    together = group[:, None] == group
    if np.any(together & (cost < d[:, None])):
        return None
    # Take the quotient in arrays before traversing component edges in Python.
    dag = np.zeros((count, count), dtype=bool)
    i, j = np.nonzero(adj & ~together)
    dag[group[j], group[i]] = True
    # Kahn's algorithm. dag[v,u] marks a predecessor u of v.
    incoming = dag.sum(axis=1, dtype=np.int64)
    pos = np.empty(count, dtype=np.int64)
    for rank in range(count):
        k = int(incoming.argmin())
        assert incoming[k] == 0
        pos[k] = rank
        incoming[k] = count
        incoming -= dag[:, k]
    return Certificate(int(d.max())+1, tuple(pos[group].tolist()))


def certificate(data, width=None, credit=False):
    """With width=None use the full expenditure matrix as a baseline."""
    if width is None:
        return support(data.p @ data.x.T)
    h, _, tiles = outer_table(data, width, credit)
    for ix in tiles:
        rows = tile(ix)
        h[np.ix_(ix, ix)] = data.p[rows] @ data.x[rows].T
    return support(h)
