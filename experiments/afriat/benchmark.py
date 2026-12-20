"""Paired end-to-end timings: include the goods summaries on every run."""
import argparse
from statistics import median
from time import perf_counter

import numpy as np

from screen import Panel, dense, screened, certificate


def panel(n, width, kind):
    """Same 32 price groups and positive demands, changing scale and alignment."""
    rng = np.random.default_rng(804)
    prices = rng.integers(70, 131, (n, 32))
    p = np.repeat(prices, width, axis=1)
    p += rng.integers(0, 2, p.shape)
    # With positive prices and strictly ordered basket sizes, all
    # cross-band edges descend. Inside a band cycles are possible.
    shape = np.repeat(rng.integers(10, 15, (n, 32)), width, axis=1)
    shape += rng.integers(0, 2, shape.shape)
    band = np.arange(n) * 16 // n
    if kind == "ordered":
        x = 4 * np.arange(1, n+1)[:, None] + shape
    elif kind == "dense":
        x = shape
    else:
        x = shape * np.left_shift(1, band[:, None])
    if kind == "shuffled":
        # The very same economy; only the grouping of goods changes.
        perm = rng.permutation(p.shape[1])
        p, x = p[:, perm], x[:, perm]
    return Panel(p, x)


def benchmark(n, width, kind, repeats, certificates=False):
    data = panel(n, width, kind)
    runs = {"dense": lambda: dense(data), "cut": lambda: screened(data, width),
            "credit": lambda: screened(data, width, True)}
    if certificates:
        runs = {"dense": lambda: certificate(data),
                "cut": lambda: certificate(data, width),
                "credit": lambda: certificate(data, width, True)}
    results = {name: run() for name, run in runs.items()}
    a, b, c = results.values()
    if certificates:
        assert (a is not None) == dense(data).garp
        assert all((r is None) == (a is None) for r in results.values())
    else:
        assert (a.garp, a.ccei) == (b.garp, b.ccei) == (c.garp, c.ccei)
        assert c.largest <= b.largest
    elapsed = {name: [] for name in runs}
    for trial in range(repeats):
        names = list(runs)
        for name in names[trial % 3:] + names[:trial % 3]:
            start = perf_counter()
            result = runs[name]()
            elapsed[name].append(1000 * (perf_counter()-start))
            assert result == results[name]
    t, u, v = (median(v) for v in elapsed.values())
    if certificates:
        print(f"{kind:10} {str(a is not None):5} {t:8.2f} {u:8.2f} {v:8.2f} {t/u:6.2f}x {t/v:6.2f}x", flush=True)
        return a is not None
    print(f"{kind:10} {n:5} {32*width:6}  {str(a.garp):5} {str(a.ccei):22}"
          f"  {b.largest:5} {c.largest:5} {b.products/a.products:8.3%} {c.products/a.products:8.3%}"
          f" {t:8.2f} {u:8.2f} {v:8.2f} {t/u:6.2f}x {t/v:6.2f}x",
          flush=True)
    return a


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, default=512)
    parser.add_argument("--width", type=int, default=256)
    parser.add_argument("--repeats", type=int, default=6)
    parser.add_argument("--certificates", action="store_true")
    args = parser.parse_args()
    if args.certificates:
        print("panel      found dense_ms   cut_ms tight_ms  ratio1  ratio2")
    else:
        print("panel          n  goods  GARP  CCEI                     max1  max2  share1   share2  dense_ms   cut_ms  tight_ms ratio1 ratio2")
    ordered, aligned, shuffled, stress = [benchmark(args.n, args.width, k, args.repeats, args.certificates)
                                         for k in ("ordered", "aligned", "shuffled", "dense")]
    assert aligned == shuffled
