# Neo Quipus and finite Afriat inequalities

Test ordinary GARP, compute the supremum critical cost efficiency index
(CCEI), or obtain a utility certificate without pricing all pairs exactly.
For the book, see Part IX. This is not the quasilinear sum-of-cycles test.

From the proof archive root, with Python 3.10+ and NumPy and SciPy:

    python3 -B experiments/afriat/test_screen.py
    python3 -B experiments/afriat/benchmark.py --n 1024 --repeats 6
    python3 -B experiments/afriat/benchmark.py --n 1024 --repeats 6 --certificates

For a panel of prices and quantities (rows: dates, columns: goods),
run from this folder:

```python
from screen import Panel, dense, screened, certificate
p = Panel([[10, 7, 12], [12, 10, 6], [8, 12, 10]],
          [[1, 0, 0], [0, 1, 0], [0, 0, 1]])
result = screened(p, width=2, credit=True)
print(result.garp, result.ccei)  # False 4/5
assert certificate(p, width=2, credit=True) is None
q = Panel([[2, 3], [3, 2]], [[1, 1], [3, 3]])
proof = certificate(q, width=2, credit=False)
u, multipliers = proof.expand()
assert (u, multipliers) == ([240, 255], [16, 1])
```

## Guarantees and costs

Use positive integer prices and nonnegative, nonzero integer bundles.
Rescale finite decimals exactly before use. The input guard keeps every
nonnegative dot product and subtotal below 2^53. Binary64 matrix products
then have exact integer results. Exact Python integer divisions determine
thresholds. Approximate ratios choose a pivot but never decide membership.
No tolerance is used. An index of one does not imply a GARP pass when
there are ties. The small-panel oracle enumerates simple cycles independently
using fractions. It checks the two classifiers and every inequality of
every returned witness on the original data and on the omitted lower bills.

The screen builds a graph using block minima times block quantity sums.
Credit adds each basket's minimum quantity times the sum of the residual
prices. Within each nontrivial strong component it reprices the full square,
including the diagonal. For classification and the index, discard the
remaining edges. For the certificate retain their lower bills and the true
diagonal. Topologically order the SCCs of this hybrid table and store
the base and exponents of the geometric witness. No large powers need
to be materialized unless the user requests expand(). The certificate is
sufficient, not a unique recovery of preferences. It works for any increase
in the hybrid table holding observed outlays fixed. Arrays of preliminary
costs and graph storage can still use quadratic space.

Lean modules: Quipu.CycleScreen (arbitrary relations), Quipu.AfriatScreen
(integer block bounds and rational tests), Quipu.AfriatCertificate (finite
Afriat inequalities and a common certificate). Lean does not verify the
Python code, timing, real-valued utility extension or floating point libraries.

## Reproduction record

Local run, Apple arm64, Python 3.13, NumPy 2.3.4 Accelerate, SciPy 1.16.2.
Each panel uses seed 804, 1,024 dates and 32 blocks of 256 goods. The
ordered case shifts the basket shape by four units per date. Grouped
(aligned) scales by powers of two in 16 bands. Shuffled jointly permutes
the columns of that same economy. Dense omits scale separation. These are
synthetic stress tests, not estimates from household data. We rotate
method order for six runs after warming each method once. Panel generation
and common validation are excluded; summaries, graph work and exact
repricing are timed. Ratios are ratios of medians; timings vary by hardware
and load. No selection rule between methods is estimated.

GARP and CCEI (milliseconds). Maxima are the largest possible SCCs.
Shares include all full-length products, even repeated diagonals, divided
by n squared; they do not count the shorter block summaries.

```
panel     GARP  CCEI                 max1 max2  share1   share2  dense   floor  credit
ordered   True  1                     799    1 60.990%   0.098%  96.28   89.17   26.50
aligned   False 10284998/10407345      64   60  5.542%   3.815% 135.72   81.48   86.19
shuffled  False 10284998/10407345      64   64  6.348%   6.348% 172.32   78.76   91.90
dense     False 10257704/10407345    1021 1016 99.513%  98.541% 299.04  352.76  336.15
```

Separate compact certificate or rejection (milliseconds), no CCEI or
expansion. The same certificate constructor is used for all three methods.

```
panel     found   dense   floor  credit
ordered   True   100.24  100.48   46.99
aligned   False   93.27   47.24   54.73
shuffled  False  122.64   59.96   63.89
dense     False  103.89  143.51  142.82
```

Dense pricing may be faster when most dates can still reach each other.
The returned index is unchanged: the gains are in work, not welfare.
