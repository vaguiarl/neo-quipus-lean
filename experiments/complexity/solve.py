"""Exact UPP membership for finite Boolean languages.

Use extensional tables, including the arity of an empty table. The running
time claim is for fixed languages, not arbitrary input rule arity.
"""
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Table:
    arity: int
    rows: frozenset[tuple[int, ...]]

    def __post_init__(self):
        if self.arity < 1 or any(len(r) != self.arity or not set(r) <= {0, 1}
                                for r in self.rows):
            raise ValueError("expected a positive-arity Boolean table")

    def flipped(self):
        return Table(self.arity, frozenset(tuple(1-x for x in r) for r in self.rows))

    def meet_closed(self):
        return all(tuple(a & b for a, b in zip(x, y)) in self.rows
                   for x in self.rows for y in self.rows)


@dataclass(frozen=True)
class Decision:
    yes: bool
    reason: str
    sizes: tuple[int, ...] = ()
    pins: int = 0


def first_missing(rows, n):
    """The minimal absent prefixes partition the complement of the table."""
    prefixes = {()}
    for k in range(1, n+1):
        present = {r[:k] for r in rows}
        for p in sorted(prefixes):
            for bit in (0, 1):
                if p + (bit,) not in present:
                    yield p + (bit,)
        prefixes = present


def atoms_on(columns, language):
    """All legal knots. Contract repeated variable positions within each atom."""
    for table in language:
        for args in product(range(len(columns)), repeat=table.arity):
            if not all(r in table.rows for r in zip(*(columns[j] for j in args))):
                continue
            ids = tuple(dict.fromkeys(args))
            positions = tuple(args.index(j) for j in ids)
            allowed = tuple(tuple(r[i] for i in positions) for r in table.rows
                            if all(r[k] == r[args.index(j)] for k, j in enumerate(args)))
            if len(allowed) != 2**len(ids):
                yield ids, allowed


def feasible(atoms, pins):
    """Arc consistency is complete here: each residual table contains its meet."""
    values = {}
    for i, bit in pins:
        if values.setdefault(i, bit) != bit:
            return False
    while True:
        size = len(values)
        for ids, allowed in atoms:
            local = [r for r in allowed if all(values.get(i, v) == v
                                               for i, v in zip(ids, r))]
            if not local:
                return False
            for i, vals in zip(ids, zip(*local)):
                if all(v == vals[0] for v in vals):
                    values[i] = vals[0]
        if len(values) == size:
            return True


def preserves(op, table):
    for x, y, z in product(table.rows, repeat=3):
        if tuple(op[4*a + 2*b + c] for a, b, c in zip(x, y, z)) not in table.rows:
            return False
    return True


def decide(language, target):
    language = tuple(language)
    if not target.rows:
        can_pin_all = any(all((b,)*s.arity in s.rows for s in language) for b in (0, 1))
        return Decision(not can_pin_all, "empty target")
    if not all(s.meet_closed() for s in language):
        dual = tuple(t.flipped() for t in language)
        if not all(s.meet_closed() for s in dual):
            # Neither semilattice: Theorem 26 gives pp = upp. The remaining
            # Post clones have generators of arity <= 3. Pad with dummy inputs.
            for op in product((0, 1), repeat=8):
                if all(preserves(op, s) for s in language) and not preserves(op, target):
                    return Decision(False, "ternary obstruction")
            return Decision(True, "covered")
        language = dual
        target = target.flipped()
    if not target.meet_closed():
        return Decision(False, "closure")
    rows = sorted(target.rows)
    ports = tuple(tuple(r[j] for r in rows) for j in range(target.arity))
    visible = set(ports)
    # A nonempty true fiber has one least row. Never build the Boolean power.
    columns = [(0,)*len(rows)] + [
        tuple(int(all(a <= b for a, b in zip(x, y))) for y in rows) for x in rows]
    assert visible <= set(columns)
    atoms = list(atoms_on(columns, language))
    alive = set(range(len(columns)))
    expose = tuple(columns.index(p) for p in ports)
    sizes, calls = [len(alive)], 0
    while True:
        drop = set()
        for j in sorted(alive - set(expose)):
            for i, r in enumerate(rows):
                calls += 1
                if feasible(atoms, [*zip(expose, r), (j, 1-columns[j][i])]):
                    drop.add(j)
                    break
        if not drop:
            break
        alive -= drop
        atoms = [(ids, rel) for ids, rel in atoms if drop.isdisjoint(ids)]
        sizes.append(len(alive))
    for p in first_missing(rows, target.arity):
        calls += 1
        if feasible(atoms, zip(expose, p)):
            return Decision(False, "extra output", tuple(sizes), calls)
    return Decision(True, "unique", tuple(sizes), calls)
