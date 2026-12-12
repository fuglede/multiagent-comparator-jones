"""Verify the small continuants in notes/four-strand-arc-pairing.md."""

from collections import Counter
from fractions import Fraction
from pathlib import Path
from runpy import run_path


arc = run_path(str(Path(__file__).with_name("four-strand-unitary-arc.py")))


def small_continuants(length, current=1, previous=0):
    """All positive tuples of this length with continuant at most 21."""
    if not length:
        yield ()
        return
    for k in range(1, (21-previous)//current+1):
        for tail in small_continuants(length-1, k*current+previous, current):
            yield (k,)+tail


def normalized_trace(runs, v):
    # Basis I, F, G, FG with traces 2, v, v, v^2-1.
    a, b, c, d = 1, 0, 0, 0
    for p, q in zip(runs[::2], runs[1::2]):
        for _ in range(p):
            a, b, c, d = -b-c-v*d, a+v*(b+c)+(v*v-1)*d, v*c+d, -c
        for _ in range(q):
            a, b, c, d = -c, -d, a+v*c, b+v*d
    # Center exponent two, writhe five. This is twice x in the arc test.
    return -(2*a+v*(b+c)+(v*v-1)*d)


def exclude(runs):
    if normalized_trace(runs, 1) != 1:
        return "endpoint"
    for v in (Fraction(4, 5), Fraction(7, 10)):
        x = normalized_trace(runs, v)/2
        if arc["evaluate"](arc["discriminant"](5, x), v) > 0:
            return str(v)
    raise AssertionError(runs)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    counts = Counter()
    for length in (5, 7):
        for partial in small_continuants(length):
            last = 7+sum(partial[::2])-sum(partial[1::2])
            assert last >= 1
            counts[exclude(partial+(last,))] += 1
    assert counts == {"endpoint": 16, "4/5": 11, "7/10": 2}
    print(dict(counts))


if __name__ == "__main__":
    main()
