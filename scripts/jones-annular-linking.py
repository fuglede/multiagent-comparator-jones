#!/usr/bin/env python3
"""Leading power traces at t=1 from an integral linking matrix.

Events start on the input side, in the order of jones-annular-determinant.py.
A cut must have one through strand after --layers copies. The calculation
uses only the oriented crossings and endpoint connections. The self-test
also compares with independent Temperley-Lieb block contractions.
"""

import argparse
import json
from math import factorial
from pathlib import Path
import runpy


def linking(width, events):
    """Trace the one open seam path and index its alternating turns."""
    if width < 3 or width % 2 == 0:
        raise ValueError("use odd width at least three")
    live = list(range(width))
    # A position is encoded by a negative number, a turn by a wire label.
    down, up, crossings = [~i for i in live], {}, []
    for e in events:
        if isinstance(e, int):
            op, i = "crossing", abs(e)-1
        else:
            op, i = e[0], e[1]-1
        if i < 0 or i > len(live)-(0 if op == "cup" else 2):
            raise ValueError(f"{e} out of range at width {len(live)}")
        if op == "cup":
            k = len(down)
            down.extend((k+1, k))
            live[i:i] = [k, k+1]
        elif op == "cap":
            a, b = live[i:i+2]
            up[a], up[b] = b, a
            del live[i:i+2]
        elif op == "crossing" and isinstance(e, int):
            a, b = live[i:i+2]
            crossings.append((a, b, 1 if e > 0 else -1))
            live[i:i+2] = [b, a]
        else:
            raise ValueError(f"unrecognized event {e}")
    if len(live) != width:
        raise ValueError("input and output widths differ")
    for i, a in enumerate(live):
        up[a] = ~i

    def follow(pos, direction, labels=None, turn=0):
        edge = pos if direction == 1 else live[pos]
        while True:
            if labels is not None:
                if edge in labels:
                    raise ValueError("closure has more than one component")
                labels[edge] = turn, direction
            edge = up[edge] if direction == 1 else down[edge]
            if edge < 0:
                return ~edge, direction
            direction *= -1

    starts = [i for i in range(width) if follow(i, 1)[1] == 1]
    if len(starts) != 1:
        raise ValueError(f"{len(starts)} through strings, expected one")
    pos, labels = starts[0], {}
    pos, direction = follow(pos, 1, labels)
    r = width//2
    for j in range(1, r+1):
        # Input turns are positive labels, output turns negative.
        pos, direction = follow(pos, direction, labels, j)
        pos, direction = follow(pos, direction, labels, -j)
        assert direction == 1
    if pos != starts[0] or len(labels) != len(down):
        raise ValueError("disconnected closure or internal circle")
    w = [[0]*r for _ in range(r)]
    writhe = 0
    for a, b, sign in crossings:
        i, x = labels[a]
        j, y = labels[b]
        writhe += sign*x*y
        if i*j < 0:
            w[-min(i, j)-1][max(i, j)-1] += sign*x*y
    assert all(v % 2 == 0 for row in w for v in row)
    w = [[v//2 for v in row] for row in w]
    f = [[-sum(row[:j+1]) for j in range(r)] for row in w]
    return w, f, writhe


def moment(f, k):
    if k <= 0:
        raise ValueError("the trace power must be positive")

    def mult(a, b):
        return [[sum(x*y for x, y in zip(row, col, strict=True))
                 for col in zip(*b)] for row in a]

    prod = None
    while k:
        if k % 2:
            prod = f if prod is None else mult(prod, f)
        k //= 2
        if k:
            f = mult(f, f)
    return sum(row[j] for j, row in enumerate(prod))


def check(width, events, layers, count):
    """Check all free-end blocks at small powers by diagram contraction."""
    base = runpy.run_path(str(Path(__file__).with_name("jones-zero-through-closures.py")))
    tl, add, shift, one, mul, delta = [base[k] for k in ("tl", "add", "shift", "one", "mul", "delta")]
    word = events*layers
    w, f, writhe = linking(width, word)
    exponent = sum(1 if e > 0 else -1 for e in word if isinstance(e, int))
    assert (3*writhe-exponent) % 2 == 0
    phase = (3*writhe-exponent)//2

    def direct(pairs, k):
        out = {}
        for initial in tl["states"](width, pairs):
            states = {initial: one}
            for e in word*k:
                step = {}
                for state, poly in states.items():
                    if isinstance(e, int):
                        dest = tl["cap"](state, abs(e)-1)
                        step[state] = add(step.get(state, {}), poly)
                        if dest is not None:
                            term = shift(poly, 1 if e > 0 else -1)
                            if dest == state:
                                term = mul(term, delta)
                            step[dest] = add(step.get(dest, {}), term)
                    else:
                        op, i = e[0], e[1]-1
                        if op == "cup":
                            t = tuple(j+2 if j >= i else j for j in state)
                            dest = t[:i]+(i+1, i)+t[i:]
                        else:
                            t = tl["cap"](state, i)
                            if t is None:
                                continue
                            dest = base["strip"](t, i)
                            if t == state:
                                poly = mul(delta, poly)
                        step[dest] = add(step.get(dest, {}), poly)
                states = {state: f for state, f in step.items() if f}
            out = add(out, states.get(initial, {}))
        v = shift(out, phase*k, (-1)**((writhe*k) % 2))
        assert all(j % 2 == 0 for j in v)
        return {j//2: a for j, a in v.items()}

    def derivatives(p, k):
        return [sum(c*n**d for n, c in p.items()) for d in range(k+1)]

    def raised(p, k):
        out = one
        for _ in range(k):
            out = mul(out, p)
        return out

    r = width//2
    for k in range(1, count+1):
        target = moment(f, k)*factorial(k)
        assert derivatives(direct(r-1, k), k) == [0]*k+[target], (w, f, k, direct(r-1, k))
        for j in range(r-1):
            assert not any(derivatives(direct(j, k), k))
        # Eliminate the unknown simple eigenvalue by two consecutive powers.
        diff = base["sub"](raised(direct(r, k), k+1), raised(direct(r, k+1), k))
        assert derivatives(diff, k) == [0]*k+[(k+1)*(-2)**k*target], (w, f, k, diff)
    return f


def self_test():
    def full(a, b, sign=1):
        return list(range(a, b-1))+[sign*(b-1)]*2+list(range(2-b, -a+1))

    examples = ([[1]], [[-1, -1], [-1, 0]], [[0, 0, 0], [0, -1, -1], [0, -1, 0]])
    for r in (1, 2, 3):
        w = 2*r+1
        pieces = [["cup", 1]]*r+full(1, 2*r+2)
        if r > 1:
            pieces += full(3, 2*r+4, -1)+full(2, 2*r+4)
        pieces += [["cap", 2*r+2]]*r
        assert check(w, pieces, 1, 3) == examples[r-1]
    word = [["cup", 6]]+full(1, 6)+[["cap", 1]]
    assert check(5, word, 2, 3) == [[1, 1], [0, 1]]
    assert check(5, [3, 3, ["cap", 1], ["cup", 4]], 2, 2) == [[0, 0], [0, 0]]
    print("Linking moments and independent traces passed at widths three, five and seven.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("width", nargs="?", type=int)
    parser.add_argument("events", nargs="?", type=json.loads)
    parser.add_argument("--layers", type=int, default=1)
    parser.add_argument("--power", type=int, default=2)
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.width is None or args.events is None or args.layers <= 0 or args.power <= 0:
        parser.error("provide a width and events, with positive layers and power")
    else:
        w, f, _ = linking(args.width, args.events*args.layers)
        a = moment(f, args.power)
        print(json.dumps({"linking": w, "F": f, "moment": a,
                          "period": args.layers*args.power,
                          "required_coefficient_times_period": (2+(-2)**args.power)*a}, indent=2))
