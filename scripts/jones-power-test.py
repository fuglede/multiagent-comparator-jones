#!/usr/bin/env python3
"""Check one base braid for the large twisted-power theorem.

Example: python3 scripts/jones-power-test.py 5 1 2 3 4
Use signed, one-based Artin generators in multiplication order.
See notes/jones-large-twisted-powers.md for the statement and proof.
"""

import argparse
import json
from itertools import combinations
from math import comb, gcd


def rotation(n):
    return tuple(range(1, n))


def inverse(word):
    return tuple(-i for i in reversed(word))


def permutation(n, word):
    p = list(range(n))
    for c in word:
        i = abs(c) - 1
        p[i], p[i + 1] = p[i + 1], p[i]
    return p


def arrange(first, pairs, order):
    """Move adjacent pairs to the given order, optionally swapping ends."""
    labels = [x for x in pairs]
    word = []
    for i, x in enumerate(order):
        j = next(j for j in range(i, len(labels)) if x in labels[j])
        while j > i:
            a = first+2*(j-1)
            word.extend((a+1, a, a+2, a+1))
            labels[j-1], labels[j] = labels[j], labels[j-1]
            j -= 1
        if labels[i][0] != x:
            word.append(first+2*i)
    return tuple(word)


def cycle_length(p):
    i = p[0]
    count = 1
    while i != 0:
        i = p[i]
        count += 1
    return count


def linking(p, word):
    """Pairwise linking numbers of b^N, indexed by cyclic distance."""
    n = len(p)
    position = [0] * n
    j = 0
    for i in range(n):
        position[j] = i
        j = p[j]
    strands = list(range(n))
    totals = [0] * (n // 2 + 1)
    for c in word:
        i = abs(c) - 1
        a, b = strands[i:i + 2]
        d = abs(position[a] - position[b])
        totals[min(d, n - d)] += 1 if c > 0 else -1
        strands[i], strands[i + 1] = b, a
    for h in range(1, (n + 1) // 2):
        assert totals[h] % 2 == 0
        totals[h] //= 2
    return totals[1:]


def states(n, j):
    """Match each closing endpoint to the last available opening endpoint."""
    for closes in combinations(range(n), j):
        stack = []
        mate = [-1] * n
        for i in range(n):
            if i not in closes:
                stack.append(i)
            elif stack:
                a = stack.pop()
                mate[a], mate[i] = i, a
            else:
                break
        else:
            yield tuple(mate)


def cap(state, i):
    """Null if two free ends are lost. An unchanged state signifies a loop."""
    a, b = state[i:i + 2]
    if a == i + 1:
        return state
    if a == b == -1:
        return None
    dest = list(state)
    dest[i], dest[i + 1] = i + 1, i
    if a >= 0:
        dest[a] = b
    if b >= 0:
        dest[b] = a
    return tuple(dest)


def add_shift(out, poly, shift=0, sign=1):
    for k, v in poly.items():
        degree = k + shift
        val = out.get(degree, 0) + sign * v
        if val:
            out[degree] = val
        else:
            out.pop(degree, None)


def advance(vector, step, sign):
    """One crossing on sparse columns over Z[q,q^-1]."""
    out = {}
    for i, poly in vector.items():
        dest = step[i]
        if dest == i:
            add_shift(out.setdefault(i, {}), poly, 2 * sign, -1)
        else:
            add_shift(out.setdefault(i, {}), poly)
            if dest is not None:
                add_shift(out.setdefault(dest, {}), poly, sign)
    return {i: poly for i, poly in out.items() if poly}


def traces(n, j, word, exponents):
    """Yield the requested power traces in increasing order."""
    basis = list(states(n, j))
    assert len(basis) == comb(n, j) - (comb(n, j - 1) if j else 0)
    index = {x: i for i, x in enumerate(basis)}
    caps = {i: tuple(index.get(cap(x, i)) for x in basis)
            for i in {abs(c) - 1 for c in word}}
    steps = [(caps[abs(c) - 1], 1 if c > 0 else -1) for c in reversed(word)]
    columns = [{i: {0: 1}} for i in range(len(basis))]
    previous = 0
    for k in sorted(set(exponents)):
        for _ in range(k - previous):
            for step, sign in steps:
                columns = [advance(v, step, sign) for v in columns]
        trace = {}
        for i, vector in enumerate(columns):
            add_shift(trace, vector.get(i, {}))
        yield k, trace
        previous = k


def radical(n):
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
        p += 1
    return r * n


def tests(n, d):
    """d includes the extra monomial in block one."""
    r = radical(n)
    if all(r % i for i in range(2, r)):
        return [k for k in range(1, d // 2 + 1) if k % r]
    return sorted({abs(1 + r * i) for i in range(-(d // 2), d - d // 2)})


def multiply(*factors):
    out = []
    for factor in factors:
        for i in factor:
            if out and out[-1] == -i:
                out.pop()
            else:
                out.append(i)
    return tuple(out)


def free_action(n, word, repeats=1):
    """Artin's faithful action, recorded on the ordered free generators."""
    images = [(i,) for i in range(1, n + 1)]
    for _ in range(repeats):
        for c in word:
            i = abs(c) - 1
            a, b = images[i:i + 2]
            if c > 0:
                images[i], images[i + 1] = b, multiply(inverse(b), a, b)
            else:
                images[i], images[i + 1] = multiply(a, b, inverse(a)), a
    return images


def check(n, word):
    if n < 2 or any(not 1 <= abs(c) < n for c in word):
        raise ValueError("use at least two strands and indices from 1 to strands-1")
    p = permutation(n, word)
    if cycle_length(p) != n:
        return {"result": "fails large-power test", "reason": "permutation has multiple cycles"}
    w = sum(1 if i > 0 else -1 for i in word)
    r, rem = divmod(w, n - 1)
    if rem or gcd(r, n) != 1:
        return {"result": "fails large-power test", "reason": "base writhe", "writhe": w}
    for h, value in enumerate(linking(p, word), 1):
        if value != r:
            return {"result": "fails large-power test", "reason": "linking number",
                    "distance": h, "actual": value, "expected": r}

    checked = {}
    for j in range(1, n // 2 + 1):
        dim = comb(n, j) - comb(n, j - 1)
        exponents = tests(n, dim + int(j == 1))
        checked[j] = []
        for k, trace in traces(n, j, word, exponents):
            if j == 1:
                add_shift(trace, {0: 1}, 2 * r * k)
            checked[j].append(k)
            if trace:
                degree = max(trace)
                return {"result": "fails large-power test", "reason": "nonzero trace difference",
                        "block": j, "power": k, "q_degree": degree,
                        "coefficient": trace[degree]}

    target = rotation(n) if r > 0 else inverse(rotation(n))
    lhs = free_action(n, word, n)
    rhs = free_action(n, target, n * abs(r))
    if lhs == rhs:
        return {"result": "periodic", "r": r, "checks": checked}
    witness = next(i + 1 for i in range(n) if lhs[i] != rhs[i])
    # Choose the smallest compatible positive power above the sufficient
    # nontriviality bound from the fractional Dehn twist coefficient.
    bound = (n - 1) * (n * (n - 1) + 1)
    power = bound + 1 + (pow(r, -1, n) - bound - 1) % n
    twist = (1 - power * r) // n
    return {"result": "nonperiodic pass, independently verify candidate",
            "checks": checked, "r": r, "free_generator": witness,
            "power": power, "full_twists": twist}


def self_test():
    for n in range(2, 8):
        rot = rotation(n)
        conjugator = (1, -2) if n >= 3 else (1,)
        for word in (rot, conjugator + inverse(rot) + inverse(conjugator)):
            assert check(n, word)["result"] == "periodic"
        for j in range(n // 2 + 1):
            size = comb(n, j) - (comb(n, j - 1) if j else 0)
            shift = 2 * j * (n - j + 1)
            assert dict(traces(n, j, rot, (n,)))[n] == {shift: size}
    base = (1, 2, 2, 2, 3, -2, -2)
    assert check(4, base)["reason"] == "linking number"
    for n, word in [(4, base), (5, rotation(5) + (1, 1, -3, -3)),
                    (6, rotation(6) + (1, 1, 3, 3, -2, -2))]:
        total = 0
        for j, lk in enumerate(linking(permutation(n, word), word), 1):
            trace = dict(traces(n, j, word, (1,)))[1]
            total += sum(e * c for e, c in trace.items())
            assert total == -2 * lk
    # Insertion from Proofs/FiveStrandBigelowInsertion.lean. Both Burau
    # traces pass. The other block must distinguish the insertion.
    u = (-3, 2, 1, 1, 2, 4, 4, 4, 3, 2)
    v = (-4, 3, 2, -1, -1, 2, 1, 1, 2, 2, 1, 4, 4, 4, 4, 4)
    f = inverse(u) + (4,) + u
    g = inverse(v) + (4, 3, 2, 1, 1, 2, 3, 4) + v
    result = check(5, rotation(5) + f + g + inverse(f) + inverse(g))
    assert (result["block"], result["power"], result["q_degree"],
            result["coefficient"]) == (2, 1, 72, -1)
    assert free_action(4, (1, 2, 1)) == free_action(4, (2, 1, 2))
    assert free_action(4, (1, 2, -2, -1)) == free_action(4, ())
    assert free_action(4, (1, 2, 2, 2, 3, -2, -2), 4) != free_action(4, rotation(4), 4)
    print("Rotation, full-twist, trace and Artin checks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("strands", type=int, nargs="?")
    parser.add_argument("word", type=int, nargs="*")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if args.strands is None:
        parser.error("supply the number of strands and a braid word")
    try:
        answer = check(args.strands, args.word)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(answer, indent=2))


if __name__ == "__main__":
    main()
