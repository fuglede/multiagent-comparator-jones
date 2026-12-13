#!/usr/bin/env python3
"""Boundary certificates in four-strand-centralizer-positive.md.

Check a small set of integer continuants, 17 Laurent equations and
13 fixed conjugators. No search for conjugators is needed.
"""

from itertools import combinations
from pathlib import Path
import runpy

here = Path(__file__).parent
central = runpy.run_path(str(here / "four-strand-centralizer.py"))
transfer = central["transfer"]
representatives = runpy.run_path(str(here / "four-strand-unknot-classes.py"))["representatives"]
free_action = runpy.run_path(str(here / "jones-power-test.py"))["free_action"]

# Nondecreasing by lexicographic comparison with the reversed list only.
# Each value is the index in the unknot list and a conjugating braid.
certificates = {
    (2,): (0, "bCB"),
    (1, 1, 5): (0, "bbcabcbcabababcaBABB"),
    (1, 3, 3): (1, "bbcabcbcABA"),
    (1, 1, 1): (0, "bbabcb"),
    (1,): (0, "b"),
    (1, 1, 1, 1, 7): (0, "bbcabcbcababcabbcabACACBABBBABB"),
    (1, 1, 1, 3, 5): (1, "bbcabcbcabbcabbcABBAABAAAAB"),
    (1, 2, 1, 1, 1, 3, 2): (1, "bbcabbcbAABBBABBAABAA"),
    (1, 2, 1, 2, 1, 2, 2): (2, "bbcabbcbAABABAB"),
    (1, 3, 1, 2, 1, 1, 2): (1, "bbcabbcbbcaBAAB"),
    (1, 4, 1, 1, 1, 1, 2): (0, "bbcabbcbbcaBABB"),
    (1, 2, 1, 3, 2): (0, "bbcabbcbbaaCBAABCCBAABC"),
    (1, 4, 1, 1, 2): (0, "bbcabbbABCBACBAABC"),
}


def determinant(n, w, ns):
    """Integral fold of X in the original basis via powers of L and b."""
    r = len(ns)+1
    assert (n-sum(ns)-r) % 2 == 0 and 1+3*n-sum(ns) == w
    e = (n-sum(ns)-r)//2
    sign = (-1)**(e % 2)
    a, b, c, d = sign, 0, 0, sign
    for power in (0,)+ns:
        b, d = b+2*(power+1)*a, d+2*(power+1)*c
        a, c = a-b, c-d
    tau = a+d+c
    defect = (2*n+1)*(2-tau)+c-4*(-1)**(((w-3)//2) % 2)
    return defect, tau, e


def compositions(total):
    """Positive lists of odd length, up to reversal."""
    for size in range(1, total+1, 2):
        for cuts in combinations(range(1, total), size-1):
            ns = tuple(y-x for x, y in zip((0,)+cuts, cuts+(total,)))
            if ns <= ns[::-1]:
                yield ns


def action(word):
    letters = tuple(("abc".index(x.lower())+1)*(1 if x.islower() else -1) for x in word)
    return free_action(4, letters)


def verify_short_cases():
    tested, survived = 0, set()
    for n in range(-1, 4):
        for w in (-3, -1, 1, 3):
            for ns in compositions(3*n+1-w):
                defect, tau, e = determinant(n, w, ns)
                if defect:
                    continue
                tested += 1
                word = central["braid"](ns, e, 1, 0)
                fold = transfer["burau"](word, 2)
                assert sum(transfer["trace"](fold).values()) == tau
                values = transfer["polynomial_test"](word, fold, w)
                if values != "all" and 0 not in values:
                    continue
                assert ns not in survived
                survived.add(ns)
                index, conjugator = certificates[ns]
                target = list(representatives(w, tau))[index]
                rep = "".join(central["power"](g, m) for g, m in target)
                # Cycle the final L^-1 of the collected form to the front.
                reduced = ("C" + central["power"](central["delta"], e+len(ns)+1)
                           + "B" + "".join("ac"*(x-1)+"B" for x in ns))
                assert action(word) == action("ac"+reduced+"CA")
                assert action(reduced+conjugator) == action(conjugator+rep)
    assert tested == 17 and survived == set(certificates)


def verify_long_cases():
    for w in (3, 1, -1, -3):
        r = 15-w
        assert determinant(5, w, (1, 2)+(1,)*(r-4)+(2,))[0] != 0
    for e in (1, 3, 5, 7, 9):
        assert determinant(4, 3, (1,)*(9-e)+(1+e,))[0] != 0
    # Polynomial identity in n. Five points suffice since each matrix
    # product has at most three affine factors and the multiplier is linear.
    for w, c in zip((3, 1, -1, -3), (44, 36, 12, 4)):
        for n in range(10, 15):
            for g, first in [(-1, 2), (-1, 3), (1, 2)]:
                u = n-g
                last = n+5-first if g == -1 else u
                r = 3*n+2-w-(first+last-2)
                ns = (1,)*(u-1)+(first,)+(1,)*(r-u-2)+(last,)
                value = determinant(n, w, ns)[0]
                if g == 1:
                    assert value == -{3: 4, 1: 12, -1: 36, -3: 44}[w]
                elif first == 2:
                    assert value == c
                else:
                    assert value == c+4*(w+3)*n-4*n*n


if __name__ == "__main__":
    verify_long_cases()
    verify_short_cases()
    print("All determinant checks, 17 polynomial tests and 13 conjugacy certificates passed.")
