#!/usr/bin/env python3
"""Check the component joins in notes/jones-pair-components.md."""
from fractions import Fraction
from math import factorial
from pathlib import Path
from runpy import run_path

cycles = run_path(str(Path(__file__).with_name("jones-sparse-cycles.py")))
sparse, tree = cycles["sparse"], cycles["tree"]


def examples(sparse):
    """Fixed classical words for each of the new joins."""
    def insert_triangle(word, parent, u, v, z):
        i = word.index(parent)
        word[i:i+1] = [u, v, parent, z, u, v, z]

    # One missing-edge triple meeting two components, with two triangles at 0.
    parallel = [0, 1, 7, 2, 8, 1, 9, 2, 0, 9, 8, 7]
    insert_triangle(parallel, 0, 3, 4, 10)
    insert_triangle(parallel, 0, 5, 6, 11)
    yield sparse["expand"](parallel, [0]*7, [9, 2, 2, 3, 3, 3, 3])

    # Three components joined by two identical three-pair supports.
    star = [9, 10, 0, 1, 2, 10, 9, 2, 1, 0]
    for i in range(3):
        insert_triangle(star, i, 3+2*i, 4+2*i, 11+i)
    yield sparse["expand"](star, [0]*9, [4]*3+[3]*6)

    # A square joining the two components at opposite pairs of vertices.
    path = [0, 6, 7, 0, 8, 9, 7, 6, 1, 9, 8, 1]
    insert_triangle(path, 0, 2, 3, 10)
    insert_triangle(path, 1, 4, 5, 11)
    yield sparse["expand"](path, [0]*6, [6, 4, 3, 3, 3, 3])


def erased(sparse):
    # One opposite-sign cancellation frees a pair on a triangle. Its
    # members now meet two pairs each in the remaining graph.
    word = [0, 0]
    for i in range(3):
        j, z = 2*i+1, 7+i
        word[word.index(0):word.index(0)+1] = [j, j+1, 0, z, j, j+1, z]
    i = word.index(1)
    word[i:i+1] = [10, 1, 10]
    return sparse["expand"](word, [0, 1]+[0]*5, [10, 1]+[3]*5)


def check_series():
    Taylor = cycles["triangle"]["Taylor"]
    X = Taylor([Fraction(-1, factorial(i)) for i in range(6)])
    q = 2-X-X**-1
    C = (1-X**2)/q
    B = (q-1)*C
    Z = C+X**2+B*X**2
    P = B*X**2/Z
    for a, k in [(1, 1), (3, 1), (3, 2), (7, 2)]:
        A = a+4
        bracket = (X**(-2*A)*(X**(4*k)-1)
                   +(q-2)*(X**(-A-a)+2*X**(-A-2))*(X**(2*k)-1)
                   +(q-2)*(q-4)*X**-A*(X**k-1))
        factor = P**3*Z*X**-4/(q-1)**2
        assert (factor*bracket).c == [0]*5+[3*k*(a-1)]
        agree = X**(-2*A)*(X**(4*k)-1)+(q-2)*X**(-A-a)*(X**(2*k)-1)
        assert (-(X**2-1)*factor*agree).c == [0]*5+[6*k]


def check_formal():
    flow = sparse["flow"]
    # Two positive twins on each side of a square, with an old pair
    # at each end. The other two pairs have no negative representatives.
    base = [0, 2, 3, 0, 4, 5, 3, 2, 1, 5, 4, 1]
    word, signs = sparse["expand"](base, [0, 0], [2, 2])
    data = flow["binary_data"](word, signs)
    assert len(data[0]) == 6
    edges = [(0, 2), (2, 3), (1, 3)]
    assert tree["polynomial"](edges, [], [0, 0, 2, 2]) == flow["evaluate"](*data)
    # A star representing two three-pair labels. Only the original
    # three pairs have negative representatives.
    base = [3, 4, 0, 1, 2, 4, 3, 2, 1, 0]
    word, signs = sparse["expand"](base, [0]*3, [2]*3)
    data = flow["binary_data"](word, signs)
    assert len(data[0]) == 6
    star = tree["promote"]([], [(0, 1, 2)]*2, [0]*3)
    assert star[2] == [0, 0, 0, 3] and not star[3]
    assert tree["polynomial"](*star[:3]) == flow["evaluate"](*data)
    # The additional triangle on the present edge changes the fifth term.
    # This formal test only needs the binary sum, without a plane word.
    both = [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)]
    labels = [(1, 2, 5)]*2+[(1, 2), (3, 4)]
    assert tree["promote"](both, labels, [1]*6)[3] == 24
    assert tree["compare"](both, labels, [1]*6) == (0, -210)


def self_test():
    check_series()
    for (word, signs), expected in zip(examples(sparse), [(-12, -126), (-30, -264), (-24, -228)],
                                       strict=True):
        info = cycles["analyze"](word, signs)
        part, = info["summands"]
        assert not info["erased"] and (part["fourth"], part["fifth"]) == expected
        if part["outside_nonedges"] == 4:
            assert part["new_marks"] == 2
        elif part["outside_nonedges"] == 6:
            assert part["exceptional_star"]
        else:
            assert part["extra_paths"] == 1
    info = cycles["analyze"](*erased(sparse))
    assert info["erased"] == 2 and info["result"] == "Jones differs from one"
    proof = info.get("before_erasure", info["summands"][0])
    assert (proof["fourth"], proof["fifth"]) == (-6, -168)
    check_formal()
    print("Verified the path, star, two missing edges and the extra triangle correction.")


if __name__ == "__main__":
    self_test()
