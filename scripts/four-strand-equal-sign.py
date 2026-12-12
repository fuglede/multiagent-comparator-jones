"""Short positive runs in notes/four-strand-equal-sign-alternating.md.

For each pair of continued fractions, test the derivative identity and
solve the quadratic for the two outside powers over the integers.
"""
from itertools import combinations
from math import isqrt


def pieces(positive, negative):
    # Distribute the positive letters strictly between the end B's.
    for positions in combinations(range(1, positive+negative-1), positive):
        word = "".join("a" if j in positions else "B" for j in range(positive+negative))
        a, b, q, d = 1, 0, 0, 1
        for letter in word:
            if letter == "a":
                b, d = b+a, d+q
            else:
                a, q = a+b, q+d
        if q % 2:
            yield word, a, b, q, d


def solve(total, q, Q, a, d, A, D, sign):
    # The two factors of (9), scaled by qQ, are x-2qQ*i and y+2qQ*i.
    product = q*Q
    x = (1+2*total)*product+2*(a*Q+D*q)
    y = product+2*(d*Q+A*q)
    target = (product+2*(q+Q))**2-2*sign*product
    disc = (x+y)**2-4*target
    if disc < 0 or isqrt(disc)**2 != disc:
        return
    root = isqrt(disc)
    for difference in {root, -root}:
        i, rem = divmod(x-y+difference, 4*product)
        if rem == 0:
            yield i, total-i


def main():
    rows = 0
    survivors = set()
    for u, v in ((0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 3), (1, 3)):
        for w in (-5, -3, -1, 1, 3, 5):
            expected = max(2, u)+max(2, v)-w-1
            sign = (-1)**(((w+1)//2) % 2)
            correction = {-3: -8, 5: 8}.get(w, 0)
            for length in (range(4, 9) if w == -5 and v <= 2 else [expected]):
                total = w-2+length-u-v
                for m in range(2, length-1):
                    n = length-m
                    for g, a, _, q, d in pieces(u, m):
                        for h, A, _, Q, D in pieces(v, n):
                            rows += 1
                            left = (q+4-a-d-u+m)*(Q+1)+(Q+4-A-D-v+n)*(q+1)
                            if left != (total+3)*(q+1)*(Q+1)+correction:
                                continue
                            for i, k in solve(total, q, Q, a, d, A, D, sign):
                                survivors.add((g, h, i, k, w))
    assert rows == 472
    assert survivors == {("BBB", "BaaaB", -1, 0, -1), ("BBB", "BaaaB", 0, -1, -1)}
    print(f"{rows} matrix pairs checked")
    for row in sorted(survivors):
        print(row)


if __name__ == "__main__":
    main()
