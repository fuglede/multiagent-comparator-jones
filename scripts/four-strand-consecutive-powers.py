"""Short integer check in notes/four-strand-consecutive-powers.md."""


def possible(M, w, Q):
    D = (M*M-1)//4
    b, rem = divmod((Q-w)*(M*Q-3), (D+1)*Q-M)
    return rem == 0 and (M*(4+b)-w) % Q == 0


if __name__ == "__main__":
    cases = [(M, w, Q) for M in range(11, 101, 2) for w in (-1, 1)
             for Q in range(2, 4*(M-w)+1) if 4*(M-w) % Q == 0]
    assert not any(possible(*case) for case in cases)
    print(f"{len(cases)} divisor cases, no pure pieces of length at least two")
