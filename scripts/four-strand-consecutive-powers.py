"""Short integer check in notes/four-strand-consecutive-powers.md."""


def possible(M, w, Q, direction):
    D = (M*M-1)//4
    # direction +1 checks (10) and -1 checks (15).
    b, rem = divmod((Q-direction*w)*(M*Q-3*direction), (D+1)*Q-direction*M)
    return rem == 0 and (M*(4+direction*b)-w) % Q == 0


if __name__ == "__main__":
    cases = [(M, w, Q) for M in range(11, 101, 2) for w in (-1, 1)
             for Q in range(2, 4*(M-w)+1) if 4*(M-w) % Q == 0]
    for direction in (1, -1):
        assert not any(possible(*case, direction) for case in cases)
    print(f"{len(cases)} divisor cases in each direction, no pure pieces of length at least two")
