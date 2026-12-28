"""Direct check of (8) for m=4 at the four lengths outside maximum_four.
Uses unbounded integers. No interval, weighted or floating-point tests.
Run with Python 3.8 or later. The input is the inequalities in the paper.
"""
from itertools import combinations
from math import comb, isqrt


def t(n):
    return comb(n+1, 2)


def excesses(total):
    # All ordered lists of four nonnegative integers summing to total.
    for a, b, c in combinations(range(total+3), 3):
        yield a, b-a-1, c-b-1, total+2-c


def check(length, v, use_slice_order):
    pairs = list(combinations(range(4), 2))
    F = sum((v[i]+1)*v[j] for i, j in combinations(range(5), 2))
    G = 3*length - comb(6, 4) - F
    if not sum(map(t, v)) <= length:
        raise ValueError("Comparison ideal is too large")
    count, best, witness = 0, None, None
    # t(w[0]) <= length forces w[0] <= floor((sqrt(1+8*length)-1)/2).
    top = (isqrt(8*length+1)-1)//2
    for increasing in combinations(range(1, top+1), 4):
        w = increasing[::-1]
        unused = length - sum(map(t, w))
        if unused < 0:
            continue
        P = sum(t(w[i]-w[j])-t(j-i) for i, j in pairs)
        for e in excesses(unused):
            L = [t(w[i])+e[i] for i in range(4)] + [0]
            b = [L[i]-L[i+1]-w[i] for i in range(4)]
            if min(b) < 0:
                continue
            # For consecutive widths, stability gives e[i-1] >= e[i] + ceil(e[i]/w[i]).
            if use_slice_order and any(w[i-1] == w[i]+1 and
                    w[i]*e[i-1] < (w[i]+1)*e[i] for i in range(1,4)):
                continue
            a = [(isqrt(8*x+1)-1)//2 for x in e]
            loss = P + sum(max(0, e[i]+e[j]-(1+a[i])*b[j]) for i, j in pairs)
            count += 1
            if best is None or loss < best:
                best, witness = loss, (w, e)
    print(f"length={length} F={F} G={G} tested={count} minimum_loss={best}")
    if not use_slice_order:
        print(f"  Negative control, deliberately omitted the slice-order condition. Candidate {witness}")
        if best is None or best > G:
            raise SystemExit('Expected the negative control to leave a candidate')
        return
    if best is None or best <= G:
        raise SystemExit(f"Unresolved tuple {witness}")
    print(f"  T upper for m=4: {9*length-30-2*best}, comparison lower: {3*length+2*F}")


if __name__ == "__main__":
    for length in [44, 45, 48, 49]:
        check(length, (6, 4, 3, 2, 1) if length <= 45 else (6, 5, 3, 2, 1), True)
    check(49, (6, 5, 3, 2, 1), False)

