"""Test the ordering construction against independent subset and graph searches."""

from functools import cache
from itertools import combinations_with_replacement, product
from math import isqrt
from random import Random


def least_divisor(q):
    return next((d for d in range(2, isqrt(q) + 1) if q % d == 0), q)


def prefixes_avoid_zero(q, seq):
    total = 0
    for a in seq[:-1]:
        total = (total + a) % q
        if total == 0:
            return False
    return (total + seq[-1]) % q == 0 if seq else True


def order_changes(q, values):
    """The constructive proof. Assumes a valid short zero sum."""
    from math import gcd

    current = 0
    pending = list(values)
    output = []
    while len(pending) > 1:
        safe = next((i for i, a in enumerate(pending) if (current + a) % q), None)
        if safe is None:
            a = pending[0]
            assert pending == [a] * len(pending)
            order = q // gcd(q, a)
            m = values.count(a)
            middle = tuple(b for b in values if b != a)
            assert m > order and middle
            forbidden = set()
            partial = 0
            for b in middle[:-1]:
                partial = (partial + b) % q
                forbidden.add(-partial % q)
            j = next(j for j in range(m - order + 1, order) if j * a % q not in forbidden)
            return (a,) * j + middle + (a,) * (m - j)
        v = pending.pop(safe)
        output.append(v)
        current = (current + v) % q
    return tuple(output + pending)


def brute_order_exists(q, values):
    @cache
    def can_remove(remainder):
        if len(remainder) <= 1:
            return True
        for i in range(len(remainder)):
            rest = remainder[:i] + remainder[i + 1:]
            if sum(rest) % q and can_remove(rest):
                return True
        return False

    return can_remove(tuple(values))


def graph_visibility(q, x, y):
    k = sum(a != b for a, b in zip(x, y))
    color = sum(x) % q
    assert sum(y) % q == color
    layer = {x}
    for i in range(k):
        next_layer = set()
        for v in layer:
            for j in range(len(v)):
                if v[j] == y[j]:
                    continue
                w = v[:j] + (y[j],) + v[j+1:]
                if w == y or sum(w) % q != color:
                    next_layer.add(w)
        layer = next_layer
    return y in layer


def main():
    checked = 0
    for q in range(2, 11):
        p = least_divisor(q)
        for size in range(2 * p):
            for vals in combinations_with_replacement(range(1, q), size):
                if sum(vals) % q:
                    continue
                ordered = order_changes(q, vals)
                assert sorted(ordered) == list(vals) and prefixes_avoid_zero(q, ordered)
                assert brute_order_exists(q, vals)
                checked += 1
        vals = (q // p,) * (2 * p)
        assert not brute_order_exists(q, vals)
        assert not graph_visibility(q, (0,) * len(vals), vals)
    print(f"Checked {checked:,} zero-sum multisets and the sharp obstruction for moduli 2 through 10.")

    random = Random(32)
    graph_checks = 0
    for q in (3, 5, 7, 9, 11, 13, 17):
        p = least_divisor(q)
        for _ in range(100):
            d = random.randrange(2, min(9, 2 * p))
            x = tuple(random.randrange(q) for _ in range(d))
            y = tuple(random.randrange(q) for _ in range(d-1))
            y += ((sum(x) - sum(y)) % q,)
            assert graph_visibility(q, x, y)
            graph_checks += 1
    print(f"Checked {graph_checks} equal-colour pairs directly in their geodesic intervals.")

    latin = 0
    for values in product(range(3), repeat=9):
        if any(len(set(values[i::3])) < 3 for i in range(3)):
            continue
        if any(len(set(values[i:i+3])) < 3 for i in range(0, 9, 3)):
            continue
        c = values[0]
        a = (values[3] - c) % 3
        b = (values[1] - c) % 3
        assert values == tuple((c + a*i + b*j) % 3 for i, j in product(range(3), repeat=2))
        latin += 1
    print(f"Checked all {latin} proper ternary two-coordinate slices.")


if __name__ == '__main__':
    main()
