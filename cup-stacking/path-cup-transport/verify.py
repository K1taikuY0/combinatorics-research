"""Compare the exact recurrence with the published table and literal play search."""

from functools import cache
from math import log, sqrt

from solve import balanced_moves, minimum_cost


# Table 1 of Gregor, Merino, Mütze and Verciani, using reflection symmetry.
PUBLISHED = (
    (0,), (1,), (3, 2), (4, 4), (6, 5, 6), (9, 7, 7),
    (11, 10, 9, 8), (12, 12, 12, 10), (14, 13, 14, 13, 12),
    (17, 15, 15, 15, 15), (19, 18, 17, 16, 17, 18),
    (22, 20, 20, 18, 18, 20),
)


def literal_minimum(n, target):
    @cache
    def solve(state):
        if state[target] == n:
            return 0
        best = float('inf')
        for u, stack in enumerate(state):
            if u == target or not stack:
                continue
            for v in (u - stack, u + stack):
                if 0 <= v < n and state[v]:
                    nxt = list(state)
                    nxt[u] = 0
                    nxt[v] += stack
                    best = min(best, stack + solve(tuple(nxt)))
        return best

    return solve((1,) * n)


def replay(n, target, moves):
    piles = [[u] for u in range(n)]
    cost = 0
    log_potential = 0
    steps = 0
    for u, v in moves:
        m = len(piles[u])
        assert 0 <= u < n and 0 <= v < n and piles[u] and piles[v] and abs(u-v) == m
        gain = sum((1 + abs(x-v)).bit_length() - (1 + abs(x-u)).bit_length() for x in piles[u])
        assert gain <= 5*m
        log_potential += gain
        piles[v].extend(piles[u])
        piles[u].clear()
        cost += m
        steps += 1
    assert sorted(piles[target]) == list(range(n)) and steps == n - 1
    assert n * (n.bit_length() - 1) <= log_potential + 4*n <= 5*cost + 4*n
    return cost


def main():
    table = direct = upper = 0
    scale = 1 / (2 * log(1 + sqrt(2)))
    for n, row in enumerate(PUBLISHED, 1):
        for t, expected in enumerate(row):
            value, moves = minimum_cost(n, t)
            assert value == expected == replay(n, t, moves)
            left, right = t + 0.5, n - t - 0.5
            potential = scale * (left * log(2 * left) + right * log(2 * right))
            assert potential - 1e-10 <= value <= potential + 2 * (n - 1) + 1e-10
            if n <= 10:
                assert literal_minimum(n, t) == value
                direct += 1
            table += 1
    for n in range(1, 101):
        for t in range(n):
            cost = replay(n, t, balanced_moves(n, t))
            assert 2*cost + 1 <= ((n-1).bit_length() + 1)*n
            upper += 1
    print(f'Checked {table} published reflection representatives, {direct} by literal-state search.')
    print(f'Replayed {upper:,} balanced constructions and checked their integer bounds.')


if __name__ == '__main__':
    main()
