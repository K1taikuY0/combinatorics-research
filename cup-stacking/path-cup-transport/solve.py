"""Minimum total number of cups moved when stacking a path at a fixed vertex."""

import argparse


def minimum_cost(n, target):
    """Return the exact cost and a list of moves for vertices numbered from 0."""
    if n < 1 or not 0 <= target < n:
        raise ValueError('The target must be a vertex of a nonempty path')

    full = (1 << n) - 1
    costs = [{} for _ in range(full + 1)]
    choices = [{} for _ in range(full + 1)]
    for v in range(n):
        costs[1 << v][v] = 0

    for whole in range(1, full + 1):
        if whole.bit_count() == 1:
            continue
        sender = (whole - 1) & whole
        while sender:
            receiver = whole ^ sender
            m = sender.bit_count()
            for v, cost in costs[receiver].items():
                for u in (v - m, v + m):
                    if u not in costs[sender]:
                        continue
                    candidate = costs[sender][u] + cost + m
                    if v not in costs[whole] or candidate < costs[whole][v]:
                        costs[whole][v] = candidate
                        choices[whole][v] = sender, u
            sender = (sender - 1) & whole

    moves = []

    def emit(mask, v):
        if mask == 1 << v:
            return
        sender, u = choices[mask][v]
        emit(sender, u)
        emit(mask ^ sender, v)
        moves.append((u, v))

    emit(full, target)
    return costs[full][target], moves


def balanced_moves(n, target, start=0):
    """Construct a near-balanced play in n-1 moves, using 0-based vertices."""
    if n < 1 or not 0 <= target < n:
        raise ValueError('The target must be a vertex of a nonempty path')

    def play(size, root, place):
        if size == 1:
            return
        reverse = root > size - 1 - root
        t = size - 1 - root if reverse else root

        def oriented(i):
            return place(size - 1 - i if reverse else i)

        m = (size + 1) // 2 if t == 0 else size // 2
        first_len = size - m
        launch = t + m
        yield from play(m, launch - first_len, lambda i: oriented(first_len + i))
        yield from play(first_len, t, oriented)
        yield oriented(launch), oriented(t)

    yield from play(n, target, lambda i: start + i)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order', type=int)
    parser.add_argument('target', type=int, help='0-based final vertex')
    args = parser.parse_args()
    weight, moves = minimum_cost(args.order, args.target)
    print(f'Minimum cost: {weight}')
    for u, v in moves:
        print(u, v)


if __name__ == '__main__':
    main()
