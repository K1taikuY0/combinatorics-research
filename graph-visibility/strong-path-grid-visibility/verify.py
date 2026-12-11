"""Check strong-grid coloring constructions using shortest-path searches."""

from collections import deque
from functools import cache
from itertools import product


def distance(a, b):
    return max(abs(x-y) for x, y in zip(a, b, strict=True))


def graph(widths):
    vertices = tuple(product(*(range(w) for w in widths)))
    return {v: [u for u in vertices if distance(v, u) == 1] for v in vertices}


def avoiding_lengths(edges, start, forbidden):
    lengths = {start: 0}
    queue = deque([start])
    while queue:
        v = queue.popleft()
        for u in edges[v]:
            if u not in lengths:
                lengths[u] = lengths[v] + 1
                if u not in forbidden:
                    queue.append(u)
    return lengths


def check(widths, color, kind):
    edges = graph(widths)
    groups = {}
    for v in edges:
        groups.setdefault(color(v), set()).add(v)
    compared = 0
    for members in groups.values():
        for v in edges:
            found = avoiding_lengths(edges, v, members)
            for u in edges:
                matches = v in members, u in members
                if kind == 'outer' and not any(matches):
                    continue
                if kind == 'dual' and matches[0] != matches[1]:
                    continue
                assert found.get(u) == distance(v, u), (widths, kind, v, u, members)
                compared += 1
    return compared


def strips(width, palette):
    """Exhaust five-row colorings under necessary horizontal routes."""
    rows = tuple(product(range(palette), repeat=width))
    legal = {}
    for d in range(2, 5):
        for a, b in product(range(width), repeat=2):
            if abs(a-b) <= d:
                legal[d, a, b] = tuple(seq for seq in product(range(width), repeat=d-1)
                    if all(abs(x-y) <= 1 for x, y in zip((a,)+seq, seq+(b,))))

    @cache
    def valid(window):
        d = len(window)-1
        for a, b in product(range(width), repeat=2):
            if (d, a, b) not in legal:
                continue
            endpoints = window[0][a], window[-1][b]
            for c in range(palette):
                if (endpoints[0] == c) != (endpoints[1] == c):
                    continue
                if not any(all(window[i][j] != c for i, j in enumerate(seq, 1))
                           for seq in legal[d, a, b]):
                    return False
        return True

    histories = [()]
    counts = [1]
    for i in range(5):
        histories = [history + (row,) for history in histories for row in rows
                     if (i != 0 or row[0] == 0)
                     and all(valid((history + (row,))[-(d+1):]) for d in range(2, i+1))]
        counts.append(len(histories))
    assert not histories, (width, palette)
    return counts


def main():
    total_queries = outer_queries = dual_queries = 0
    for widths in ((2, 6), (2, 3, 5), (2, 2, 5, 5)):
        total_queries += check(widths, lambda p: p[0], 'total')
    for widths in ((3, 7), (4, 6), (5, 6), (3, 5, 4), (4, 5, 4), (3, 3, 4, 4)):
        outer_queries += check(widths, lambda p: p[0] % (widths[0]-1), 'outer')
    for widths in ((3, 3), (3, 4), (3, 3, 8), (3, 4, 8), (3, 4, 4, 5)):
        marked = {(0, 0), (0, 2), (1, 1)} if widths[1] == 3 else {
            (0, 0), (0, 1), (1, 0), (1, 2), (2, 0), (2, 1)}
        dual_queries += check(widths, lambda p: int(p[:2] not in marked), 'dual')
    for widths in ((3, 5), (4, 4), (3, 5, 6), (4, 4, 4), (4, 5, 6), (4, 4, 4, 5)):
        def parity_color(p):
            if widths[0] == 3 and p[0] == 2:
                return 2
            return 2 * (p[0]//2) + (p[0]+p[1]) % 2
        dual_queries += check(widths, parity_color, 'dual')
    print(f'Checked {total_queries:,} total, {outer_queries:,} outer, and {dual_queries:,} dual queries.')
    for w, k in ((3, 2), (4, 3)):
        print(f'Five rows, width {w}, {k} colors: {strips(w,k)} surviving prefixes.')


if __name__ == '__main__':
    main()
