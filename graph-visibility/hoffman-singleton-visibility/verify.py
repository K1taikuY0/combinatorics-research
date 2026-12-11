"""Independently check the explicit Hoffman–Singleton coloring by shortest paths."""

from collections import deque
from itertools import combinations


ROWS = (
    (0, 1, 2, 0, 1),
    (1, 0, 2, 1, 2),
    (1, 0, 0, 2, 1),
    (0, 1, 0, 2, 1),
    (0, 1, 0, 2, 1),
    (2, 2, 1, 0, 0),
    (1, 0, 0, 2, 2),
    (2, 1, 0, 2, 0),
    (0, 0, 1, 2, 2),
    (1, 0, 0, 2, 2),
)


def build_graph():
    graph = {v: set() for v in range(50)}

    def join(left, right):
        graph[left].add(right)
        graph[right].add(left)

    for row in range(5):
        for column in range(5):
            join(5 * row + column, 5 * row + (column + 1) % 5)
            join(25 + 5 * row + column, 25 + 5 * row + (column + 2) % 5)
            for other_row in range(5):
                image = (column + row * other_row) % 5
                join(5 * row + column, 25 + 5 * other_row + image)
    return graph


def distances(graph, source, blocked=()):
    """Blocked vertices can be reached as endpoints but cannot be internal."""
    result = {source: 0}
    queue = deque([source])
    while queue:
        current = queue.popleft()
        for target in graph[current] - result.keys():
            result[target] = result[current] + 1
            if target not in blocked:
                queue.append(target)
    return result


def main():
    graph = build_graph()
    paint = tuple(color for row in ROWS for color in row)
    assert all(v not in neighbors and len(neighbors) == 7 for v, neighbors in graph.items())
    pairs = list(combinations(graph, 2))
    for left, right in pairs:
        expected = 0 if right in graph[left] else 1
        assert len(graph[left] & graph[right]) == expected, (left, right)

    totals = tuple(paint.count(color) for color in range(3))
    assert totals == (19, 15, 16)
    assert all(sum(paint[v] == paint[w] for w in graph[v]) <= 1 for v in graph)
    checked_pairs = 0
    for left in graph:
        blocked = {v for v in graph if paint[v] == paint[left]}
        clean = distances(graph, left)
        visible = distances(graph, left, blocked)
        assert len(clean) == 50 and max(clean.values()) == 2
        for right in blocked:
            if left < right:
                assert visible.get(right) == clean[right], (left, right)
                checked_pairs += 1

        branches = [v for neighbor in graph[left] for v in graph[neighbor] if v != left]
        ball = [left, *graph[left], *branches]
        assert len(branches) == 42 and sorted(ball) == list(graph)

    print(f"Checked {len(pairs)} common-neighbor counts, 50 radius-two partitions, "
          f"and {checked_pairs} same-color pairs. Color class sizes: {totals}.")


if __name__ == "__main__":
    main()
