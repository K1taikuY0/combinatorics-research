"""Verify small optima and large cycle-square witnesses using graph distances."""

from collections import deque
from itertools import combinations, product


def adjacency(order):
    return [
        {(vertex + step) % order for step in (-2, -1, 1, 2)}
        for vertex in range(order)
    ]


def distances(graph, source, blocked=frozenset()):
    """Reach blocked vertices as endpoints, without continuing from them."""
    reached = {source: 0}
    pending = deque([source])
    while pending:
        vertex = pending.popleft()
        for neighbor in graph[vertex] - reached.keys():
            reached[neighbor] = reached[vertex] + 1
            if neighbor not in blocked:
                pending.append(neighbor)
    return reached


def visible(graph, baseline, selected):
    marked = set(selected)
    for source in selected:
        avoiding = distances(graph, source, marked)
        if any(avoiding.get(target) != baseline[source][target] for target in selected):
            return False
    return True


def connected(graph, selected):
    outside = set(range(len(graph))) - set(selected)
    reached = distances(graph, selected[0], outside)
    return all(vertex in reached for vertex in selected)


def small_witness(order):
    if order <= 5:
        return tuple(range(order))
    if order <= 7:
        return (0, 1, 2, 3, 4)
    if order == 8:
        return (0, 1, 2, 4, 5)
    return (0, 1, 3, 4, 6, 7)


def six_witness(order):
    return tuple(i * order // 3 + offset for i in range(3) for offset in range(2))


def seven_witness(order):
    q = order // 7
    if q % 2 == 0:
        q -= 1
    r = (order - 7 * q) // 2
    return tuple(i * q + 2 * (i * r // 7) for i in range(7))


def connected_word(gaps):
    selected = [0]
    for gap in gaps:
        selected.append(selected[-1] + gap)
    return tuple(selected)


def main():
    candidates = words = examples = 0
    for order in range(3, 122):
        graph = adjacency(order)
        baseline = [distances(graph, source) for source in range(order)]
        small = small_witness(order)
        if order <= 19:
            # A larger visible set would have a next-size subset and a rotation
            # taking one of those vertices to zero.
            for remaining in combinations(range(1, order), len(small)):
                candidate = (0, *remaining)
                assert not visible(graph, baseline, candidate), (order, candidate)
                candidates += 1

        if order <= 11:
            assert visible(graph, baseline, small), (order, small)
            assert connected(graph, small), (order, small)
            examples += 1

        if order >= 9:
            six = six_witness(order)
            assert len(set(six)) == 6 and visible(graph, baseline, six), (order, six)
            examples += 1

        if order >= 21 and order % 2:
            seven = seven_witness(order)
            assert len(set(seven)) == 7 and visible(graph, baseline, seven), (order, seven)
            examples += 1

        if order >= 12:
            for word in product((1, 2), repeat=3):
                candidate = connected_word(word)
                assert connected(graph, candidate)
                assert visible(graph, baseline, candidate) == (word == (1, 2, 1)), (order, word)
                words += 1
            for word in product((1, 2), repeat=4):
                candidate = connected_word(word)
                assert connected(graph, candidate)
                assert not visible(graph, baseline, candidate), (order, word)
                words += 1

    print(f"Checked {candidates:,} small normalized subsets, {examples:,} witnesses, "
          f"and {words:,} connected words through order 121.")


if __name__ == "__main__":
    main()
