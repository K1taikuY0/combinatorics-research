"""Check the constructive part of the diameter-two equality proof."""

from collections import deque
from itertools import combinations, product


def graph(order, edges):
    adjacency = [set() for _ in range(order)]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    return adjacency


def completion(core, colours):
    """Return the completed graph and its extending proper colouring."""
    order = len(core)
    palette = set(colours)
    assert len(palette) >= 3
    result = [set(row) for row in core]
    extending = list(colours)

    def connector(colour, neighbours):
        vertex = len(result)
        result.append(set(neighbours))
        extending.append(colour)
        for u in neighbours:
            result[u].add(vertex)

    for u in range(order):
        for colour in sorted(palette - {colours[u]}):
            connector(colour, (u,))
    for u, v in combinations(range(order), 2):
        if v not in core[u] and core[u].isdisjoint(core[v]):
            colour = min(palette - {colours[u], colours[v]})
            connector(colour, (u, v))
    for u, v in combinations(range(order, len(result)), 2):
        if extending[u] != extending[v]:
            result[u].add(v)
            result[v].add(u)
    return result, extending


def distances(adjacency, source, blocked=frozenset()):
    seen = {source: 0}
    stack = deque([source])
    while stack:
        u = stack.popleft()
        for v in adjacency[u] - blocked:
            if v not in seen:
                seen[v] = seen[u] + 1
                stack.append(v)
    return seen


def check_completion(core, colours):
    result, extending = completion(core, colours)
    order = len(core)
    assert all(extending[u] != extending[v]
               for u, neighbours in enumerate(result) for v in neighbours)
    for u, row in enumerate(core):
        assert {v for v in result[u] if v < order} == row
    for u in range(len(result)):
        seen = distances(result, u)
        assert len(seen) == len(result) and max(seen.values()) <= 2
    for u, v in combinations(range(order), 2):
        old_common = core[u] & core[v]
        if old_common:
            assert result[u] & result[v] == old_common
    return result


def all_small_cores():
    count = 0
    for palette in (3, 4, 5):
        colours = tuple(v % palette for v in range(5))
        candidates = [pair for pair in combinations(range(5), 2)
                      if colours[pair[0]] != colours[pair[1]]]
        for inclusion in product((False, True), repeat=len(candidates)):
            core = graph(5, (edge for edge, used in zip(candidates, inclusion) if used))
            check_completion(core, colours)
            count += 1
    return count


def check_encoded_cycles():
    count = 0
    for size in range(4, 9):
        triples = [(i, (i + 1) % size, size + i) for i in range(size)]
        colours = [i % 3 for i in range(size)]
        colours += [min({0, 1, 2} - {colours[u], colours[v]}) for u, v, _ in triples]
        edges = [(x, center) for u, v, center in triples for x in (u, v)]
        result = check_completion(graph(2 * size, edges), colours)
        for u, v, center in triples:
            assert distances(result, u)[v] == 2
            assert distances(result, u, {center}).get(v, float("inf")) > 2
            count += 1
    return count


def check_chaubal_example():
    # The graph G_11 in arXiv:2610.39430, Section 3.1.
    edges = [
        (0, 1), (1, 2), (2, 3), (3, 0),
        (4, 0), (4, 1), (5, 1), (5, 2),
        (6, 2), (6, 3), (7, 3), (7, 0),
        (8, 4), (8, 6), (9, 5), (9, 7),
        *((10, v) for v in range(4, 10)),
    ]
    core = graph(11, edges)
    colours = [1, 2, 1, 2, 0, 0, 0, 0, 1, 1, 2]
    result = check_completion(core, colours)
    constraints = [
        {u, v, *(core[u] & core[v])}
        for u, v in combinations(range(11), 2)
        if v not in core[u]
    ]
    for colouring in product((False, True), repeat=11):
        assert any(len({colouring[v] for v in pair}) == 1 for pair in constraints)
    return len(result)


def main():
    print(f"Checked completions for {all_small_cores():,} five-vertex inputs.")
    print(f"Checked {check_encoded_cycles()} unique geodesics in encoded hypergraph cycles.")
    order = check_chaubal_example()
    print(f"Verified the {order}-vertex completion of Chaubal's example has both numbers 3.")


if __name__ == "__main__":
    main()
