"""Check the visibility characterization with genuine, independently computed geodesics."""

from collections import deque
from itertools import combinations, product
from random import Random


def subdivision(order):
    pairs = tuple(combinations(range(order), 2))
    edges = {pair: order + index for index, pair in enumerate(pairs)}
    graph = [set() for _ in range(order + len(edges))]
    for (left, right), middle in edges.items():
        graph[middle].update((left, right))
        graph[left].add(middle)
        graph[right].add(middle)
    return edges, graph


def distances(graph, source, forbidden=frozenset()):
    pending = deque([source])
    distance = {source: 0}
    while pending:
        current = pending.popleft()
        for nxt in graph[current] - distance.keys():
            distance[nxt] = distance[current] + 1
            if nxt not in forbidden:
                pending.append(nxt)
    return distance


def visible_set(graph, known, marked):
    for left in marked:
        avoiding = distances(graph, left, marked)
        if any(avoiding.get(right) != known[left][right] for right in marked - {left}):
            return False
    return True


def criterion(order, edges, marked):
    branch = marked & set(range(order))
    chosen = {pair for pair, middle in edges.items() if middle in marked}

    def contains(left, right):
        return tuple(sorted((left, right))) in chosen

    if any(contains(left, right) for left, right in combinations(branch, 2)):
        return False
    if any(sum(vertex in pair for pair in chosen) > 1 for vertex in branch):
        return False
    for a in branch:
        for u, v in chosen:
            if a not in (u, v) and not any(
                end not in branch and not contains(a, end) for end in (u, v)
            ):
                return False
    for ab, uv in combinations(chosen, 2):
        if set(ab).isdisjoint(uv) and not any(
            a not in branch and u not in branch and not contains(a, u)
            for a, u in product(ab, uv)
        ):
            return False
    return True


def check_colouring(order, branches, edge_colour, independent=False):
    edges, graph = subdivision(order)
    known = [distances(graph, vertex) for vertex in range(len(graph))]
    colours = [*branches, *(edge_colour(*pair) for pair in edges)]
    for colour in set(colours):
        chosen = {vertex for vertex, label in enumerate(colours) if label == colour}
        assert visible_set(graph, known, chosen), (order, colour)
        if independent:
            assert all(graph[vertex].isdisjoint(chosen) for vertex in chosen)


def check_tripled(branches, edge_colour):
    def colour(left, right):
        u, v = left // 3, right // 3
        if u == v:
            return branches[u]
        return edge_colour(u, v)

    order = 3 * len(branches)
    matrix = {(u, v): colour(u, v) for u, v in combinations(range(order), 2)}
    count = 0
    for a, b, c, d in combinations(range(order), 4):
        assert not (
            matrix[a, b] == matrix[a, c] == matrix[a, d]
            == matrix[b, c] == matrix[b, d] == matrix[c, d]
        ), (a, b, c, d)
        count += 1
    return count


def main():
    count = 0
    rng = Random(29172)
    for order in range(2, 10):
        edges, graph = subdivision(order)
        known = [distances(graph, vertex) for vertex in range(len(graph))]
        if order <= 5:
            assignments = product((False, True), repeat=len(graph))
        else:
            assignments = (tuple(rng.randrange(3) == 0 for _ in graph) for _ in range(3000))
        for a in assignments:
            chosen = {vertex for vertex, present in enumerate(a) if present}
            assert visible_set(graph, known, chosen) == criterion(order, edges, chosen)
            count += 1
        if order <= 5:
            possible_two = any(
                visible_set(graph, known, left) and
                visible_set(graph, known, set(range(len(graph))) - left)
                for mask in range(1 << (len(graph) - 1))
                for left in [{0, *(i + 1 for i in range(len(graph) - 1) if mask >> i & 1)}]
            )
            assert possible_two == (order <= 3), order

    # All three branch colours occur. The first group uses two 5-cycles.
    branch_eight = [0] * 5 + [1] * 2 + [2]

    def edge_eight(u, v):
        left, right = branch_eight[u], branch_eight[v]
        if left != right:
            return 3 - left - right
        if left == 0:
            return 1 if v - u in (1, 4) else 2
        return 0

    check_colouring(8, branch_eight, edge_eight, independent=True)
    tripled = check_tripled(branch_eight, edge_eight)

    # The first group is monochromatic. The second uses a Wagner graph.
    branch_eleven = [0] * 3 + [1] * 8

    def edge_eleven(u, v):
        if v < 3:
            return 1
        return 2 if u < 3 or v - u in (1, 4, 7) else 0

    check_colouring(11, branch_eleven, edge_eleven, independent=True)
    tripled += check_tripled(branch_eleven, edge_eleven)

    # The Paley graph of order 17 and its complement are both K4-free.
    squares = {x * x % 17 for x in range(1, 17)}
    branch_seventeen = [2] * 17

    def edge_seventeen(u, v):
        return int((v - u) % 17 in squares)

    check_colouring(17, branch_seventeen, edge_seventeen, independent=True)
    tripled += check_tripled(branch_seventeen, edge_seventeen)
    print(f"Verified {count:,} marked sets by shortest paths, two-colour existence through order 5, "
          "and the explicit independent three-colour certificates on orders 8, 11 and 17.")
    print(f"Checked {tripled:,} four-vertex subsets of the tripled examples.")


if __name__ == "__main__":
    main()
