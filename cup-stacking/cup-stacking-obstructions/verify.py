"""Check stackability by exact partitions into terminal piles."""

from collections import deque
from functools import cache
from itertools import combinations


def distance_matrix(n, edges):
    adjacency = [[] for _ in range(n)]
    for a, b in edges:
        adjacency[a].append(b)
        adjacency[b].append(a)
    matrix = []
    for a in range(n):
        distances = [None] * n
        distances[a] = 0
        queue = deque([a])
        while queue:
            b = queue.popleft()
            for c in adjacency[b]:
                if distances[c] is None:
                    distances[c] = distances[b] + 1
                    queue.append(c)
        if None in distances:
            raise ValueError("Expected a connected graph")
        matrix.append(distances)
    return matrix


def points(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def can_stack(dist, target):
    n = len(dist)
    if n == 1:
        return True
    active = [v for v in range(n) if v != target]
    eccentricity = max(dist[target])

    @cache
    def landing_points(part):
        if part.bit_count() < 2:
            return part
        result = 0
        sender = (part - 1) & part
        while sender:
            count = sender.bit_count()
            possible_senders = tuple(points(landing_points(sender)))
            for r in points(landing_points(part ^ sender) & ~result):
                if any(dist[s][r] == count for s in possible_senders):
                    result |= 1 << r
            if result == part:
                break
            sender = (sender - 1) & part
        return result

    by_point = [[] for _ in range(n)]
    for size in range(1, eccentricity + 1):
        for subset in combinations(active, size):
            if not any(dist[target][v] == size for v in subset):
                continue
            part = sum(1 << v for v in subset)
            if any(dist[target][v] == size for v in points(landing_points(part))):
                for v in subset:
                    by_point[v].append(part)

    @cache
    def cover(remaining):
        if remaining == 0:
            return True
        v = min(points(remaining), key=lambda x: len(by_point[x]))
        return any(cover(remaining ^ part) for part in by_point[v] if part & remaining == part)

    return cover(sum(1 << v for v in active))


def direct_replay_search(dist, target):
    """Independent search directly in cup configurations."""
    n = len(dist)

    @cache
    def visit(state):
        if state[target] == n:
            return True
        for v, k in enumerate(state):
            if v == target or not k:
                continue
            for w, amount in enumerate(state):
                if not amount or dist[v][w] != k:
                    continue
                new = list(state)
                new[v] = 0
                new[w] += k
                if visit(tuple(new)):
                    return True
        return False

    return visit((1,) * n)


def corona(edges, n, leaf_counts):
    all_edges = list(edges)
    next_vertex = n
    for v, k in enumerate(leaf_counts):
        for _ in range(k):
            all_edges.append((v, next_vertex))
            next_vertex += 1
    return next_vertex, all_edges


def shallow_tree_plan(leaves):
    counts = sorted(leaves)
    if counts.count(0) > 1:
        return False
    if not counts or counts[-1] <= 2:
        return True
    return counts[-1] == 3 and counts.count(3) == 1 and counts[0] == 0


def rooted_tree(profiles):
    edges = []
    n = 1
    for profile in profiles:
        q = n
        n += 1
        edges.append((0, q))
        for count in profile:
            child = n
            n += 1
            edges.append((q, child))
            for _ in range(count):
                edges.append((child, n))
                n += 1
    return n, edges


if __name__ == "__main__":
    from itertools import combinations_with_replacement

    triangle = [(0, 1), (1, 2), (2, 0)]
    for counts in [(2, 2, 2), (2, 2, 3), (2, 3, 3), (3, 3, 3)]:
        n, edges = corona(triangle, 3, counts)
        dist = distance_matrix(n, edges)
        targets = [v for v in range(n) if can_stack(dist, v)]
        direct = [v for v in range(n) if direct_replay_search(dist, v)]
        assert direct == targets
        print(f"Triangle with leaf counts {counts}: reachable targets {targets}.")
    assert not targets
    tree_checks = 0
    direct_checks = 0
    for length in range(6):
        for profile in combinations_with_replacement(range(6), length):
            for profiles in [(profile,), (profile, (1, 2)), (profile, (0, 3))]:
                n, edges = rooted_tree(profiles)
                distance = distance_matrix(n, edges)
                expected = all(shallow_tree_plan(p) for p in profiles)
                assert can_stack(distance, 0) == expected, profiles
                tree_checks += 1
                if n <= 11:
                    assert direct_replay_search(distance, 0) == expected, profiles
                    direct_checks += 1
    print(f"Checked {tree_checks:,} shallow trees, including {direct_checks} by direct replay search.")
