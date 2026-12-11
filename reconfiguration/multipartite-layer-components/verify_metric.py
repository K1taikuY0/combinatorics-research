"""Compare the distance formula with explicit layer breadth-first searches."""

from collections import deque
from itertools import combinations
from math import inf

from verify import profiles


def formula(left, right, sizes, part_of):
    if left == right:
        return 0
    h = len(left)
    if len(sizes) == 2 and sizes[0] == 1 and sum(sizes) - h >= 3:
        return inf
    if h == 1 and sum(size <= 2 for size in sizes) == 1:
        return inf
    if h == 2 and len(sizes) == 2 and min(sizes) >= 4:
        return inf

    changed = left ^ right
    counts = [0] * len(sizes)
    for vertex in changed:
        counts[part_of[vertex]] += 1
    distance = max(len(left - right), max(counts))
    if h == 2 and left.isdisjoint(right):
        support = {part_of[x] for x in left}
        if (
            len(support) == 2
            and support == {part_of[x] for x in right}
            and all(sizes[part] >= 4 for part in support)
        ):
            distance += 1
    return distance


def feasible(holes, vertices, part_of):
    for left, right in combinations(vertices - holes, 2):
        part = part_of[left]
        if part == part_of[right] and all(part_of[hole] == part for hole in holes):
            return False
    return True


def check_host(sizes):
    part_of = [part for part, size in enumerate(sizes) for _ in range(size)]
    vertices = frozenset(range(len(part_of)))
    configurations = pairs = 0
    for h in range(len(vertices) + 1):
        layer = {
            holes
            for holes in map(frozenset, combinations(vertices, h))
            if feasible(holes, vertices, part_of)
        }
        configurations += len(layer)
        adjacency = {}
        for holes in layer:
            neighbors = []
            for source in holes:
                for destination in vertices - holes:
                    if part_of[source] != part_of[destination]:
                        nxt = (holes - {source}) | {destination}
                        if nxt in layer:
                            neighbors.append(nxt)
            adjacency[holes] = neighbors

        for left in layer:
            distances = {left: 0}
            queue = deque([left])
            while queue:
                current = queue.popleft()
                for nxt in adjacency[current]:
                    if nxt not in distances:
                        distances[nxt] = distances[current] + 1
                        queue.append(nxt)
            for right in layer:
                actual = distances.get(right, inf)
                expected = formula(left, right, sizes, part_of)
                assert actual == expected, (sizes, left, right, actual, expected)
                pairs += 1
    return configurations, pairs


def main():
    hosts = configurations = pairs = 0
    for n in range(2, 10):
        for sizes in profiles(n):
            if len(sizes) >= 2:
                host_configurations, host_pairs = check_host(sizes)
                hosts += 1
                configurations += host_configurations
                pairs += host_pairs
    print(f"Verified {pairs:,} ordered distances across {configurations:,} configurations in {hosts} hosts.")


if __name__ == "__main__":
    main()
