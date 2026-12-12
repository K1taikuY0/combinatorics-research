"""Independent finite check using paths and unit-capacity residual networks."""
from collections import Counter, deque
from itertools import combinations
from random import Random


def shape(tree, x, parent=-1):
    return "(" + "".join(sorted(shape(tree, y, x) for y in tree[x] if y != parent)) + ")"


def trees(limit):
    current = [[[]]]
    for n in range(1, limit + 1):
        if n >= 2:
            yield from current
        if n == limit:
            break
        next_trees = {}
        for tree in current:
            for x in range(n):
                grown = [row[:] for row in tree] + [[x]]
                grown[x].append(n)
                key = min(shape(grown, y) for y in range(n + 1))
                next_trees[key] = grown
        current = list(next_trees.values())


def visible(tree):
    n = len(tree)
    forbidden = set()
    for x in range(n):
        queue = [(x, -1, 1 << x)]
        for y, p, path in queue:
            for z in tree[y]:
                if z != p:
                    for mid in range(n):
                        if mid != x and path >> mid & 1:
                            forbidden.add((1 << x) | (1 << mid) | (1 << z))
                    queue.append((z, y, path | (1 << z)))
    return {s for s in range(1 << n) if all(s & bad != bad for bad in forbidden)}


def build(tree, feasible, rng=None):
    graph = {s: set() for s in sorted(feasible)}
    for s in graph:
        for v, neighbours in enumerate(tree):
            if s >> v & 1:
                sub = s ^ (1 << v)
                graph[s].add(sub)
                graph[sub].add(s)
                for u in neighbours:
                    other = sub | (1 << u)
                    if u > v and not (s >> u & 1) and other in graph:
                        if rng is None or rng.randrange(2):
                            graph[s].add(other)
                            graph[other].add(s)
    return graph


def check_core(graph, singles):
    for x, y in combinations(singles, 2):
        paths = [(0,), (x | y,)]
        paths += [(x | z, z, z | y) for z in singles if z not in (x, y)]
        assert len(paths) == len(singles)
        used = set()
        for path in paths:
            assert used.isdisjoint(path)
            used.update(path)
            walk = (x, *path, y)
            assert all(b in graph[a] for a, b in zip(walk, walk[1:]))


def flow_check(graph, singles, target):
    # The input and output halves of v are 2*v and 2*v+1.
    # Start at a source's output half. The sink follows the singletons.
    sink = -1
    residual = {sink: set()}
    for v, neighbours in graph.items():
        residual[2*v] = {2*v + 1}
        residual[2*v + 1] = {2*w for w in neighbours}
        if v in singles:
            residual[2*v + 1].add(sink)
    count = 0
    for v in graph:
        if v in singles or not v:
            continue
        source = 2*v + 1
        trail = []
        for _ in range(target):
            parent = {source: None}
            queue = deque([source])
            while queue and sink not in parent:
                x = queue.popleft()
                for y in residual[x]:
                    if y not in parent:
                        parent[y] = x
                        queue.append(y)
            assert sink in parent, (v, target)
            y = sink
            while y != source:
                x = parent[y]
                residual[x].remove(y)
                residual[y].add(x)
                trail.append((x, y))
                y = x
        for x, y in reversed(trail):
            residual[y].remove(x)
            residual[x].add(y)
        count += 1
    return count


def main():
    rng = Random(261024324)
    orders = Counter()
    checks = [0, 0]
    total = 0
    for tree in trees(10):
        n = len(tree)
        orders[n] += 1
        sizes = list(map(len, tree))
        expected = min(sizes[i] + sizes[j] for i in range(n) for j in tree[i])
        if n >= 4 and max(sizes) == n-1:
            expected = n-1
        feasible = visible(tree)
        singles = {1 << i for i in range(n)}
        total += len(feasible)
        for restricted in (False, True):
            family = feasible
            if restricted:
                # Add random faces with their full downward closures.
                family = {s for s in feasible if s.bit_count() <= 2}
                for s in sorted(feasible):
                    if rng.randrange(7) == 0:
                        x = s
                        while x:
                            family.add(x)
                            x = (x-1) & s
            graph = build(tree, family, rng if restricted else None)
            delta = min(map(len, graph.values()))
            if not restricted:
                assert delta == expected, (tree, delta, expected)
            check_core(graph, singles)
            checks[restricted] += flow_check(graph, singles, delta)
    assert list(orders.values()) == [1, 1, 2, 3, 6, 11, 23, 47, 106]
    print(f"{sum(orders.values())} trees of orders 2 through 10, {total} feasible sets")
    print(f"Disjoint-path checks: {checks[0]} full and {checks[1]} restricted sources")


if __name__ == "__main__":
    main()
