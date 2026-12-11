"""Exhaustively verify connected and ordinary mutual visibility on small path powers."""

from collections import deque
from itertools import product


def adjacency(n, k):
    return [tuple(j for j in range(n) if 0 < abs(i-j) <= k) for i in range(n)]


def distances(graph, start, blocked):
    result = {start: 0}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if v in result:
                continue
            result[v] = result[u] + 1
            if v not in blocked:
                queue.append(v)
    return result


def visible(graph, ordinary, selected):
    for u in selected:
        restricted = distances(graph, u, selected)
        if any(restricted.get(v) != ordinary[u][v] for v in selected):
            return False
    return True


def connected(graph, selected):
    if not selected:
        return True
    start = next(iter(selected))
    seen = {start}
    frontier = [start]
    while frontier:
        u = frontier.pop()
        new = selected.intersection(graph[u]).difference(seen)
        seen.update(new)
        frontier.extend(new)
    return seen == selected


def optimum(n, k):
    return n if n <= k + 1 else min(n-1, 2*k)


def main():
    checked, graphs = 0, 0
    for n in range(1, 13):
        for k in range(1, n+1):
            graph = adjacency(n, k)
            ordinary = [distances(graph, u, set()) for u in range(n)]
            maximum = maximum_connected = 0
            for mask in range(1 << n):
                selected = {v for v in range(n) if mask >> v & 1}
                if visible(graph, ordinary, selected):
                    maximum = max(maximum, len(selected))
                    if connected(graph, selected):
                        maximum_connected = max(maximum_connected, len(selected))
                checked += 1
            assert maximum == maximum_connected == optimum(n, k), (n, k, maximum, maximum_connected)
            graphs += 1
    for n, k in product((17, 30, 60, 90), (1, 2, 5, 12, 30, 60, 100)):
        graph = adjacency(n, k)
        ordinary = [distances(graph, u, set()) for u in range(n)]
        m = optimum(n, k)
        if n <= k + 1 or k == 1:
            selected = set(range(m))
        else:
            selected = set(range(k)) | set(range(k+1, m+1))
        assert len(selected) == m and connected(graph, selected) and visible(graph, ordinary, selected)
    print(f"Exhausted {checked:,} sets in {graphs} path powers and verified 28 larger witnesses.")


if __name__ == '__main__':
    main()
