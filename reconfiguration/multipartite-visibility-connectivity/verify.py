"""Check reconfiguration degrees and connectivity for multipartite graphs."""

from collections import deque
from itertools import combinations


def parts_of(n, least=1):
    if n == 0:
        yield ()
    for first in range(least, n+1):
        for tail in parts_of(n-first, first):
            yield (first,) + tail


def formula(parts):
    n = sum(parts)
    if all(a == 1 for a in parts):
        return n
    if len(parts) == 2:
        m, k = parts
        if (m, k) in ((1, 2), (2, 2)):
            return n
        if m <= 2:
            return n - 1
        if m >= 4:
            return n - 2
        return n
    if parts[0] <= 2 and parts[1] >= 3:
        return n - 1
    return n


def reconfiguration(parts):
    n = sum(parts)
    side = [i for i, size in enumerate(parts) for _ in range(size)]
    host = [tuple(j for j in range(n) if side[i] != side[j]) for i in range(n)]

    def walk(a, b, blocked):
        queue = deque([(a, 0)])
        visited = {a}
        while queue:
            u, d = queue.popleft()
            if u == b:
                return d
            for v in host[u]:
                if not (blocked >> v & 1) and v not in visited:
                    visited.add(v)
                    queue.append((v, d+1))
        return None

    vertices = []
    for s in range(1 << n):
        tokens = [v for v in range(n) if s >> v & 1]
        if all(walk(x, y, s ^ (1 << x) ^ (1 << y)) == walk(x, y, 0)
               for x, y in combinations(tokens, 2)):
            vertices.append(s)
    index = {x: i for i, x in enumerate(vertices)}
    edges = [set() for _ in vertices]
    for i, s in enumerate(vertices):
        for v in range(n):
            t = s ^ (1 << v)
            if t in index:
                edges[i].add(index[t])
            if s >> v & 1:
                for w in host[v]:
                    t = s ^ (1 << v) ^ (1 << w)
                    if not (s >> w & 1) and t in index:
                        edges[i].add(index[t])
    return edges


def exhaustive_cuts(edges, bound):
    n = len(edges)
    neighbors = [sum(1 << v for v in adj) for adj in edges]
    all_vertices = (1 << n) - 1
    tested = 0
    for cut in combinations(range(n), bound - 1):
        available = all_vertices ^ sum(1 << v for v in cut)
        connected = boundary = available & -available
        while boundary:
            u = boundary & -boundary
            boundary ^= u
            new = neighbors[u.bit_length()-1] & available & ~connected
            boundary |= new
            connected |= new
        assert available == connected, cut
        tested += 1
    return tested


def main():
    configs = cuts = hosts = 0
    for n in range(1, 10):
        for profile in parts_of(n):
            if len(profile) == 1 and n > 1:
                continue
            edges = reconfiguration(profile)
            expected = formula(profile)
            minimum = min(map(len, edges))
            assert minimum == expected, (profile, minimum, expected)
            hosts += 1
            configs += len(edges)
            if n <= 5:
                cuts += exhaustive_cuts(edges, minimum)
    print(f"Checked minimum degrees for {hosts} multipartite hosts ({configs:,} configurations).")
    print(f"Checked all {cuts:,} cuts of size one below the claimed connectivity for hosts of order at most five.")


if __name__ == '__main__':
    main()
