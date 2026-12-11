"""Exhaustively compare the layer classification with shortest-path search."""

from collections import deque
from itertools import combinations
from math import comb


def profiles(n, first=1):
    if n == 0:
        yield ()
    for value in range(first,n+1):
        for rest in profiles(n-value,value):
            yield (value,)+rest


def predicted(sizes, h):
    n = sum(sizes)
    if h == 0:
        return int(all(v == 1 for v in sizes))
    if h == 1:
        eligible = [v for v in sizes if v <= 2]
        if len(eligible) == 0:
            return 0
        return eligible[0] if len(eligible) == 1 else 1
    if h == 2 and len(sizes) == 2 and min(sizes) >= 4:
        return sizes[0]*sizes[1]
    if len(sizes) == 2 and sizes[0] == 1 and h < n-2:
        return comb(sizes[1],h-1)
    return 1


def counts(sizes):
    n = sum(sizes)
    block = [i for i, m in enumerate(sizes) for _ in range(m)]
    host = [tuple(v for v in range(n) if block[u] != block[v]) for u in range(n)]

    def breadth(u, blocked):
        d = {u:0}
        queue = deque([u])
        while queue:
            v = queue.popleft()
            for w in host[v]:
                if w in d:
                    continue
                d[w] = d[v]+1
                if w not in blocked:
                    queue.append(w)
        return d

    base = [breadth(u,set()) for u in range(n)]
    configurations = [set() for _ in range(n+1)]
    checked = 0
    for mask in range(1 << n):
        s = {u for u in range(n) if mask & (1 << u)}
        if all(all(breadth_row.get(v) == base[u][v] for v in s)
               for u, breadth_row in ((u,breadth(u,s)) for u in s)):
            configurations[len(s)].add(mask)
            checked += 1
    actual = []
    for h in range(n+1):
        remaining = configurations[n-h]
        count = 0
        while remaining:
            count += 1
            pending = [remaining.pop()]
            for mask in pending:
                for u in range(n):
                    if not mask & (1 << u):
                        continue
                    for v in host[u]:
                        if mask & (1 << v):
                            continue
                        nxt = mask ^ (1 << u) ^ (1 << v)
                        if nxt in remaining:
                            remaining.remove(nxt)
                            pending.append(nxt)
        actual.append(count)
    return actual, checked


def main():
    checked = layers = total = 0
    for n in range(2,12):
        for sizes in profiles(n):
            if len(sizes) < 2:
                continue
            actual, enumerated = counts(sizes)
            expected = [predicted(sizes,h) for h in range(n+1)]
            assert actual == expected, (sizes,actual,expected)
            checked += 1
            layers += n+1
            total += enumerated
    print(f'Checked {layers:,} layers of {checked} multipartite hosts over {total:,} feasible configurations.')


if __name__ == '__main__':
    main()
