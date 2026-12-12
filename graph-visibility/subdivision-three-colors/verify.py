"""Independent verification by forbidden edge patterns and actual graph distances."""
from collections import deque
from itertools import combinations, product


TWO = {
    (10, 1): "1222211112121121122221221121222110222221112221212222122",
    (9, 2): "2221111222222112210111221222211122112222221221222122220",
    (8, 3): "1211112222212121222211112221221222211222122222222222000",
    (5, 4): "211122222121222112222222220222220000",
}
THREE = {
    (7, 1, 1): "111211222121221122121222202211121210",
    (6, 2, 1): "221112211112221211221122211222221000",
    (4, 3, 1): "2211221220121122112220002200",
    (4, 2, 2): "2222111221211122112211200000",
    (3, 3, 2): "1122120220211220110010201020",
}
BAD_TWO = [(11, 1), (10, 2), (9, 3), (6, 4), (5, 5)]
BAD_THREE = [(8, 1, 1), (7, 2, 1), (5, 3, 1), (4, 4, 1),
             (5, 2, 2), (4, 3, 2), (3, 3, 3)]


def labels(sizes):
    return [c for c, size in enumerate(sizes) for _ in range(size)]


def distance(graph, start, blocked):
    d = {start: 0}
    q = deque([start])
    while q:
        a = q.popleft()
        for b in graph[a]:
            if b not in d:
                d[b] = d[a] + 1
                if b not in blocked:
                    q.append(b)
    return d


def verify_witness(sizes, word):
    n = sum(sizes)
    pairs = list(combinations(range(n), 2))
    assert len(word) == len(pairs)
    graph = [set() for _ in range(n + len(pairs))]
    for k, (x, y) in enumerate(pairs, n):
        graph[k].update((x, y))
        graph[x].add(k)
        graph[y].add(k)
    colour = labels(sizes) + list(map(int, word))
    assert set(colour) <= {0, 1, 2}
    checked = 0
    for c in set(colour):
        group = {v for v, val in enumerate(colour) if val == c}
        for u in group:
            direct = distance(graph, u, set())
            avoiding = distance(graph, u, group)
            for v in group:
                if u < v:
                    assert direct[v] == avoiding.get(v), (sizes, u, v)
                    checked += 1
    return checked


def forbidden(colour, edges):
    """Generate forbidden monochromatic sets from the possible geodesics.

    For each colour we store a bit per edge. Index each pattern by
    its last edge so that the search only checks newly closed patterns.
    """
    index = {e: k for k, e in enumerate(edges)}
    patterns = [[set() for _ in range(3)] for _ in edges]

    def forbid(c, pairs):
        mask = 0
        for i, j in pairs:
            mask |= 1 << index[min(i, j), max(i, j)]
        last = mask.bit_length() - 1
        patterns[last][c].add(mask ^ (1 << last))

    for c in range(3):
        own = {v for v, val in enumerate(colour) if val == c}
        for x, y in combinations(own, 2):
            forbid(c, [(x, y)])
        for x in range(len(colour)):
            for y, z in combinations([v for v in range(len(colour)) if v != x], 2):
                if x in own or (y in own and z in own):
                    forbid(c, [(x, y), (x, z)])
        for left, right in combinations(edges, 2):
            if set(left).isdisjoint(right):
                cross = list(product(set(left) - own, set(right) - own))
                forbid(c, [left, right, *cross])
    return [[sorted(group, key=int.bit_count) for group in row] for row in patterns]


def exclude(sizes):
    colour = labels(reversed(sizes))
    n = len(colour)
    edges = list(combinations(range(n), 2))
    rules = forbidden(colour, edges)
    used = [0, 0, 0]
    rows = [[-1]*n for _ in range(n)]
    calls = 0

    def extend(k):
        nonlocal calls
        calls += 1
        if k == len(edges):
            return True
        i, j = edges[k]
        low = 0
        if j > i + 1 and colour[j] == colour[j-1]:
            if all(rows[h][j] == rows[h][j-1] for h in range(i)):
                low = rows[i][j-1]
        for c in range(low, 3):
            mask = used[c]
            for pattern in rules[k][c]:
                if mask & pattern == pattern:
                    break
            else:
                used[c] |= 1 << k
                rows[i][j] = c
                if extend(k+1):
                    return True
                rows[i][j] = -1
                used[c] = mask
        return False

    assert not extend(0), sizes
    return calls


def main():
    checked = 0
    for feasible, impossible in [(TWO, BAD_TWO), (THREE, BAD_THREE)]:
        for parts, word in feasible.items():
            checked += verify_witness(parts, word)
        for parts in impossible:
            print(f"{parts}: excluded in {exclude(parts):,} search nodes", flush=True)
        # Comparisons to the listed profiles are unchanged by capping at 11.
        for parts in product(range(1, 12), repeat=len(impossible[0])):
            if tuple(sorted(parts, reverse=True)) == parts:
                positive = any(all(x <= y for x, y in zip(parts, p)) for p in feasible)
                negative = any(all(x >= y for x, y in zip(parts, p)) for p in impossible)
                assert positive != negative, parts
    squares = {i*i % 17 for i in range(1, 17)}
    word = "".join("1" if (j-i) % 17 in squares else "2"
                   for i, j in combinations(range(17), 2))
    checked += verify_witness((17,), word)
    print(f"Verified {checked:,} same-colour pairs on ten actual subdivisions.")


if __name__ == "__main__":
    main()
