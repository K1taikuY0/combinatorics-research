"""Test forest-cone formulas against exhaustive subset checks (stdlib only)."""

import argparse
from functools import cache
from itertools import combinations, combinations_with_replacement, product


@cache
def trees_through(n):
    if n == 1:
        return (((),),)

    def rooted(adj, u, parent):
        return "(" + "".join(sorted(
            rooted(adj, v, u) for v in adj[u] if v != parent
        )) + ")"

    shapes = {}
    for adj in trees_through(n - 1):
        for u in range(n - 1):
            grown = list(adj) + [(u,)]
            grown[u] += (n - 1,)
            code = min(rooted(grown, v, -1) for v in range(n))
            shapes.setdefault(code, tuple(grown))
    return tuple(shapes.values())


@cache
def orders(total, highest):
    if total == 0:
        return ((),)
    return tuple(
        (first,) + rest for first in range(min(highest, total), 0, -1)
        for rest in orders(total - first, first)
    )


def forests(n):
    for parts in orders(n, n):
        groups = []
        for k in sorted(set(parts)):
            groups.append(combinations_with_replacement(trees_through(k), parts.count(k)))
        for chosen in product(*groups):
            yield tuple(t for group in chosen for t in group)


def join_components(parts):
    result = []
    for tree in parts:
        offset = len(result)
        result.extend(tuple(offset + w for w in row) for row in tree)
    return result


def exhaustive(adj):
    # Build the cone explicitly and test the class containing the apex.
    # Its complement is also checked using the same adjacency calculation.
    n = len(adj)
    apex = 1 << n
    vertices = range(n + 1)
    masks = [apex | sum(1 << v for v in neighbors) for neighbors in adj]
    masks.append(apex - 1)
    pairs = [
        ((1 << x), (1 << y), masks[x] & masks[y])
        for x, y in combinations(vertices, 2) if not masks[x] & (1 << y)
    ]
    if not pairs:
        return 1
    for rim_mark in range(apex):
        marked = apex | rim_mark
        if all(
            bool(marked & x) != bool(marked & y) or common & ~marked
            for x, y, common in pairs
        ):
            assert all(
                bool(marked & x) != bool(marked & y) or common & marked
                for x, y, common in pairs
            )
            return 2
    return None


def classified(parts):
    sizes = sorted(map(len, parts))
    if not sizes or sizes in ([1], [2]):
        return 1
    if len(parts) > 2:
        return None
    if len(parts) == 2:
        return 2 if sizes[0] <= 2 and all(
            len(tree) <= 2 or max(map(len, tree)) == len(tree) - 1 for tree in parts
        ) else None
    adj = parts[0]
    diameter = 0
    for root in range(len(adj)):
        order = [(root, -1, 0)]
        for v, parent, depth in order:
            order.extend((w, v, depth + 1) for w in adj[v] if w != parent)
        eccentricity = max(d for _, _, d in order)
        diameter = max(diameter, eccentricity)
    if diameter <= 3:
        return 2
    if diameter == 4:
        for center in range(len(adj)):
            # The diameter-four center is the unique vertex of eccentricity two.
            within_two = {center, *adj[center]}
            for w in adj[center]:
                within_two.update(adj[w])
            if len(within_two) != len(adj):
                continue
            arms = sorted(len(adj[w]) - 1 for w in adj[center] if len(adj[w]) > 1)
            return 2 if len(adj[center]) == 2 and arms[0] == 1 else None
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", default=13, type=int)
    args = parser.parse_args()
    if args.max_order < 0:
        parser.error("--max-order must be nonnegative")
    total = 0
    for n in range(args.max_order + 1):
        seen = 0
        for parts in forests(n):
            assert exhaustive(join_components(parts)) == classified(parts), parts
            seen += 1
        total += seen
        print(f"{n}: {seen} forests verified", flush=True)
    print(f"Total: {total} forests.")


if __name__ == "__main__":
    main()
