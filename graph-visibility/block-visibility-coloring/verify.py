"""Compare the block-tree algorithm with direct minimum color partitions."""

import argparse
from functools import cache
from itertools import combinations

from block_cover import minimum_cover


def bits(mask):
    while mask:
        flag = mask & -mask
        yield flag.bit_length() - 1
        mask ^= flag


def graph_masks(n, blocks):
    result = [0] * n
    for block in blocks:
        for v, w in combinations(block, 2):
            result[v] |= 1 << w
            result[w] |= 1 << v
    return result


def partition_minima(n, blocks):
    adjacency = graph_masks(n, blocks)
    full = (1 << n) - 1
    mv = [[] for _ in range(n)]
    clique = [[] for _ in range(n)]
    for mask in range(1, full + 1):
        pairs = list(combinations(bits(mask), 2))
        is_clique = all(adjacency[x] >> y & 1 for x, y in pairs)
        first = (mask & -mask).bit_length() - 1
        if is_clique:
            clique[first].append(mask)
        if is_clique or all(
            adjacency[x] >> y & 1 or adjacency[x] & adjacency[y] & ~mask
            for x, y in pairs
        ):
            mv[first].append(mask)

    def solve(valid):
        @cache
        def best(remaining):
            if not remaining:
                return 0
            first = (remaining & -remaining).bit_length() - 1
            return 1 + min(
                best(remaining ^ option)
                for option in valid[first]
                if remaining & option == option
            )
        return best(full)

    return solve(mv), solve(clique)


def incidence_code(n, blocks):
    adj = [[] for _ in range(n + len(blocks))]
    for index, block in enumerate(blocks, n):
        for vertex in block:
            adj[vertex].append(index)
            adj[index].append(vertex)

    def rooted(v, parent):
        forms = sorted(rooted(w, v) for w in adj[v] if w != parent)
        return ('v' if v < n else 'b') + '(' + ''.join(forms) + ')'

    return min(rooted(v, -1) for v in range(n))


def block_graphs(limit):
    current = [((0,),)]
    for order in range(1, limit + 1):
        yield order, current
        if order == limit:
            break
        next_order = {}
        for blocks in current:
            for index, block in enumerate(blocks):
                enlarged = blocks[:index] + (block + (order,),) + blocks[index + 1:]
                next_order.setdefault(incidence_code(order + 1, enlarged), enlarged)
            if order > 1:
                for anchor in range(order):
                    grown = blocks + ((anchor, order),)
                    next_order.setdefault(incidence_code(order + 1, grown), grown)
        current = list(next_order.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, default=8)
    args = parser.parse_args()
    if args.max_order < 1:
        parser.error("--max-order must be positive")
    count = 0
    for n, graphs in block_graphs(args.max_order):
        equality = 0
        for blocks in graphs:
            direct = partition_minima(n, blocks)
            fast = (
                minimum_cover(n, blocks),
                minimum_cover(n, blocks, allow_centers=False),
            )
            assert fast == direct, (n, blocks, direct, fast)
            equality += int(fast[0] == fast[1])
        count += len(graphs)
        print(f"Order {n}: {len(graphs)} verified, {equality} equality cases.", flush=True)
    print(f"Total: {count} connected block graphs.")


if __name__ == "__main__":
    main()
