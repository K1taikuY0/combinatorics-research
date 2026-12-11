"""Independently replay each binary-tree certificate using graph distances."""

from collections import deque
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
FAILED = {(2, 0), (2, 2), (3, 1)}


def distances(n):
    adjacency = [[] for _ in range(n + 1)]
    for v in range(2, n + 1):
        parent = v // 2
        adjacency[v].append(parent)
        adjacency[parent].append(v)
    result = [[]]
    for start in range(1, n + 1):
        row = [-1] * (n + 1)
        row[start] = 0
        queue = deque([start])
        while queue:
            u = queue.popleft()
            for v in adjacency[u]:
                if row[v] == -1:
                    row[v] = row[u] + 1
                    queue.append(v)
        result.append(row)
    return result


def replay(matrix, target, moves):
    n = len(matrix) - 1
    piles = [0] + [1] * n
    if len(moves) != n - 1:
        raise ValueError(f"Wrong certificate length at target {target}")
    for v, w in moves:
        if not (1 <= v <= n and 1 <= w <= n and piles[w] and piles[v] > 0
                and matrix[v][w] == piles[v]):
            raise ValueError(f"Illegal move {(v, w)} at target {target}")
        piles[w] += piles[v]
        piles[v] = 0
    if piles[target] != n or sum(piles) != n:
        raise ValueError(f"Incorrect final pile at target {target}")


def vertex_map(target, v):
    path = bin(v)[3:]
    direction = bin(target)[3:]
    bits = ''.join(str(int(bit) ^ (i < len(direction) and int(direction[i])))
                   for i, bit in enumerate(path))
    return int('1' + bits, 2)


def exhaustive_small(matrix, target):
    """Enumerate by legal moves with the target kept occupied."""
    from functools import cache

    n = len(matrix) - 1

    @cache
    def visit(piles):
        if piles[target] == n:
            return True
        for v in range(1, n + 1):
            if v == target or piles[v] == 0:
                continue
            for w in range(1, n + 1):
                if piles[w] > 0 and matrix[v][w] == piles[v]:
                    updated = list(piles)
                    updated[w] += updated[v]
                    updated[v] = 0
                    if visit(tuple(updated)):
                        return True
        return False

    return visit((0,) + (1,) * n)


def check():
    data = json.loads((ROOT / 'certificates.json').read_text(encoding='utf-8'))
    for h in range(8):
        assert [row is None for row in data[h]] == [(h, d) in FAILED for d in range(h + 1)]
    moves_checked, targets_checked = 0, 0
    for h, rows in enumerate(data):
        matrix = distances((1 << (h + 1)) - 1)
        targets = 0
        for d, certificate in enumerate(rows):
            if certificate is None:
                if (h, d) in FAILED:
                    assert not exhaustive_small(matrix, 1 << d), (h, d)
                continue
            for target in range(1 << d, 1 << (d + 1)):
                mapped = [(vertex_map(target, v), vertex_map(target, w)) for v, w in certificate]
                replay(matrix, target, mapped)
                targets += 1
                moves_checked += len(mapped)
        targets_checked += targets
        print(f"Height {h}: {targets} certified target vertices.")
    print(f"Replayed {moves_checked:,} moves for {targets_checked:,} targets.")
    print("Direct exhaustive search checked the three negative depth representatives.")


if __name__ == '__main__':
    check()
