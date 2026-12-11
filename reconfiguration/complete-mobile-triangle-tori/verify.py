"""Check torus slide obstructions and the explicit translation schedules."""

from collections import deque
from itertools import combinations


SMALL = {
    3: (((0, 0), (2, 1), (2, 2)), "Ax Bx Cx", "BX Ay By Cy Bx"),
    4: (((0, 0), (2, 1), (2, 3)), "Ax Bx Cx", "BX Ay By Cy Bx"),
    5: (((0, 0), (1, 4), (2, 1), (2, 3)), "Dx Bx Ax Cx", "By Cy Dy Ay"),
    6: (((1, 3), (1, 5), (2, 1), (2, 4)), "Cx Dx Ax Bx", "By Cy Dy Ay"),
}
ODD_X = "AY BY Ex Dx Cx Bx Ax By Ay"
EVEN_X = "AY Cy Ey Ex Dx Cx Bx Ax Ay EY CY"
EIGHT_X = "Cy Ey Ex CY AY Dx BY EY Cx AY DY Bx By Dy Ay Ax Ay"
LARGE_Y = "Cy By Ey Ay Dy"
SEVEN_Y = "Ey Dy Cy By Ay"


def certificate(rows):
    if rows in SMALL:
        return SMALL[rows]
    half = rows // 2
    base = ((0, 0), (1, 1), (2, 2), (0, half), (1, half + 1))
    x_moves = ODD_X if rows % 2 else EIGHT_X if rows == 8 else EVEN_X
    return base, x_moves, SEVEN_Y if rows == 7 else LARGE_Y


def adjacency(rows):
    vertices = [(x, y) for x in range(3) for y in range(rows)]
    return {
        (x, y): {
            ((x + 1) % 3, y), ((x - 1) % 3, y),
            (x, (y + 1) % rows), (x, (y - 1) % rows),
        }
        for x, y in vertices
    }


def bfs_distances(graph, start):
    distances = {start: 0}
    queue = deque([start])
    while queue:
        vertex = queue.popleft()
        for neighbor in graph[vertex] - distances.keys():
            distances[neighbor] = distances[vertex] + 1
            queue.append(neighbor)
    return distances


def general_position(positions, distances):
    return len(set(positions)) == len(positions) and all(
        2 * max(lengths) < sum(lengths)
        for a, b, c in combinations(positions, 3)
        for lengths in [(distances[a][b], distances[a][c], distances[b][c])]
    )


def obstruction(rows, count):
    graph = adjacency(rows)
    distances = {vertex: bfs_distances(graph, vertex) for vertex in graph}
    source, target = (0, 0), (0, 1)
    candidates = set(graph) - {source, target}
    checked = 0
    for fixed in combinations(sorted(candidates), count - 1):
        assert not (general_position((source, *fixed), distances) and
                    general_position((target, *fixed), distances)), (rows, count, fixed)
        checked += 1
    return checked


def slides(rows, initial, commands, axis, graph, distances):
    positions = list(initial)
    assert general_position(positions, distances)
    for token, direction in commands.split():
        slot = ord(token) - ord('A')
        vertex = positions[slot]
        x, y = vertex
        if direction in 'xX':
            destination = ((x + (1 if direction == 'x' else -1)) % 3, y)
        else:
            destination = (x, (y + (1 if direction == 'y' else -1)) % rows)
        assert destination in graph[vertex]
        positions[slot] = destination
        assert general_position(positions, distances), (rows, commands, token, direction)
    expected = [
        ((x + 1) % 3, y) if axis == 'x' else (x, (y + 1) % rows)
        for x, y in initial
    ]
    assert positions == expected, (rows, axis, positions, expected)
    return len(commands.split())


def main():
    checked = sum(obstruction(n, k) for n, k in ((3, 4), (4, 4), (5, 5), (6, 5)))
    visited = 0
    for rows in range(3, 61):
        graph = adjacency(rows)
        distances = {vertex: bfs_distances(graph, vertex) for vertex in graph}
        base, x_moves, y_moves = certificate(rows)
        visited += slides(rows, base, x_moves, 'x', graph, distances)
        visited += slides(rows, base, y_moves, 'y', graph, distances)
    print(f"Ruled out {checked:,} normalized slides and checked {visited:,} "
          f"certificate moves on 58 tori by independent shortest-path search.")


if __name__ == "__main__":
    main()
