"""Independently evaluate legal moves on a bounded portion of the game."""

from itertools import product


def direct(a, c, width, height):
    """Values through width and height, with no periodicity assumed."""
    cols = []
    for x in range(width + 1):
        col = []
        for y in range(height + width - x + 1):
            options = {cols[x - j][y + j] for j in range(1, min(x, c) + 1)}
            if y:
                options.add(col[y - 1])
            if x >= a:
                options.add(cols[x - a][y])
            value = 0
            while value in options:
                value += 1
            col.append(value)
        cols.append(col)
    return [col[: height + 1] for col in cols]


def formula(c, x, y):
    return (x % (c + 1)) ^ ((x + y) % 2)


def main():
    games = 0
    positions = 0
    for c in range(3, 32, 2):
        for a in range(2, c + 1, 2):
            width, height = 3 * (c + 1), 4
            actual = direct(a, c, width, height)
            for x, y in product(range(width + 1), range(height + 1)):
                assert actual[x][y] == formula(c, x, y), (a, c, x, y)
                positions += 1
            signatures = [tuple(col[:2]) for col in actual]
            for p in range(1, c + 1):
                assert any(signatures[x] != signatures[x + p] for x in range(c + 1))
            games += 1
    print(f"Checked {positions:,} positions and least periods in {games} games.")


if __name__ == "__main__":
    main()
