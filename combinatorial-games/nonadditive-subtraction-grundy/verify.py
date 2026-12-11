"""Compare the phase formula with direct minimum-excluded recursion."""

from functools import cache
from itertools import product


NEGATIVE = (0, 1, 2, 0, 3, 1, 2, 0, 1, 1, 0)
NONNEGATIVE = (0, 1, 2, 0, 1, 2, 3)
EXCEPTIONS = {-20: 3, -7: 2, -2: 2, 9: 3}
MOVES = ((1, 2), (3, 4), (8, 12))


def formula(a, x, y):
    s = 42 * (x // a) - 55 * (y // (2 * a))
    if s in EXCEPTIONS:
        return EXCEPTIONS[s]
    return NEGATIVE[s % 11] if s < 0 else NONNEGATIVE[s % 7]


def direct_board(a, width, height):
    board = [bytearray(height) for _ in range(width)]
    moves = tuple((a * dx, a * dy) for dx, dy in MOVES)
    for x in range(width):
        for y in range(height):
            reached = {
                board[x - dx][y - dy]
                for dx, dy in moves
                if dx <= x and dy <= y
            }
            value = 0
            while value in reached:
                value += 1
            board[x][y] = value
    return board


@cache
def sum_losing(x, y, u, v):
    """Solve a two-component sum directly using normal-play outcomes."""
    for dx, dy in MOVES:
        if dx <= x and dy <= y and sum_losing(x - dx, y - dy, u, v):
            return False
        if dx <= u and dy <= v and sum_losing(x, y, u - dx, v - dy):
            return False
    return True


def main():
    count = shifts = 0
    for a in range(1, 9):
        width, height = (520, 720) if a == 1 else (110 * a + 5, 168 * a + 7)
        board = direct_board(a, width, height)
        for x, row in enumerate(board):
            for y, value in enumerate(row):
                assert value == formula(a, x, y), (a, x, y, value)
                count += 1
                dx, dy = 55 * a, 84 * a
                if x + dx < width and y + dy < height:
                    assert value == board[x + dx][y + dy], (a, x, y)
                    shifts += 1

    sums = 0
    for x, y, u, v in product(range(9), range(13), range(9), range(13)):
        xor_losing = formula(1, x, y) == formula(1, u, v)
        assert sum_losing(x, y, u, v) == xor_losing, (x, y, u, v)
        sums += 1
    print(f"Verified {count:,} values, {shifts:,} translations and {sums:,} two-component sums.")


if __name__ == "__main__":
    main()
