"""Compare the residue criteria with normal-play recursion at eight scales."""


def losing_grid(width, height, moves):
    previous_win = [[False] * height for _ in range(width)]
    for x in range(width):
        for y in range(height):
            previous_win[x][y] = not any(
                x >= dx and y >= dy and previous_win[x - dx][y - dy]
                for dx, dy in moves
            )
    return previous_win


def main():
    outcomes = shifts = 0
    for a in range(1, 9):
        width, height = (945, 907) if a == 1 else (110 * a + 5, 168 * a + 7)
        moves = ((a, 2 * a), (3 * a, 4 * a), (8 * a, 12 * a))
        board = losing_grid(width, height, moves)
        dx, dy = 55 * a, 84 * a
        for x in range(width):
            for y in range(height):
                actual = board[x][y]
                first, second = x // a, y // (2 * a)
                phase = 42 * first - 55 * second
                if phase < 0:
                    assert actual == (phase % 11 in (0, 3, 7, 10)), (a, x, y, phase)
                    assert actual == (first % 11 in (0, 2, 4, 6)), (a, x, y, first)
                else:
                    assert actual == (phase % 7 in (0, 3)), (a, x, y, phase)
                    assert actual == (second % 7 in (0, 3)), (a, x, y, second)
                outcomes += 1
                if x + dx < width and y + dy < height:
                    assert board[x + dx][y + dy] == actual, (a, x, y, "translation")
                    shifts += 1
    print(f"Checked {outcomes:,} direct outcomes and {shifts:,} translations across eight scales.")


if __name__ == "__main__":
    main()
