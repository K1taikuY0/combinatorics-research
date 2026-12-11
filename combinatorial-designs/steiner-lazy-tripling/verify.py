"""Check Steiner laws, generation ranks, and sections in small examples."""

from itertools import combinations, product


def from_blocks(n, blocks):
    table = [[x if x == y else -1 for y in range(n)] for x in range(n)]
    for x, y, z in blocks:
        for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
            assert table[a][b] == -1
            table[a][b] = table[b][a] = c
    assert all(value >= 0 for row in table for value in row)
    return table


def cyclic(n, bases):
    return from_blocks(
        n, (tuple((point + t) % n for point in base) for base in bases for t in range(n))
    )


def affine(dimension):
    points = list(product(range(3), repeat=dimension))
    index = {point: i for i, point in enumerate(points)}
    return [
        [index[tuple((-a - b) % 3 for a, b in zip(x, y))] for y in points] for x in points
    ]


def tripling(base, *, bose):
    def complete(u, v):
        x, i = divmod(u, 3)
        y, j = divmod(v, 3)
        if not bose or x == y:
            layer = (-i - j) % 3
        elif i == j:
            layer = (i + 1) % 3
        elif (i + 1) % 3 == j:
            layer = i
        else:
            layer = j
        return 3 * base[x][y] + layer

    return [[complete(u, v) for v in range(3 * len(base))] for u in range(3 * len(base))]


def assert_steiner(table):
    for x, y in product(range(len(table)), repeat=2):
        assert table[x][x] == x
        assert table[x][y] == table[y][x]
        assert table[x][table[x][y]] == y


def generated_labels(table, points, labels, target):
    lifted = dict(zip(points, labels))
    if len(lifted) != len(points):
        raise ValueError("points in the generating set must be distinct")
    pending = list(points)
    for index, x in enumerate(pending):
        for y in pending[:index]:
            z = table[x][y]
            if target is None:
                value = 0
            else:
                value = target(lifted[x], lifted[y])
            if z not in lifted:
                lifted[z] = value
                pending.append(z)
            elif lifted[z] != value:
                return None
    return lifted


def minimum_seeds(table):
    for k in range(1, len(table) + 1):
        for seeds in combinations(range(len(table)), k):
            closure = generated_labels(table, seeds, [0] * k, None)
            if len(closure) == len(table):
                return seeds
    raise AssertionError("The whole system generates itself")


def check(name, base, expected):
    bose = tripling(base, bose=True)
    direct = tripling(base, bose=False)
    for table in (base, bose, direct):
        assert_steiner(table)
    seeds = [minimum_seeds(table) for table in (base, bose, direct)]
    assert tuple(map(len, seeds)) == expected
    ground = seeds[0]
    homomorphisms = sum(
        generated_labels(base, ground, labels, lambda a, b: (-a - b) % 3) is not None
        for labels in product(range(3), repeat=len(ground))
    )
    degree = len(ground)
    assert (homomorphisms == 3**degree) == (len(seeds[2]) == degree + 1)
    print(f"{name}: ranks {expected}; {homomorphisms} ternary homomorphisms.")
    print("  witnesses:", seeds)


def main():
    check("Fano plane", cyclic(7, [(0, 1, 3)]), (3, 3, 3))
    check("Affine plane", affine(2), (3, 3, 4))
    check("Cyclic order 13", cyclic(13, [(0, 1, 4), (0, 2, 7)]), (3, 3, 3))
    check("One triple", affine(1), (2, 3, 3))


if __name__ == "__main__":
    main()
