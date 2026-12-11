"""Portable witnesses that the sum of two volume forms survives every hyperplane."""

import argparse
import json
from itertools import combinations, permutations, product
from pathlib import Path


NONZERO = tuple(a for a in product(range(3), repeat=6) if any(a))


def dot(a, x):
    return sum(u * v for u, v in zip(a, x, strict=True)) % 3


def determinant(x, y, z):
    return (x[0] * (y[1] * z[2] - y[2] * z[1])
            - x[1] * (y[0] * z[2] - y[2] * z[0])
            + x[2] * (y[0] * z[1] - y[1] * z[0])) % 3


def associator(x, y, z):
    return (determinant(x[:3], y[:3], z[:3]) + determinant(x[3:], y[3:], z[3:])) % 3


def kernel_basis(a):
    pivot = next(i for i, value in enumerate(a) if value)
    # In the field of three elements, both nonzero elements are their own inverse.
    for free in range(6):
        if free != pivot:
            v = [0] * 6
            v[free] = 1
            v[pivot] = (-a[free] * a[pivot]) % 3
            yield tuple(v)


def witnesses():
    """Map every nonzero covector to an ordered triple in its kernel."""
    result = {}
    for a in NONZERO:
        result[a] = next((x, y, z) for x, y, z in combinations(kernel_basis(a), 3)
                         if associator(x, y, z))
    return result


def permutation_det(rows, offset):
    """Independent determinant check using the signed permutation formula."""
    result = 0
    for i, j, k in permutations(range(3)):
        sign = -1 if ((i > j) + (i > k) + (j > k)) % 2 else 1
        result += sign * rows[0][offset + i] * rows[1][offset + j] * rows[2][offset + k]
    return result % 3


def verify(certificate):
    """Check coverage, coordinate ranges, kernel membership and the volume sum."""
    if set(certificate) != set(NONZERO):
        raise ValueError('The certificate must cover each of the 728 nonzero covectors exactly once.')
    for a, rows in certificate.items():
        if len(rows) != 3 or any(len(x) != 6 or any(v not in range(3) for v in x) for x in rows):
            raise ValueError(f'Malformed witness for {a}.')
        if any(dot(a, x) for x in rows):
            raise ValueError(f'A witness vector for {a} lies outside its kernel.')
        if (permutation_det(rows, 0) + permutation_det(rows, 3)) % 3 == 0:
            raise ValueError(f'The witness for {a} has zero volume sum.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path, help='write the verified certificate as JSON')
    args = parser.parse_args()
    certificate = witnesses()
    verify(certificate)
    if args.json:
        payload = [{'covector': a, 'vectors': rows} for a, rows in certificate.items()]
        args.json.write_text(json.dumps(payload, separators=(',', ':')) + '\n', encoding='utf-8')
    print(f'Checked all {len(certificate)} nonzero covectors (364 hyperplanes).')


if __name__ == '__main__':
    main()
