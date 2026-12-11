"""Count token-sliding components in mutual-visibility layers of a tree."""

from collections import Counter


def plus(*terms):
    total = Counter()
    for term in terms:
        total.update(term)
    return total


def multiply(left, right, max_size):
    result = Counter()
    for i, a in left.items():
        for j, b in right.items():
            degree = i + j
            if degree <= max_size:
                result[degree] += a * b
    return result


def child_choices(choices, cap, max_size):
    """Count subsets of children, with the last entry pooling counts >= cap."""
    terms = [Counter({0: 1})] + [Counter() for _ in range(cap)]
    for option in choices:
        updated = [term.copy() for term in terms]
        for size, term in enumerate(terms):
            updated[min(size + 1, cap)].update(multiply(term, option, max_size))
        terms = updated
    return terms


def component_polynomial(adj, max_size=None):
    """Return layer counts of a nonempty tree, optionally through max_size."""
    if not adj:
        raise ValueError("The host tree must be nonempty")
    if max_size is not None and max_size < 0:
        raise ValueError("max_size must be nonnegative")
    max_size = len(adj) if max_size is None else min(len(adj), max_size)
    answer = Counter({i: 1 for i in range(min(2, max_size, len(adj)) + 1)})
    if max_size < 3:
        return answer

    parent = [-2] * len(adj)
    parent[0] = -1
    order = [0]
    for v in order:
        for u in adj[v]:
            if parent[u] == -2:
                parent[u] = v
                order.append(u)

    leaf = Counter({1: 1})
    lines = [Counter() for _ in adj]
    branches = [Counter() for _ in adj]
    for v in reversed(order):
        children = [u for u in adj[v] if parent[u] == v]
        nonleaf = [plus(lines[u], branches[u]) for u in children]
        choices = child_choices([plus(leaf, term) for term in nonleaf], 3, max_size)
        lines[v] = plus(*nonleaf)
        branches[v] = plus(choices[2], choices[3])

        root_leaf = multiply(leaf, plus(*(branches[u] for u in children)), max_size)
        # For a root of degree two, choose exactly two nonleaf children.
        root_line = child_choices(nonleaf, 3, max_size)[2]
        answer.update(plus(root_leaf, root_line, choices[3]))
    return answer
