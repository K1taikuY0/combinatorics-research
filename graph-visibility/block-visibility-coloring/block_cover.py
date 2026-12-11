"""Linear-time 2-distance mutual-visibility and clique covers of block graphs."""

from math import inf


def incidence_forest(order, blocks):
    """Make the incidence forest, adding a one-vertex block for each isolate."""
    blocks = [tuple(block) for block in blocks]
    members = {v for block in blocks for v in block}
    blocks.extend((v,) for v in range(order) if v not in members)
    adj = [[] for _ in range(order + len(blocks))]
    for block_id, block in enumerate(blocks, order):
        for v in block:
            adj[block_id].append(v)
            adj[v].append(block_id)
    return adj


def vertex_message(children, allow_centers):
    """Index the four entries by selected center and parent coverage."""
    result = []
    for selected in (0, 1):
        uncovered, covered = 0, inf
        for child in children:
            no, yes = child[selected]
            uncovered, covered = uncovered + no, min(
                covered + min(no, yes), uncovered + yes
            )
        if selected and not allow_centers:
            result.append((inf, inf))
        else:
            result.append((selected + covered, selected + min(uncovered, covered)))
    return result


def block_message(children):
    """Index by the parent's center choice and the coverage sent to it."""
    result = [[inf, inf], [inf, inf]]
    for parent_selected in (0, 1):
        for block_selected in (0, 1):
            for total in range(parent_selected, 3):
                # The count of selected centers is capped at two.
                counts = [inf] * 3
                counts[parent_selected] = block_selected
                for child in children:
                    updated = [inf] * 3
                    for used, cost in enumerate(counts):
                        for selected in (0, 1):
                            received = int(bool(block_selected) or total > selected)
                            next_count = min(2, used + selected)
                            updated[next_count] = min(
                                updated[next_count], cost + child[selected][received]
                            )
                    counts = updated
                sent = int(bool(block_selected) or total > parent_selected)
                result[parent_selected][sent] = min(
                    result[parent_selected][sent], counts[total]
                )
    return result


def minimum_cover(order, blocks, *, allow_centers=True):
    """Return the minimum cover size from the maximal cliques of a block graph.

    Vertices have indices 0 through order - 1. The input blocks must be
    the maximal cliques of a block graph, with singleton blocks optional.
    """
    adj = incidence_forest(order, blocks)
    parent = [-2] * len(adj)
    table = [None] * len(adj)
    answer = 0
    for root in range(order):
        if parent[root] != -2:
            continue
        traversal = [root]
        parent[root] = -1
        for v in traversal:
            for w in adj[v]:
                if parent[w] == -2:
                    parent[w] = v
                    traversal.append(w)
                elif parent[v] != w:
                    raise ValueError("The vertex-block incidence graph must be a forest")

        for v in reversed(traversal):
            children = [table[w] for w in adj[v] if parent[w] == v]
            table[v] = (
                vertex_message(children, allow_centers) if v < order
                else block_message(children)
            )
        answer += min(row[0] for row in table[root])
    return answer
