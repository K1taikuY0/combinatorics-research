# Vertex connectivity of mutual-visibility reconfiguration on trees

[Read online](PAPER.md) · [Download PDF](tree-visibility-connectivity.pdf?raw=true) · [LaTeX source](tree-visibility-connectivity.tex)

For a finite tree on at least two vertices, the full graph of
mutual-visibility sets under addition, removal and sliding has vertex
connectivity equal to its minimum degree. On stars of order at least
four this value is one less than the order. On every other tree it
equals the minimum sum of the endpoint degrees of an edge.

The equality of connectivity and minimum degree persists when the
allowed sets are restricted to any downward-closed subfamily containing
all pairs and any subset of the undirected slide edges is suppressed.
The numerical formula applies to the unrestricted graph.

- [Formal lemmas](TreeFans.lean)
- [Independent verification](verify.py)
- [Original question, Sections 3.3 and 7](https://arxiv.org/abs/2610.24324)

## Reproduce

Use Lean 4.19.0 and Python 3.10 or later. No external packages are needed.

```sh
lake build
python verify.py
```

Lean proves the cut bound for disjoint labelled routes, the singleton
connection argument under the displayed path hypotheses, cyclic
interval facts, the branch contradiction and the degree arithmetic.
The paper constructs the paths in the tree model and proves the
spanning-subtree reduction.

Python generates all 200 unlabelled trees of orders 2 through 10.
It enumerates the feasible sets from tree paths, builds the move graphs
and checks the degree formula. It also seeks as many vertex-disjoint
paths from each nonsingleton, nonempty source to distinct singletons as
the minimum degree, splitting vertices to give them unit capacity.
Together with the direct singleton checks this verifies connectivity
for these graphs. A seeded sample of restricted families and slides is
tested separately.
