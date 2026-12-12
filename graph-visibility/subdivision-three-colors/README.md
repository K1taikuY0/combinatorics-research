# Three-colour mutual visibility on subdivided cliques

[Read online](PAPER.md) · [Download PDF](subdivision-three-colors.pdf?raw=true) · [LaTeX source](subdivision-three-colors.tex)

For a once-subdivided complete graph, the table classifies the possible
sizes of original colour groups under an ordinary mutual-visibility
colouring with a palette of three colours. Sort the positive sizes in
decreasing order. They are feasible exactly when they fit coordinate by
coordinate below a list in the corresponding row, allowing equality.

| Original colours | Maximal feasible sizes |
| --- | --- |
| One | (17) |
| Two | (10,1), (9,2), (8,3), (5,4) |
| Three | (7,1,1), (6,2,1), (4,3,1), (4,2,2), (3,3,2) |

The ordinary mutual-visibility chromatic number is four when
`18 ≤ n < R(4,4,4)`. For any palette size k, a colouring with q original
vertices having no incident edge of their own colour gives a k-edge-colouring
of the complete graph on 2n + q vertices with no monochromatic four-clique.

- [Profile checks](Profiles.lean) and [copy construction](Blowup.lean)
- [Independent implementation](verify.py)
- [Original question, Sections 2 and 6](https://arxiv.org/abs/2505.04144)

## Reproduce

Use Lean 4.19.0 and Python 3.10 or later with the standard library.

```sh
lake build
python verify.py
```

Lean checks all twelve exclusions and nine positive words with
`native_decide`. It proves completeness for the ordered step predicate,
the profile inequalities and the copy construction from the edge
constraints. The paper proves the shortest-path criterion and the
symmetry reduction. The first build runs the exhaustive tests.

Python generates forbidden edge patterns from the possible shortest paths,
checks the twelve exclusions in 4,038,067 search nodes, and uses actual
subdivision graphs for the nine positive words and the one-group example.
It compares distances on 8,832 same-colour pairs.
