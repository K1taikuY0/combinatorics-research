# Mutual-visibility colorings of subdivided cliques

[Read online](PAPER.md) · [Download PDF](subdivided-clique-visibility.pdf?raw=true) · [LaTeX source](subdivided-clique-visibility.tex)

The note characterizes mutual-visibility color classes in the
once-subdivided complete graph. It proves that the ordinary and
independent mutual-visibility chromatic numbers are three for complete
graphs of orders 4 through 17 before subdivision. It confirms the
independent conjecture at every order with a Ramsey parameter at
most three. In an independent three-coloring, the largest possible
number of original vertices is 11 if they use at least two colors,
and 8 if they use all three. The tripling construction in the
paper implies the Ramsey lower bound `ρ(3n)` at every order.

- [Lean proofs](Visibility.lean)
- [Independent Python verification](verify.py)

## Reproduce

Use Lean 4.19.0 and Python 3.10 or newer.

```sh
lake build
python verify.py
```

Lean checks the ordinary two-color obstruction from the geodesic
constraints, cross-color obstructions for independent colorings, and
size inequalities. It proves the tripling construction preserves the
absence of monochromatic four-cliques and verifies the three explicit sharpness
certificates using `native_decide`. The geodesic characterization and
the applications of classical Ramsey numbers are given in the paper.
Python checks the constraints and sharpness certificates using
shortest-path searches.
