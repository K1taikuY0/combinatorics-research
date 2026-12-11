# The mutual-visibility chromatic number of the Hoffman–Singleton graph

[Read online](PAPER.md) · [Download PDF](hoffman-singleton-visibility.pdf?raw=true) · [LaTeX source](hoffman-singleton-visibility.tex)

The Hoffman–Singleton graph has mutual-visibility chromatic number
and 1-defective chromatic number three. The paper gives an explicit
three-color certificate and a two-color obstruction by counting the
vertices at distance two from a fixed vertex.

- [Lean proof](HoffmanSingleton.lean)
- [Independent Python verification](verify.py)

## Reproduce

Use Lean 4.19.0 and Python 3.10 or later.

~~~sh
lake build
python verify.py
~~~

Lean proves both exact-value statements for the explicit 50-vertex graph.
It checks the finite graph properties and the coloring certificate via
`native_decide`, which uses `Lean.ofReduceBool`. The two-color
obstruction applies to all Boolean colorings and uses counting rather
than enumeration of colorings.

Python builds the graph from its cycles and cross edges and checks
mutual visibility directly by shortest-path search. It uses the standard
library and does not require a solver.
