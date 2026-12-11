# Counting mutual-visibility token-sliding components of trees

[Read online](PAPER.md) · [Download PDF](tree-visibility-components.pdf?raw=true) · [LaTeX source](tree-visibility-components.tex)

For at least three tokens, each component has a canonical representative:
the leaves of a subtree in which every leaf is adjacent to a branch
vertex. The research note gives a coefficient formula and a rooted
dynamic program for the layer counts. This answers the component-count
question following Theorem 5.5 in the source paper.
[arXiv:2610.24324v1](https://arxiv.org/abs/2610.24324v1)

- [Lean 4 counting lemmas](TreeLayerCounting.lean)
- [Tree counting implementation](count_components.py) and [direct enumerator](verify.py)

```sh
lake build
python verify.py --max-order 11
```

The Lean development checks the ranked child-choice recurrence and the
abstract component counting step from its explicit hypotheses. The
paper proves the tree-specific bijection using the published component
theorem. The independent Python enumerator checks the graph model
directly on small trees.

To compute through one layer without keeping higher coefficients, use
`component_polynomial(adj, max_size=k)[k]`, where `adj` is the tree's
adjacency list.
