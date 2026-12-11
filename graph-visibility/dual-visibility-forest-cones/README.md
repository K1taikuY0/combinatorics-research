# Dual mutual-visibility coloring of cones over forests

[Read online](PAPER.md) · [Download PDF](dual-visibility-forest-cones.pdf?raw=true) · [LaTeX source](dual-visibility-forest-cones.tex)

The research note determines the dual mutual-visibility chromatic
number of the cone over every finite forest. It gives a restricted
answer to the noncolorability question in Section 7 of Babu et al.
[Source question](https://arxiv.org/html/2609.31427v1#S7)

- [Lean 4 proofs](ForestConeVisibility.lean)
- [Independent forest enumerator](verify.py)

```sh
lake build
python verify.py --max-order 13
```

Lean 4.19.0 checks the universal-vertex criterion, seven obstructions
and their transfer along witness-preserving embeddings, and markings
of the allowed families. The paper proves which families and
obstructions occur in arbitrary forests. The standard-library Python
verifier compares exhaustive search with the classification for
all unlabeled forest rims up to the chosen order.
