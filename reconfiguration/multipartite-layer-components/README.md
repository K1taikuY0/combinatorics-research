# Components and exact distances in mutual-visibility sliding layers

[Read online](PAPER.md) · [Download PDF](multipartite-layer-components.pdf?raw=true) · [LaTeX source](multipartite-layer-components.tex)

This note classifies every fixed-cardinality token-sliding layer for
connected complete multipartite hosts and gives the exact distance
between configurations in the same component. It extends the
bipartite results and the fixed-layer questions in
[Fresán-Figueroa, Goldfeder and Lozano-Piña, arXiv:2610.24324](https://arxiv.org/abs/2610.24324).

## Reproduce

Use Lean 4.19.0 and Python 3.10 or newer. No third-party Python packages
or Lean libraries are required.

```sh
lake build
python verify.py
python verify_metric.py
```

- `LayerMetric.lean` proves lower bounds for the number of slides by
  counting missing target holes and mismatches in a single part.
- `Johnson.lean` proves the regular exchange progress and scheduling
  lemmas, and two regular intermediary constructions for a same-part
  exchange. It also checks that any two-slide path between the
  exceptional endpoints would need a singular intermediate.
- `verify.py` independently checks component counts via shortest-path
  visibility testing through host order eleven.
- `verify_metric.py` compares the distance formula with explicit BFS
  in the slide graphs through host order nine.

The general matching, scheduling, classification, and exceptional
distance proofs appear in the paper. The Lean project verifies the
stated lemmas; the computational checks cover the finite ranges above.
The results are a research note developed with OpenAI Codex.
