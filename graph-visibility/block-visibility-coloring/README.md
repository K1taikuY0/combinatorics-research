# Distance mutual-visibility coloring of block graphs

[Read online](PAPER.md) · [Download PDF](block-visibility-coloring.pdf?raw=true) · [LaTeX source](block-visibility-coloring.tex)

The 2-distance mutual-visibility chromatic number of a block graph is
the minimum size of a cover by maximal clique blocks and open
neighborhoods. The note derives an exact characterization of when
it equals the clique covering number and gives a linear-time test.
[Source question, Section 8](https://arxiv.org/html/2510.10284v1#S8)

- [Lean proof of the covering reduction](BlockVisibilityCover.lean)
- [Block-tree algorithm](block_cover.py) and [direct verifier](verify.py)

```sh
lake build
python verify.py --max-order 10
```

Lean 4.19.0 checks the equivalence from the explicit separator
properties of a block tree and the local saturated-count rule. The
research note proves the graph interpretation of those hypotheses
and the correctness of the linear-time recurrence. The Python
verifier enumerates legal color classes independently.
