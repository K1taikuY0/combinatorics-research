# Mutual visibility and connected mutual visibility in squares of cycles

[Read online](PAPER.md) · [Download PDF](cycle-square-visibility.pdf?raw=true) · [LaTeX source](cycle-square-visibility.tex)

The paper determines both mutual-visibility numbers of the square of every cycle.
From order 12 onward the connected number is four, with every extremal set a
translate of `{0, 1, 3, 4}`. The ordinary number is six from order 9 onward
except for odd orders at least 21, where it is seven.

- [Lean finite certificates and arithmetic](CycleSquare.lean)
- [Lean metric and counting lemmas](Metric.lean)
- [Independent Python verifier](verify.py)

## Reproduce

Use Lean 4.19.0 and Python 3.10 or later.

```sh
lake build
python verify.py
```

Lean checks the finite upper bounds and small connected witnesses,
the equivalence of the search to bounded walks, completeness of the
sublist enumeration, step bounds, odd upper-bound
arithmetic, balanced gaps, the parity switch, and the connected
gap-word argument. Finite exhaustions use `native_decide`.
The graph-level proofs appear in the paper. Python independently constructs
the adjacency lists and uses breadth-first search to check the small
cases and proposed configurations up through order 121.
