# The clique bound for independent mutual visibility in Hamming graphs

[Read online](PAPER.md) · [Download PDF](hamming-independent-visibility.pdf?raw=true) · [LaTeX source](hamming-independent-visibility.tex)

Write `p` for the least prime divisor of the alphabet size `q`. The sum colouring of `q`-ary words attains the clique bound of `q` colours in dimensions `1 ≤ d < 2p`, and fails beyond that range. For `q = 3`, every proper three-colouring is affine, so three is the optimum exactly in dimensions 1 through 5.

`ZeroSumOrdering.lean` checks the short zero-sum ordering theorem, the sharp obstruction, and a schedule for changing the differing coordinates. `TernarySlice.lean` verifies the two-coordinate part of the affine-colouring argument. The graph interpretation and the propagation between slices are in the paper.

Use Lean 4.19.0 and Python 3.10 or later.

```text
lake build
python verify.py
```
