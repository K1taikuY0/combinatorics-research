# Minimum cup transport on a path

[Read online](PAPER.md) · [Download PDF](path-cup-transport.pdf?raw=true) · [LaTeX source](path-cup-transport.tex)

For `n` vertices and an arbitrary target, the minimum cost is asymptotic to `n log(n)/(2 log(1+sqrt(2)))`, with a uniform additive error of order `n`. The paper gives explicit target-dependent upper and lower bounds and an exact subset dynamic program for small paths.

- `PathTransport.lean` combines the exact recurrence with discrete order-`n log(n)` upper and lower bounds for the optimum.
- `ExactDP.lean` proves the recurrence using a weighted pile-history model. `BalancedUpper.lean` constructs a bounded-cost play, and `LowerBound.lean` proves the discrete potential bound.
- `solve.py` gives an exact cost and an optimal sequence of moves. Its path vertices are numbered from zero.
- `verify.py` checks the original published table, compares against literal play search, and independently replays balanced constructions.
- `path-cup-transport.tex` contains the sharp integral and rounding proofs.

Use Lean 4.19.0 and Python 3.10 or later.

```text
lake build
python verify.py
python solve.py 10 3
```
