# Connected mutual visibility in powers of paths

[Read online](PAPER.md) · [Download PDF](path-power-visibility.pdf?raw=true) · [LaTeX source](path-power-visibility.tex)

For the `k`-th power of an `n`-vertex path, the connected and ordinary mutual-visibility numbers both equal `n` if `n ≤ k+1` and `min(n-1, 2k)` otherwise.

`PathPowers.lean` models vertices and walks explicitly. It checks the upper bound for any mutual-visibility set and constructs a connected witness meeting the bound. `verify.py` searches small graphs independently.

Use Lean 4.19.0 and Python 3.10 or later.

```text
lake build
python verify.py
```
