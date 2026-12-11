# Cup stacking on small complete binary trees

[Read online](PAPER.md) · [Download PDF](binary-tree-cup-stacking.pdf?raw=true) · [LaTeX source](binary-tree-cup-stacking.tex)

The seven-vertex complete binary tree cannot be stacked at the root under the move rule of Fay, Hurlbert and Tennant. Every target at heights 4 through 7 has an explicit legal play.

- `binary-tree-cup-stacking.pdf` gives the counterexample, counting bound, balance formulation and certificate coverage.
- `CupObstruction.lean` proves the nominal-cup counting bound and `BinaryCases.lean` specializes it to the seven-vertex tree.
- `BinaryCertificates.lean` checks the recorded positive cases at every target vertex of their stated depth. The file is generated deterministically by `make_lean.py` from `certificates.json`.
- `verify.py` replays the certificates with distances independently computed from the tree edges. It also checks the three small negative depth representatives by an exhaustive search.

Use Lean 4.19.0 and Python 3.10 or later.

```text
lake build
python verify.py
```
