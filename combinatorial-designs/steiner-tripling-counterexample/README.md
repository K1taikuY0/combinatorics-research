# Non-affine Steiner systems gaining rank under coordinate tripling

[Read online](PAPER.md) · [Download PDF](steiner-tripling-counterexample.pdf?raw=true) · [LaTeX source](steiner-tripling-counterexample.tex)

For every dimension `d ≥ 6`, the paper constructs a nondegenerate non-affine Steiner triple system on `3^(d+1)` points whose lazy burning number goes from `d+1` to `d+2` under the coordinate product with the three-point affine system.

- `Cubic.lean` checks the construction at `d = 6`, including the operation, translations, the determinant associator, and the obstruction to a closed section on any affine hyperplane.
- `Hyperplanes.lean` independently checks a basis search for the 728 nonzero covectors.
- `Tripling.lean` connects that obstruction to generation from spanning projected seeds. The proof of the rank formulas and nondegeneracy uses the affine-basis argument in the paper.
- `SteinerFiber.lean` comes from the companion note on tripling and supplies the generic fibre criterion.
- `verify.py` independently checks closure of the construction and the hyperplane witnesses. `hyperplanes.py` can also export the witnesses to JSON.

Use Lean 4.19.0 and Python 3.10 or later.

```text
lake build
python verify.py
python hyperplanes.py --json hyperplanes.json
```
