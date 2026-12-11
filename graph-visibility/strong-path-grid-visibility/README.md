# Visibility colourings of strong products of paths

[Read online](PAPER.md) · [Download PDF](strong-path-grid-visibility.pdf?raw=true) · [LaTeX source](strong-path-grid-visibility.tex)

The paper determines the total and outer mutual-visibility chromatic numbers in arbitrary dimensions. It also determines the dual number except for the general case with at least two minimum factors of order four, for which it proves an upper bound of four.

- `StrongGrid.lean` constructs avoiding geodesics and proves the diagonal obstructions, the exact outer formula in the range of minimum width at least three, the two-colour total construction, and impossibility statements.
- `DualFinite.lean` verifies the two small positive rectangles and certifies the exhaustive five-row search for the lower bounds.
- `DualTransfer.lean` shows why the finite exclusions apply to the larger strong products.
- `verify.py` uses independent shortest-path searches and reproduces the finite exclusions.

Use Lean 4.19.0 and Python 3.10 or later.

```text
lake build
python verify.py
```
