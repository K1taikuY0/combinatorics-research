# Sprague–Grundy values for a nonadditive vector subtraction game

[Read online](PAPER.md) · [Download PDF](nonadditive-subtraction-grundy.pdf?raw=true) · [LaTeX source](nonadditive-subtraction-grundy.tex)

For every positive integer scale `a`, the moves
`(a, 2a), (3a, 4a), (8a, 12a)` give a Sprague–Grundy value determined
by the single integer `42⌊x/a⌋ − 55⌊y/(2a)⌋`. Two periodic words
and four exceptional phases give all the values. This refines the
[single-game outcome formula](https://github.com/K1taikuY0/combinatorics-research/blob/main/combinatorial-games/nonadditive-subtraction-outcomes/PAPER.md)
and determines normal-play outcomes of disjunctive sums.

- [Lean proof](Grundy.lean)
- [Independent Python verifier](verify.py)

## Reproduce

Use Lean 4.19.0 and Python 3.10 or newer. Both use only their
standard libraries.

```sh
lake build
python verify.py
```

`NonadditiveGrundy.grundy_eq_scaled` proves the formula from the
well-founded Sprague–Grundy recursion. The same file verifies the
minimum-excluded specification, the zero set, and the prescribed
translation invariance. The proof that these translations exhaust
the periods appears in the paper. The Python verifier independently
computes the full values and solves small sums directly by recursion.
