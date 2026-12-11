# Two outcome regions for a nonadditive vector subtraction game

[Read online](PAPER.md) · [Download PDF](nonadditive-subtraction-outcomes.pdf?raw=true) · [LaTeX source](nonadditive-subtraction-outcomes.tex)

The paper computes every normal-play outcome for the subtraction vectors
`(a, 2a), (3a, 4a), (8a, 12a)` with positive integer scale `a`. The
unit-scale game is a test case in Section 5 of
[Jin, arXiv:2612.10523v1](https://arxiv.org/abs/2612.10523v1).
The paper also shows that all translations preserving outcomes on the
entire board are nonnegative integer multiples of `(55a, 84a)`.

- [Lean proof](NonadditiveSubtraction.lean)
- [Independent Python verification](verify.py)

## Reproduce

Use Lean 4.19.0 and Python 3.10 or newer. The verifier uses the Python
standard library.

```sh
lake build
python verify.py
```

Lean proves `NonadditiveSubtraction.previousWin_iff_scaled` for every
initial position and positive scale from the direct well-founded
recurrence. The translation classification is proved in the paper.
The Python script checks both residue tests and the stated period against
direct dynamic programming on finite rectangles.
