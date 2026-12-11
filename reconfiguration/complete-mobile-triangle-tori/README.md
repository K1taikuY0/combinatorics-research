# Completely mobile general position on triangle tori

[Read online](PAPER.md) · [Download PDF](complete-mobile-triangle-tori.pdf?raw=true) · [LaTeX source](complete-mobile-triangle-tori.tex)

On the Cartesian product of a triangle and an `n`-cycle, the completely
mobile general position number is 3 for `n = 3, 4`, 4 for `n = 5, 6`, and 5
for `n ≥ 7`. The note gives labelled translation schedules and lifts
two finite move certificates to all larger cycle lengths.

- [Lean proofs](TriangleTori.lean)
- [Independent Python verification](verify.py)

## Reproduce

Use Lean 4.19.0 and Python 3.10 or newer. No third-party libraries are needed.

```sh
lake build
python verify.py
```

Lean checks the four small-torus obstructions and proves that the subset
search is exhaustive. It checks the finite labelled schedules and proves
the arithmetic preserving strict triangle inequalities under the band lift.
Finite checks use `native_decide`, which depends on `Lean.ofReduceBool`.
The column bound, the two-band representation of the schedules, and the
complete-coverage argument appear in the paper.

Python independently computes graph distances by BFS. It checks all 2,690
normalized obstruction candidates and 848 slides on tori with second
cycle length up to 60.
