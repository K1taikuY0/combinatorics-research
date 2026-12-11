# Diameter-two graphs with equal chromatic and mutual-visibility chromatic numbers

[Read online](PAPER.md) · [Download PDF](diameter-two-visibility-equality.pdf?raw=true) · [LaTeX source](diameter-two-visibility-equality.tex)

The note proves that for every integer `k ≥ 3` there are arbitrarily
large diameter-two graphs with both chromatic numbers equal to `k`.
At least one has order `O(k^12 (log k)^6)`. The construction answers
the first question in Section 4 of
[arXiv:2610.39430](https://arxiv.org/abs/2610.39430).
It uses the oriented hyperedge construction of
[arXiv:2611.01012v2](https://arxiv.org/abs/2611.01012v2) and a completion
that preserves a fixed proper colouring.


## Reproduce

Use Lean 4.19.0 and Python 3.10 or newer. Both use only their standard
libraries.

```sh
lake build
python verify.py
```

The Lean development checks the proper colouring, distance bound,
unique common neighbours and the transfer from a visibility colouring
to a weak hypergraph colouring. The probabilistic existence proof and
order bound appear in the paper. The Python program checks small
completions by breadth-first search and verifies the completion of
Chaubal's example as a finite benchmark.
