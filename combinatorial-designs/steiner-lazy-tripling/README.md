# Lazy burning under two triplings of Steiner triple systems

[Read online](PAPER.md) · [Download PDF](steiner-lazy-tripling.pdf?raw=true) · [LaTeX source](steiner-lazy-tripling.tex)

A three-layer lift either generates all three points of each fiber or
stays in a graph section, once the chosen points generate the base.
Bose tripling preserves the lazy burning number of every finite
Steiner triple system with more than three points. The coordinatewise
product increases it precisely when the dimension of the space of
ternary homomorphisms equals the lazy burning number of the base.
[Original discussion, Section 5](https://arxiv.org/html/2608.25627v1#S5)

- [Lean 4 source](SteinerFiber.lean)
- [Independent verifier](verify.py)

```sh
lake build
python verify.py
```

Lean checks the section criterion, the Bose theorem, the seed-level
criterion for the coordinatewise product and its rank bounds. The
paper derives the dimension reformulation by elementary linear
algebra. The Python verifier independently checks the Steiner laws
and exhausts seeds for three small systems and the three-point system.
