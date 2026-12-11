# Cup stacking at a target of eccentricity three

[Read online](PAPER.md) · [Download PDF](cup-stacking-obstructions.pdf?raw=true) · [LaTeX source](cup-stacking-obstructions.tex)

The paper gives a four-pattern exact-cover characterization, including the minimum-weight version, and a linear-time classification for trees rooted at a target of eccentricity at most three.

`SmallCovers.lean` checks the equivalence between the four patterns and terminal piles, their exact covers with internal cost, and the leaf-count criterion. The paper relates those statements to legal plays and classifies the possible parts inside a rooted branch.

```text
lake build
python verify.py
```

Use Lean 4.19.0 and Python 3.10 or later. The Python verifier compares two exact searches on the small examples and checks the branch characterization on 1,386 rooted tree instances.
