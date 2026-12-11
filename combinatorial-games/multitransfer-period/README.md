# Exact periods in a family of Lengyel multitransfer games

[Read online](PAPER.md) · [Download PDF](multitransfer-period.pdf?raw=true) · [LaTeX source](multitransfer-period.tex)

For positive even `a` and odd `c` with `a <= c`, the game
`L*(a,1,c)` has Grundy value
`(x % (c+1)) XOR ((x+y) % 2)`. Its least eventual horizontal period
is `c+1` and starts at the initial column. This gives one infinite
family in Question 3 of Danai, Ellis and Thanatipanonda.
[Original question](https://arxiv.org/html/2602.14325v1#Thmquestion3)

- [Lean 4 proof](TransferOne.lean)
- [Independent finite check](verify.py)

```sh
lake build
python verify.py
```

Lean checks that the explicit values satisfy the actual mex recurrence,
that the recurrence is unique, and that every eventual horizontal
period is a multiple of the stated least period.
