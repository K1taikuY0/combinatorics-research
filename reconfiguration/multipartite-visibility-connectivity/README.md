# Connectivity of mutual-visibility reconfiguration on complete multipartite hosts

[Read online](PAPER.md) · [Download PDF](multipartite-visibility-connectivity.pdf?raw=true) · [LaTeX source](multipartite-visibility-connectivity.tex)

For complete multipartite hosts the vertex connectivity of the mutual-visibility reconfiguration graph is its minimum degree. The paper gives a formula for both and proves that deleting fewer vertices leaves the graph connected.

`ConnectivityCore.lean` checks the abstract overlap, regular-neighbourhood, and final spanning arguments. The graph-specific verification of their hypotheses is in the paper. `verify.py` independently builds the reconfiguration graphs by shortest-path search and tests the finite cases.

Use Lean 4.19.0 and Python 3.10 or later.

```text
lake build
python verify.py
```
