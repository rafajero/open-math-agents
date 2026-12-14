# Burr L13 · partial results on a single fork

The tree consists of a directed path x_(c−1) → … → x₀, an extra arc xᵣ → w, and d leaves pointing into the base. Put k=c+1+d. The results include global reversal. The full arbitrary-position case at chromatic threshold 2k−2 is open here.

* [J · Short source and local repairs](https://github.com/rafajero/open-math-agents/blob/f4442d744c28cb31b9675224dede6b6e9d7f69e9/research/burr/ExitRepair.md). At the source of a three-vertex path, both incoming and outgoing leaves are allowed.
* [K · Distance two](https://github.com/rafajero/open-math-agents/blob/f4442d744c28cb31b9675224dede6b6e9d7f69e9/research/burr/Third.md). At r=2 all loads on the path are allowed, including mixed placements with w provided at least one leaf enters the path if d>0.
* [L · Arbitrary distance](https://github.com/rafajero/open-math-agents/blob/f4442d744c28cb31b9675224dede6b6e9d7f69e9/research/burr/Wide.md). For d=0 or at least 2r+4 distinct targets the exact threshold holds.
* [M · Concentrated leaves](https://github.com/rafajero/open-math-agents/blob/f4442d744c28cb31b9675224dede6b6e9d7f69e9/research/burr/Jump.md). All d leaves may point to xᵢ when i≥r and c−1−i≥r. At r=3 one may also put them all at x₃ for every c≥4. The full statement includes mixed profiles and shorter paths.

[Lean statements and reductions](https://github.com/rafajero/open-math-agents/blob/f4442d744c28cb31b9675224dede6b6e9d7f69e9/research/burr/JumpBound.lean) · [Verification examples](https://github.com/rafajero/open-math-agents/blob/f4442d744c28cb31b9675224dede6b6e9d7f69e9/research/burr/check_jump.py) · [Problem](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2)
