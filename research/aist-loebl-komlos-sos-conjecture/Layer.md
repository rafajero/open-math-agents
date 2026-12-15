# Two-sided degree test and irregular cuts

LKS-20. Partial results for the [median degree conjecture](https://lefttosolve.com/p/aist-loebl-komlos-sos-conjecture/), @rafajero with Codex. No change to the official statement. See [Next.md](Next.md) and [Owners.md](Owners.md) for earlier estimates and credits. Lean 4.33.1, with the imports of the LKS-19 research files.

Let $T$ have $k+1$ vertices, color classes of sizes $a\le b$, and $m=u+c$ nonleaves ($u$ in the first color, $c$ in the second). In the host $G$, let $H$ contain exactly the $h$ vertices of degree at least $k$, with $2h\ge n\ge1$, and $L$ the other $\ell$ vertices. Write $d(v)=|N(v)\cap H|$. All positive parts are taken separately.

**Theorem.** For $a\ge1$ and $m\le b+2+s$ every counterexample satisfies
$$
 \sum_{x\in H}(\deg(x)-k)+(a-1)(h-\ell)
 +\sum_{y\in L}((a-1-d(y))_++(d(y)-(b-1))_+)\ \le\ s h .
$$
See [Band.lean](Band.lean), `LKS.Interval.budget`. In particular, for $\lambda=a-3$ leaves, $s=1$ works. This is sufficient for an embedding if the left side is strictly larger than $h$.

**Proof.** The permutation count with optional leaf demands on *both* sides ([Both.lean](Both.lean), extending Charged.lean, credits in [ES-NOTICE.md](ES-NOTICE.md)) gives the following restriction on any two lists $X,Y$, including overlap, if there is no copy ([BothLists.lean](BothLists.lean)):
$$
 e(X,Y)\le (c-1)|X|+(u-1)|Y|+(b-c)|X\cap L|+(a-u)|Y\cap L|.
$$
Here edges from $X$ to $Y$ are ordered. For this formula we are in the nontrivial case $u,c\ge1$ forced by absence of a copy. Use $X=H\cup Z$ with $Z=\{y\in L:d(y)> b-1\}$, $Y=H\cup S$ with $S=\{y\in L:d(y)\ge a-1\}$. Expanding, we obtain
$$
 \sum_H \deg(x)+\sum_{L\setminus S}(a-1-d(y))+
 \sum_Z(d(y)-(b-1))+e(Z,S)\le (m-2)h+(a-1)\ell .
$$
Dropping $e(Z,S)$ and using $k=a+b-1$ gives the claim. The Lean proof chooses the second list by filtering on degree into the first, which is at least as strong.

**Separation of the bounds.** In [test_band.py](test_band.py) take $a=b=10,14,\ldots,174$, $m=a+3$, $h=\ell=4a$. Every high degree is $k$. The low degrees into $H$ are $a+2$ on a quarter and $a-2$ on the rest. The lower tail alone is $3h/4$, both tails sum to $3h/2$. Each instance has a separately checked embedding. These tests compare two criteria only. The same construction with half the degrees at $a$ and half at $a-2$ gives equality $h$ and shows why the strict test misses copies.

**Independent cut theorem.** In [MatchCut.lean](MatchCut.lean), disjoint sets of rows and columns, with at least one row, suffice if every row sees at least $r+(|Y_0|-|X_0|)_+$ columns, $r>0$. It is enough to cover the number of neighbors actually removed in a common trimming. The remaining subcut can be taken balanced with a perfect matching containing any prescribed edge of that subcut. [PairGrow.lean](PairGrow.lean) embeds a connected colored subtree with every column of degree two in that subtree if the number of row positions is at most the surviving minimum row degree. A matched row kept for each used column protects the recursion. This verifies part of Theorem 1 of Owners.md. Existence of such a cut and completion of the rest of the tree still need separate justification.
