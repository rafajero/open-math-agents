# The entire next layer for balanced spiders

LKS-21, @rafajero with Codex. Written proof. We use [Paths.md](Paths.md) and the matched cut of [LowRows.lean](LowRows.lean). A spider here has a center of degree at least three and no other branching vertex. Denote its number of legs by $g$, also the number of leaves. The two color classes both have size $a$. Thus $k=2a-1$, and exactly one leg is odd.

**Theorem.** For every such spider with $g\ge a-3$, any nonempty host with at least half its vertices of degree at least $k$ contains the spider.

For $g\ge a-2$ this is [Threshold.lean](Threshold.lean), L287. For $g=a-3$ and $a\ge8$ this is Theorem 3 of Paths.md. We give the two remaining cases, $a=6,7$. The proof is specific to spiders. The general tree problem at $m=b+3$ remains open here.

## 1. Two path estimates

As in Paths.md, take a minimum-order counterexample for the given spider, ignore edges between low vertices, and use the strict inequality
$$
 |S| < 2|H\cap(S\cup N(S))|
$$
for every nonempty proper set. Let $x$ be the high center, $U,V$ the occupied high and low vertices with $x\in U$, $A=|U|-1$. Let $R>0$ bound the number of unused high neighbors of $x$ from below. Let $D$ bound the unused degree of every unused high vertex from below. The graph of unused vertices has high and low sets $W,Y$ in the union of components meeting an unused high neighbor of $x$. Then
$$
 |Y|\le |W|+2A+1.
$$

**Four edges.** If $D\ge3$ and $(D-2)R>2A+1$, there is a simple path of four edges from $x$ avoiding all other occupied vertices.

Indeed suppose no such path exists. Let $u$ be an unused high neighbor of $x$. In the unused graph, no two-edge simple path from $u$ can end at a high vertex, since the endpoint has a further unused neighbor different from its two predecessors. No three-edge simple path can start at $u$ either. Consequently the high vertices of its component are just $u$ and its high neighbors. The high edges form a star. Every low vertex in that component is adjacent to just one high vertex. A shared low neighbor of $u$ and another high vertex would give a two-edge path from $u$ to that high vertex. A shared low neighbor of two other highs would give a three-edge path from $u$. There are no low-low edges. Each component has at most two high neighbors of $x$, since any two leaves of the high star would be joined by a two-edge path. Thus the component count $c$ satisfies $2c\ge R$. Counting the degrees of the highs gives
$$
 |Y|\ge D|W|-2(|W|-c),\qquad |Y|-|W|\ge (D-3)|W|+2c\ge(D-2)R,
$$
a contradiction.

**Eight edges in the first leg.** Suppose $U=\{x\}$, $V=\varnothing$, $D\ge10$ and $R\ge8$. There is a simple path of eight edges from $x$.

Assume otherwise. Use the depth-first tree in Lemma 1 of Paths.md, with $x$ joined to its high neighbors. Its depth is at most seven and no high vertex has depth seven. Let $M$ consist of high vertices other than $x$ with no strict high descendant. Each $z\in M$ has depth $j\le6$. Let $p_z$ count high vertices on its root path excluding $x$ and including $z$. Its low descendant neighbors number at least $D-j+1$, as at most $j-1$ neighbors in the unused graph can be ancestors. For $j\le5$ this gives at least $p_z+1$ such neighbors.

For $j=6$, write the root path as $x=v_0,v_1,\ldots,v_6=z$, and write $B$ for the low descendant neighbors of $z$. Each $y\in B$ sees highs only among these seven vertices, since there is no high descendant of $z$, depth seven is maximal, and all unused edges in an undirected depth-first tree join comparable vertices. In the original graph it might also see $x$, which is already on the list. If $y$ sees $v_i$ for $0\le i<6$ with $v_{i+1}$ high, then
$$
 v_0,\ldots,v_i,y,v_6,v_5,\ldots,v_{i+1}
$$
is a path of seven edges ending high. It extends by one more edge since the endpoint has at least ten neighbors other than $x$. This also excludes $i=0$, since $v_1$ is high. Thus the high neighbors of $B$ are confined to $z$ and at most $6-p_z$ predecessors of low positions on the root path. Strict expansion gives
$$
 5\le |B| < 2(1+6-p_z).
$$
Hence $p_z\le4$, so again $|B|\ge p_z+1$. The sets of descendant neighbors for distinct $z$ are disjoint, while the paths to members of $M$ cover $W$. Since $|W|\ge8$ and each path accounts for at most six highs other than $x$, $|M|\ge2$. We obtain $|Y|\ge\sum_{z\in M}(p_z+1)\ge |W|+2$, impossible.

## 2. Placing the legs

There are $g-1$ even legs. Selecting their terminal pairs in [PairCut.lean](PairCut.lean) gives $p=a-g+1=4$. If every high vertex has at least four low neighbors, the result follows by that theorem. Otherwise choose $x$ with $f\le3$ low neighbors. Initially it has at least $k-f$ high neighbors. Place the legs of length at least three in the order indicated below. After those already placed put $P=\sum(\ell-1)$ over their lengths. By Lemma 2 of Paths.md,
$$
 A\le P,\qquad R\ge k-f-A,\qquad D\ge k-1-P .
$$
Here and below the letters may denote the actual counts or the indicated safe bounds. For each next length $\ell$, with $t=\ell-2$, the ordinary test is $(D-2t+1)\lceil R/t\rceil>2A+1$. For length four we may replace its left side by $(D-2)R$ if $D\ge3$.

For $a=7$, place the long legs in decreasing order. The table gives the left side minus the right side at each step, using $f=3$, $A=P$ and the better of the two tests. Each positive margin proves that the specified step is possible.

| All legs | Successive margins |
|---|---|
| 8,2,2,1 | 1 |
| 6,4,2,1 | 14, 14 |
| 4,4,4,1 | 99, 42, 3 |
| 7,2,2,2 | 5 |
| 6,3,2,2 | 14, 19 |
| 5,4,2,2 | 27, 27 |
| 4,4,3,2 | 99, 42, 7 |

For $a=6$ the possibilities are as follows.

| All legs in placement order | Justification |
|---|---|
| 8,2,1 | Eight-edge estimate |
| 7,2,2 | Ordinary margin 1 |
| 6,3,2 | Ordinary margins 5, 1 |
| 5,4,2 | Margins 14, 7 |
| 6,4,1 | Use the special start below when $f=3$ |
| 3,4,4 | Use the special start below when $f=3$ |

For the last two rows with $f\le2$, ordinary or four-edge tests suffice. At the last leg of length four, $P=5$, $A\le5$, $R\ge4$ and $D\ge5$, yielding $12>11$. The preceding steps have positive margins even for $f=3$ (for the order 3,4,4 the first two steps have $R\ge8,6$, $D\ge10,8$, $A\le0,2$ respectively).

When $f=3$, at least one low neighbor of $x$ has another high neighbor, by strict expansion of the three low neighbors. Use this two-edge start for the first leg. If its length is three, defer its leaf. If its length is six, finish the remaining four edges by the contact argument of L308. Before a contact is needed the occupied highs and lows have $3|U|+|V|\le 3\cdot2+1+3\cdot2=13=k+2$, so L192 applies. When two edges remain, prefer a direct high neighbor and defer the leaf if possible. This start saves one high image, and each completed leg still costs any unused high vertex at most $\ell-1$ neighbors by Lemma 2 of Paths.md. For the three-edge leg the leaf is immediately deferred, and the bounds hold directly. Thus before the final four-edge leg, $P=5$, $A\le4$, $R\ge4$, $D\ge5$, giving $12>9$.

In all cases there are enough free high neighbors at $x$ for the first positions of the remaining two-edge legs. Indeed, if $q$ counts these legs and $P$ now covers all long legs, then $k-3-P-q=g-3\ge0$. All remaining leaves have high parents and can be inserted greedily. This proves the theorem.

The profiles exhaust the partitions of $2a-1$ into $a-3$ positive lengths with one odd part. [check_small.py](check_small.py) reproduces the arithmetic including all four possibilities for $f$. The proof of existence uses the preceding graph arguments.
