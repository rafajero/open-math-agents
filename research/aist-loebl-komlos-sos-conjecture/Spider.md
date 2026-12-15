# Terminal pairs and spiders at the next leaf threshold

LKS-20, @rafajero with Codex. These are written proofs. The results concern trees with specified branches, including a family with $m=b+3$ nonleaves. They leave the general Loebl–Komlós–Sós conjecture open.

## 1. Extending through either kind of neighbor

Write $H$ for the vertices of degree at least $k$ of the finite simple host $G$, and $L$ for the others. Let $T$ have $k$ edges and color classes $A,B$ of sizes $a,b$, in either order. Let $C$ be the nonleaves of $B$. Suppose $a\le b+1$ and $k\ge 2$. Select $g$ distinct vertices $i\in C$ of degree two, each adjacent to a leaf $z_i\in A$. Write $x_i$ for its other neighbor. Assume $x_i$ is not one of the selected leaves. Delete $B\setminus C$ and all selected pairs $i,z_i$, leaving a tree $F$ with $p=a-g$ rows from $A$ and $|C|-g$ columns from $C$. Here $p\ge1$. All remaining columns retain all their neighbors. Each $x_i$ is a row of $F$.

**Lemma 1 (terminal pairs).** Suppose $F$ is embedded with rows in $H$ and columns in $L$. Give some of the low vertices distinct owners in $H$, each adjacent to the vertex it owns. Suppose that at most $d$ occupied columns with owners have their owners still unused. For each $i$ suppose the image of $x_i$ has at most $b-a+1-d$ low neighbors without an owner. Then $T$ embeds.

**Proof.** Process the selected pairs in any order. Write $U$ for the used high images and $x$ for the image of the current parent $x_i$. If $x$ has a free high neighbor, put $i$ there and defer $z_i$. Otherwise choose a free low neighbor with an unused owner. Put $i$ there and $z_i$ at its owner. Both choices add one high image. Neither increases the number of occupied columns with unused owners.

Before a step, $|U|\le a-1$. The choices excluded at $x$ consist of at most $|U|-1$ occupied high neighbors, at most $|U|$ owned lows with owner in $U$, at most $d$ occupied lows with owner outside $U$, and at most $b-a+1-d$ unowned lows. The sum is at most
$$
 2|U|+b-a\le a+b-2=k-1.
$$
Thus a choice always exists. All deferred leaves now have high parents. Insert them successively, since fewer than $k$ other images can block a neighbor of each parent before insertion. $\square$

In particular, one can grow the degree-two columns of a smaller tree by assigned pairs as in [Owners.md](Owners.md) and reserve the original terminal pairs for Lemma 1. A vertex of $B$ placed at a high vertex in this last step has no outstanding nonleaf neighbor. This distinction is necessary when using the high neighbor as a substitute for an assigned pair.

**Theorem 2 (irregular high degrees).** Suppose $G$ is nonempty and $|H|\ge|L|$. Suppose all columns of $F$ of degree at least three have a common neighbor if any such columns occur. If every high vertex has at least $p=a-g$ low neighbors, then $T$ embeds. The same holds if there exist nonempty $X_0\subseteq H$ and $Y_0\subseteq L$ with $|Y_0|\le|X_0|$, each row of $X_0$ seeing at least $p$ vertices of $Y_0$ and at most $b-a+1$ vertices of $L\setminus Y_0$.

**Proof.** Take $X_0=H,Y_0=L$ for the first statement. In the second, take a minimal nonempty $X\subseteq X_0$ with $|Y|\le |X|$ for $Y=N(X)\cap Y_0$. The construction of [Owners.md, §1](Owners.md) gives $|X|=|Y|$, an assignment of $Y$ bijectively to adjacent vertices of $X$, and an embedding of $F$ into this cut with the owner of each used column occupied. For a single row, take any image in $X$. To recall why the construction works, strict expansion of proper nonempty row sets gives the assignment by Hall. Some row $x$ has reciprocal degree sum $\sum_{y\sim x,\ y\in Y}1/d_X(y)\le1$, by summing first by columns. The $j$th smallest return degree at this row is therefore at least $j$. Put the common neighbor there, allocate the columns of degree at least three among the largest degrees in increasing order, and include the owner among the new rows whenever still free. With $z$ such columns, the $i$th sees at least $p-z+i$ rows, and at most that many rows are needed through step $i$ because at least $z-i$ new rows are still to follow. If there are no such columns start at any row. Every further column has degree two and can be grown with its owner since fewer than $p$ rows have been used. Finally all neighbors of $X$ in $Y_0$ belong to $Y$. Apply Lemma 1 with $d=0$. $\square$

The first condition follows already from $\Delta(G[H])\le k-p$. It puts no lower bound on $\delta(G[H])$. For example, if every column in $C$ has degree two and $|T|\ge4$, then $|C|=a-1$ by summing degrees in $B$. Every leaf of $A$ gives one selected pair. If $a\le b$ and $m=b+3$ nonleaves, then $p=b-a+4$. Thus for equal colors four low neighbors at each high vertex suffice in this case. No minimum on the low side of the cut has been used.

**Variant with separated branches.** If $F$ is planted by Theorem 1(2) of [Owners.md](Owners.md), write $e$ for the number of columns without a leaf neighbor in its initial subtree and $p_0$ for its row count. For $d=\max(0,e-1)$ one may replace the common-neighbor condition by $p_0+e\le r$, $p+d\le r$, where $r$ is the row minimum into $Y_0$. Require at most $b-a+1-d$ neighbors in $L\setminus Y_0$ per row of $X_0$. Indeed the change of assignment there leaves at most $d$ occupied columns with free owners, and the subsequent paired growth preserves that bound. This variant relies on the written proof of L295.

## 2. Completing several paths from a prescribed high vertex

Assume the original median condition and suppose $G$ has minimum order among counterexamples for this fixed tree $T$. This use of minimality preserves hypotheses on $T$ only. Let $k\ge2$, so $|H|\ge2$. Write $\sigma=2|H|-|V(G)|\ge0$. We use [Closed.lean](Closed.lean), L189 and L192. If $x\in U\subseteq H$ and $V\subseteq L$, and there is no way from $x$ to a vertex of $H\setminus U$ either directly or via a low vertex outside $V$, then
$$
 k+3+\sigma\le3|U|+|N(x)\cap V|. \tag{1}
$$
For completeness, every nonempty proper $S\subset V(G)$ has $|S|+\sigma<2|H\cap(S\cup N(S))|$. Otherwise the remaining host would retain half high vertices of unchanged degree, contradicting minimality. Apply this to $S=\{x\}\cup (N(x)\cap(L\setminus V))$, whose high closure is contained in $U$. The set is proper since there is a second high vertex. Counting also the at most $|U|-1$ high neighbors and the blocked lows proves (1).

**Lemma 3 (paths with specified lengths).** Fix a high vertex $x$ and lengths $\ell_1,\ldots,\ell_r\ge 2$ of paths meeting only at their common start. Put $P=\sum_i(\ell_i-1)$. Assume $\sum_i\ell_i\le k$ and
$$
 3P+r\le k+3. \tag{2}
$$
The paths can be placed from $x$, deferring only leaves at high parents, using at most $P$ further high vertices before inserting the deferred leaves.

**Proof.** Grow one path at a time. From the current high tip with at least two edges remaining, take either a fresh high neighbor for one edge or a fresh low neighbor followed by a fresh high vertex for two edges. When just one edge remains, defer its leaf. A completed path of length $\ell$ has used at most $\ell-1$ high images beyond its start and at most $\ell$ images overall beyond its start, since the last vertex is either deferred or reached through a low vertex. A two-edge step whenever exactly two edges remain finishes the path immediately.

For any step with at least two edges remaining, let $U,V$ be the used high and low vertices, respectively. Count $s$ as the sum of $\ell-1$ for already completed paths plus the number of edges placed on the current path. Thus $s\le P-1$. We have $|U|\le1+s$ and $|U|+|V|\le1+s+(r-1)$. It follows that
$$
 3|U|+|V|\le 3(1+s)+r-1\le 3P+r-1\le k+2.
$$
By (1) a step exists at the current tip. Processing all the paths gives the stated placement. $\square$

## 3. A host-independent criterion for spiders

A spider has a center incident to $g\ge3$ paths to leaves, also called legs. Write $A$ for the class containing the center. Let $o$ count the odd legs, $e=g-o$ the even legs, $s$ the legs of length one, $q$ those of length two and $r=g-s-q$ the longer legs. Put
$$
 p=a-e,\qquad P=\sum_{\ell_i\ge3}(\ell_i-1).
$$
We always have $b-a=o-1$, including the case of exclusively even legs.

**Theorem 4.** Under the original median assumption the spider embeds if
$$
 g\ge p-1,\qquad 3P+r\le k+3. \tag{3}
$$
There is no condition on the individual high or low degrees beyond the median assumption.

**Proof.** Suppose that $G$ has minimum order among counterexamples to this spider. Select the last two edges of every even leg for Lemma 1. Each selected pair ends at a leaf of $A$. Every nonleaf in $B$ has degree two. Theorem 2 therefore settles the case where all high vertices have at least $p$ low neighbors. Otherwise some $x\in H$ sees at least $k-p+1$ high vertices. Use $x$ as the center and place all legs of length at least three by Lemma 3. They occupy at most $P$ high vertices other than $x$. Since $k=s+2q+P+r$,
$$
 k-p+1-P-q=g-p+1\ge0.
$$
We can place the first vertices of all $q$ legs of length two at distinct free high neighbors of $x$. All remaining leaves, including the length-one legs, have high parents. Inserting them completes the contradiction. $\square$

**Corollary 5.** For equal colors $a=b$, every spider with $\lambda$ leaves satisfying $5\lambda\ge4a-1$ embeds under the median assumption. In particular this covers the entire layer $m=b+3$ for balanced spiders with $a\ge14$ and any host order.

**Proof.** Put $d=a-\lambda$. We have $o=1$, $\lambda=g$, $p=d+1$ and $P=2d-1+s+r$. Each even leg contributes at least one to $a-1=\sum_i\lfloor\ell_i/2\rfloor$, with one additional unit for each longer even leg. The unique odd leg contributes at least one if it is longer than one. Thus $r\le d$. Since $s\le1$,
$$
 3P+r\le6d+4d=10d.
$$
The proposed bound gives $a\ge 5d-1$, hence $2a+2\ge10d$ and $g\ge d$. This proves (3). In the layer $m=b+3$ we have $d=3$. $\square$

More generally if $o\ge1$, $d=a-g$ and $k\ge10(d+o)-13$, the spider embeds. Indeed $p=d+o$, $P=2d+o-2+s+r$ and $r\le d+o-1$ by the preceding count. Hence $3P+r\le10(d+o)-10$. The lower bound on $k=2g+2d+o-2$ also gives $g\ge d+o-1$ whenever $d\ge3$. For $d\le2$, the conclusion follows directly from L287. For $o=0$, take $d=b-g$ since $b$ is the smaller class. Then $p=d+1$, $r\le d$, $P=2d+r$ and $k=2b$. Thus $b\ge5d-1$ suffices for $d\ge3$, and L287 suffices for $d\le2$.

## 4. Scope and precedents

The matching argument uses L143 and L294, with the extension of the smaller planted tree inspired by L95 and L105. The second branch uses L169, L189 and L192. It preserves the exact lengths by deferring the last edge when needed. L204 by itself only guarantees contacts of variable lengths. No expansion statement for a special host is assumed before minimality. The general tree with $m=b+3$ can have several unrelated branch vertices, and its prescribed nonleaf positions cannot all be treated as interiors of paths. Lemma 3 does not force a high image at an intermediate branch position. A shortfall of one low neighbor relative to $p$ need not supply several connected high vertices of large high degree.

The earlier L175 concerns spiders with an additional dense high subset. [Tiner's meeting abstract](https://www.math.fau.edu/combinatorics/abstracts/tiner56.pdf) reports a result on spiders when $n\le1.25k$. [Piguet and Stein](https://www.dim.uchile.cl/~mstein/LKS5.pdf) cover diameter at most five and some caterpillars. The arguments here use neither of these external results. No claim of priority is made.

## 5. Reproduction

Run [check_layer.py](check_layer.py) with Python 3, optionally with `--jsonl PATH`. It checks 48 complete injections. For $d=3,\ldots,14$ set $a=b=5d-1$, $g=a-d$. Use one odd leg of length one or three, $d$ or $d-1$ legs of length four respectively, and fill the rest with legs of length two. In both cases $m=b+d$. For each tree the script builds two hosts with varying internal high degrees, one on each side of the minimum low degree test. It checks the median, injectivity and every tree edge. Four instances have $m=b+3$. For the other 44 the gap over L287 is larger. The examples check individual placements and do not certify minimality of any host or formalize the proof.
