# A dense subset of the vertices of degree at least k

Research note for LKS-10 by @rafajero with Codex. This is a written argument, extending [LinearCore.md](LinearCore.md). It is not a complete Lean formalization. No priority claim is made.

## 1. Statement

Let $G$ be a nonempty simple graph of order $n$, let $T$ be a tree with $k$ edges, and let $k,r$ be nonnegative integers with $k\ge20r$. Suppose there is a nonempty set
$$X\subseteq H=\{v:\deg_G(v)\ge k\},\qquad \delta(G[X])\ge k-r.$$
Write $h=|X|$.

**Theorem.** If $n<4h$, then $T$ embeds in $G$. No assumption on $|H|$ beyond the existence of $X$ is needed. Under the original median assumption, the vertices in $H\setminus X$ can have arbitrary degrees in $G[H]$ consistent with their total degrees.

More precisely, for $r=0$ or for $k\ge1$ and at least $r$ leaves, there is no size condition on $X$ other than the hypotheses above. For $2\le\lambda<r$, with $\lambda$ the number of leaves, either of the following size conditions suffices in its stated range.

1. For every $\lambda$ in this range,
   $$n\le\left(1+\frac34\min\{\lambda+1,10\}\right)h.$$
   Section 4 gives a stronger parameter-dependent bound.
2. For $2\le\lambda\le5$,
   $$n<(\lambda+2)h.$$
   Section 5 gives additional cases of this second bound and shows sharpness of the strict threshold under the stated subset hypotheses.

The universal conclusion follows from item 2 for $2\le\lambda\le5$ and item 1 for $\lambda\ge6$. In fact $n=4h$ cannot be included in the universal conclusion without further assumptions. The restriction on the internal degree of the chosen set remains. In particular, the median hypothesis alone does not imply that such a large set $X$ exists by any argument here.

## 2. What carries over from the preceding proof

Throughout the proof let $Y=V(G)\setminus X$. A member of $Y$ may have degree at least $k$. We only use images in $Y$ at positions where no further degree guarantee is needed.

For $r=0$, grow the whole tree greedily in $X$, including the one-vertex case. Otherwise $k\ge20$. Write $D$ for the subtree of nonleaves of $T$, of order $M=k+1-\lambda$. Call a vertex of $D$ clean when it has no neighbor in $T$ outside $D$. Once $D$ embeds with all its nonclean vertices mapped to $X$, the remaining leaves can be restored greedily. Each parent has degree at least $k$ and at most $k-1$ occupied neighbors before the step. If $\lambda\ge r$, grow $D$ greedily in $X$, since $M-1\le k-r$.

Assume henceforth that $2\le\lambda<r$ and there is no embedding. Use the parameters of LinearCore §1,
$$
\rho=r-\lambda+\left\lfloor\frac{\lambda-1}{2}\right\rfloor,
\qquad q=3\rho+\lambda-1.
$$
In particular $M\ge20r+1-\lambda\ge19r$, $\lceil\lambda/2\rceil\le\rho\le r-\lambda/2$, and $2\lambda\le q\le3r-\lambda/2$. For any subtree with $\ell$ leaves, any $b$ vertices have degree sum at most $2b+\ell-2$, by summing the positive degree excess above two. Such a subtree of order at least two has $\ell\le\lambda$.

We apply the following steps from LinearCore with the designated set of high vertices replaced by $X$ and its complement replaced by $Y$. The residual set called $X$ in LinearCore §3 is a varying subset of the fixed $X$ used here.

* **Dense parts, LinearCore §§2–3 (L151–L152).** There is a partition of $X$ into nonempty sets $A_i$ with $E_i\subseteq A_i$ such that
  $$M-q\le |E_i|\le |A_i|<M,\qquad
  |E_i\setminus(N_G(x)\cup\{x\})|\le\rho\quad (x\in E_i),\qquad
  |N_G(x)\cap E_i|\ge2q\quad(x\in A_i).\tag{1}$$
  The extraction starts with the internal minimum on $X$. It uses the impossibility of embedding $D$ in $X$ and the restoration of leaves from $X$. Its alternating selection of branches at the centroid uses only the parts removed from $X$ and the vertices still in $X$. Neither the original median inequality nor any upper bound on degrees outside $X$ enters these steps.
* **Placement in one part, LinearCore §2 (L151).** In a subtree $J\subseteq D$ of order $M-B\ge M/2$ prescribe distinct images in $E_i$ for at most $\min(B,\lambda)$ pairwise nonadjacent leaves whose neighbors have degree two in $J$. Given $\max(0,|J|-|A_i|)$ disjoint paths of the form $E_i$–$Y$–$E_i$ avoiding those prescriptions, one can place $J$ in $A_i$ with the path middles at clean positions of degree two in $J$ mapped to $Y$. This uses only (1) and the tree bounds. In its application every edge from $J$ to a removed subtree has a prescribed endpoint in $J$.
* **Small forests, LinearCore §2.** Disjoint subtrees of total order at most $3M/4$, with at most $\lambda$ distinct prescribed roots in the parts, can be placed with all other vertices in the $E_i$ corresponding to their roots. The children of the roots are placed first, using (1).
* **Marked subtrees, LinearCore §5.** Root $D$ at a centroid, so each branch has order at most $M/2$. On each root-to-leaf path mark the third vertex of the first run of three consecutive clean, nonroot vertices of degree two in $D$, whenever there is such a run. There are at most $\lambda$ distinct marked descendant subtrees. They are disjoint, each has order at most $M/2$, and together they cover at least $M-8\lambda$ vertices. Indeed at most $2\lambda$ vertices fail the run condition individually, counting the root, nonclean positions and branching vertices. Deleting those leaves at most $3\lambda$ paths, with only the first two vertices on any path possibly uncovered. Each marked root has one child. When some marked subtrees are deleted, their parents become distinct nonadjacent leaves with neighbors of degree two in the remaining tree.

The new counting arguments replacing the use of the median in LinearCore §4 are given below.

## 3. A bound on the shortage of each part

Write $s_i=M-|A_i|$. The construction of §2 allows us to use the sharper estimate
$$
1\le s_i\le S:=\min\left(q,\lambda-1+\left\lfloor\frac{\rho e_0}{e_0-2q+1}\right\rfloor\right),
\qquad e_0=M-q.\tag{2}
$$

Here are the details from the extraction needed for this estimate. In one extraction, LinearCore §3 uses a smallest nonembeddable subtree of order $m$ in the residual set of minimum degree $\delta$. Write $d'=m-1-\delta$. Then $1\le d'\le\rho$ and $M-m\le\rho-d'$. A set $F$ of order $m-b$ is obtained by embedding the subtree minus $b$ sibling leaves, with $1\le b\le\lambda-1$. Every member of the resulting $E\subseteq F$ has at most $b-1$ neighbors in the residual set outside $F$. This holds for the two initial images and the images obtained by swaps, as proved there. Consequently each member of $E$ sees at least
$$\delta-(b-1)=m-b-d'=|F|-d'$$
members of $F$. Including the diagonal, at most $d'$ incidences into $F$ are missing per member of $E$.

Put $e=|E|$. By construction $A$ contains every residual vertex with at least $2q$ neighbors in $E$. Each member of $F\setminus A$ is therefore missing at least $e-2q+1$ incidences from $E$. Counting the missing incidences gives
$$
|F\setminus A|\le \frac{d'e}{e-2q+1},
\qquad M-|A|\le \rho-d'+b+\frac{d'e}{e-2q+1}.
$$
The ratio $e/(e-2q+1)$ is decreasing for $e\ge e_0\ge16r$ and is at least one. Taking $d'\le\rho$ and $b\le\lambda-1$ proves (2).

We will use
$$M-4q-5S>0.\tag{3}$$
In fact $e_0\ge17r-\lambda/2$ and $2q\le6r-\lambda$, so $e_0/(e_0-2q+1)\le17/11$. Thus
$$
M-4q-5S\ge20r+10-10\lambda-\frac{217}{11}\rho
\ge 10+\frac{3r}{11}-\frac{3\lambda}{22}>0.
$$

## 4. Connections with fewer matched pairs

Define for $1\le a\le S$
$$
t_a=\left\lceil\frac{\lambda a}{M-8\lambda}\right\rceil,
\qquad
C_a=\frac{(M-q-2S+2a-t_a+1)(\lambda+a-t_a+1)}{(M-S)t_a}.
$$
The stronger size condition promised in item 1 is
$$n<\left(1+\min_{1\le a\le S} C_a\right)h.\tag{4}$$
We prove that failure implies the reverse weak inequality.

In each part independently, choose vertex-disjoint paths $E_i$–$Y$–$E_i$ until either $s_i$ are obtained or none can be added. In the first case the placement lemma with $J=D$ gives an embedding. Thus there are $j_i<s_i$ paths. Let $U_i$ consist of the vertices of $E_i$ other than their $2j_i$ endpoints. A neighbor $y\in Y$ of $u\in U_i$ gives an active incidence if $y$ was not used as a middle vertex in part $i$. Each $y$ has at most one active incidence from each part by maximality. The paths in different parts are provisional. Only the paths in one part will be used.

For part $i$, set $a=s_i-j_i$ and $t=t_a$. We have $1\le t\le\min(\lambda,a)$ since $M-8\lambda\ge11r$ and $a\le q\le3r$. Form a bipartite graph between $U_i$ and $X\setminus A_i$. A pair is linked by a direct edge of $G$ or by a common neighbor in $Y$ with active incidences to both endpoints.

**A matching of size $t$ suffices.** The average size of the marked subtrees is at least $(M-8\lambda)/\lambda$. If there are at least $t$, the largest $t$ have total order at least $t(M-8\lambda)/\lambda\ge a$. If there are fewer, their whole union has size at least $a$. Choose the largest in order until reaching total size $B\ge a$. Then $B\le M/2$, since either the first suffices or $B<2a\le2q\le M/2$.

Assign a distinct matched pair to each chosen subtree, prescribing its parent in $J$ (the remaining tree) at the endpoint in $U_i$. Use the direct edge when present, with the marked root at the other endpoint. Otherwise put the clean marked root at a witnessing vertex of $Y$ and its unique child at the other endpoint. The witnesses are distinct because each has at most one active incidence from the chosen part. They avoid the chosen part's path middles. Apply the small-forest procedure to complete these subtrees in the other parts. In $J$ the number of prescribed leaves is at most $\min(B,\lambda)$. Retain just $\max(0,s_i-B)\le j_i$ of the original paths and use the placement lemma. All low positions are clean and all high positions are in $X$. Restoring the leaves gives the forbidden copy.

**Counting under failure.** Take a maximal matching in each bipartite graph. It covers at most $t-1$ vertices on either side for that part. Every uncovered $u\in U_i$ has at most $t-1$ neighbors in $X\setminus A_i$, at most $|A_i|-1$ neighbors in $A_i$, and at most $j_i$ inactive neighbors in $Y$. Its number of active incidences is at least
$$k-(|A_i|-1)-(t-1)-j_i=\lambda+a-t+1.$$
At every such incidence, all other active endpoints lie among the covered vertices on the right. Hence the total active multiplicity there is at most $t$.

Give each active incidence at $y\in Y$ weight equal to the reciprocal of the active multiplicity at $y$. The total is at most $|Y|$, counting by columns as in L143. Every uncovered vertex contributes at least $(\lambda+a-t+1)/t$. The proportion of uncovered vertices relative to $|A_i|$ is at least
$$
\frac{M-q-2s_i+2a-t+1}{M-s_i}
\ge \frac{M-q-2S+2a-t+1}{M-S}.
$$
The fraction on the left decreases with $s_i$, since it equals $2-(M+q-2a+t-1)/(M-s_i)$ with positive subtracted numerator. Thus $|Y|\ge h\min_a C_a$, as required for (4).

For a convenient uniform bound the last fraction is strictly greater than $3/4$ by (3) and $t\le a$. We also have
$$\frac{\lambda+a-t+1}{t}\ge\min(\lambda+1,10).$$
For $t=1$ use $a\ge1$. For $t\ge2$ put $D_0=(M-8\lambda)/\lambda$. The ceiling gives $a>D_0(t-1)$, even when $a/D_0$ is an integer. Also $D_0-1\ge10+21/\lambda$, using $r\ge\lambda+1$ and $k\ge20r$. Therefore the numerator is greater than $\lambda+(D_0-1)(t-1)$. For $\lambda\ge10$ this is at least $10t$. For $\lambda\le9$, use $D_0-1\ge\lambda+2$ and $t\ge2$ to get at least $(\lambda+1)t$. This proves item 1 including its non-strict size condition.

## 5. Exact threshold when one connection suffices

The following two inequalities suffice for item 2.
$$
\left\lceil\frac{M-8\lambda}{\lambda}\right\rceil\ge q+\rho,
\qquad M-11\lambda+20\ge6q.\tag{5}
$$
They hold for $2\le\lambda\le5$. The table gives the margins at $k=20r$, and they only increase with $k$. The first column of margins checks the strict form equivalent to the ceiling condition.

| $\lambda$ | $M-8\lambda-\lambda(q+\rho-1)$ | $M-11\lambda+20-6q$ |
|---|---:|---:|
| 2 | $12r-1$ | $2r+27$ |
| 3 | $8r-5$ | $2r+9$ |
| 4 | $4r+5$ | $2r+9$ |
| 5 | $1$ | $2r-9$ |

**Separation of parts.** By (5) the largest marked subtree has order $B$ between $q+\rho$ and $M/2$. Both sides of its parent edge have order at most $M-q-\rho$. Any tree of this order or smaller that is a subtree of $D$ fits in a part $A_i$ with an arbitrary prescribed root in $A_i$. Put its at most $\lambda$ children in $E_i$ first, using (1), and grow greedily since every member of $E_i$ sees at least $M-q-\rho-1$ others there.

Consequently an edge between two parts gives the required embedding, by assigning the ends of the parent edge to its endpoints and growing the two sides separately. A member of $Y$ adjacent to two different parts also suffices. Place the clean marked root there, its parent in one part and its unique child in the other. Again grow the two remaining subtrees separately. Thus under failure no edge joins two parts, and the sets $Y_i$ of members of $Y$ touching the individual parts are pairwise disjoint.

**Paths with arbitrary endpoints in a part.** We show that $s=M-|A|$ disjoint paths $A$–$Y$–$A$ in a single part suffice. The endpoints need not belong to its subset $E$. We use all of $A$, since $D$ has order $M$. Write $x$ for the number of endpoints outside $E$ and $p=|A\setminus E|-x$. Then $s+p+x=M-|E|\le q$.

Choose $s+p$ clean positions of degree two in $D$, each at distance at least four from the branching vertices and at mutual distances at least six. Indeed if $D$ has $\ell$ leaves, the radius-three neighborhood of all branching vertices has size at most $10(\ell-2)$. There are at most $\ell-2$ such vertices, their degree sum is at most $3(\ell-2)$, and after the first layer each further layer has at most as many vertices as the preceding layer. Exclude the leaves and all other nonclean vertices as well, losing at most $\lambda$ additional positions. At least $M-11\lambda+20\ge6q$ candidates remain. In each path formed by the degree-two vertices, take the first candidate and then every sixth in path order. Different paths are separated by a branching vertex. This supplies enough positions.

Place the $s$ paths with their middle vertices at $s$ of these positions and put the remaining $p$ exceptional images of $A\setminus E$ at the other chosen positions. For every exceptional endpoint of a supplied path, fix its one further neighbor if it exists. For every other exceptional image, fix its two neighbors. These additional images are chosen in $E$ and must see the corresponding exceptional image. The number of places in $E$ required, including supplied endpoints already there, is at most
$$(2s-x)+x+2p=2(s+p)\le2q.$$
Condition (1) therefore suffices. The fixed paths and their extensions reach at most distance two from a chosen position. Two such groups have no edges between them by the separation of six, and no fixed position is adjacent to a branching vertex.

Fix the branching positions in $E$ as a forest, as in the placement lemma. There is room since $|E|\ge M-q\ge16r$ and $2q+\lambda+\rho\le8r$. At most $3s+x+3p+\lambda\le3q+\lambda$ positions in total are fixed. Every free position and all its neighbors have images in $E$, and every free position has degree at most two. There are at least $M-3q-\lambda>4\rho+\lambda+1$ free positions. The final swap argument of LinearCore §2 applies directly. In detail, minimize the number of incorrect edges by permuting the free images. For a free endpoint of an incorrect edge, exclude its closed neighborhood, the positions whose images miss a neighbor image, and the neighbors of positions with images missed by the current image. At most $3+2\rho+(2\rho+\lambda-2)$ choices are excluded by the degree sum bound. A permitted swap fixes every incident edge at the two positions without changing any other edge. This proves the assertion about $s$ paths.

**Counting private neighbors.** In one part put $u=|A|=M-s$. Each member has at least $k-(u-1)=\lambda+s$ neighbors in its own $Y_i$. Call a vertex of $Y_i$ strong if it has at least $2s$ neighbors in $A$. If there are at least $s$ strong vertices, choose $s$ disjoint paths greedily, which is impossible. Let $b<s$ be their number.

Using only the other vertices of $Y_i$ as middles, greedily select disjoint paths with both endpoints in $A$, stopping at $s-b$ or when no more can be taken. If $s-b$ are selected, add paths through all $b$ strong vertices one by one. At most $2s-2$ endpoints are occupied before any such step, so the two required neighbors are available. Thus the actual number $p$ selected satisfies $p\le s-b-1$.

The $u-2p$ unused vertices of $A$ each see at least $\lambda+s-b\ge\lambda+p+1$ nonstrong neighbors in $Y_i$. The $p$ selected middles contribute at most $p(2s-1)$ incidences, and every remaining nonstrong vertex has at most one unused neighbor by maximality. Hence
$$
\begin{aligned}
|Y_i|&\ge(u-2p)(\lambda+p+1)-p(2s-1)\\
&=(\lambda+1)u+p(u-2\lambda-2p-2s-1)\ge(\lambda+1)u.
\end{aligned}
$$
The final bracket is positive since $u\ge16r$, $p\le s\le3r$ and $\lambda<r$. Summing over the pairwise disjoint $Y_i$ gives $n\ge(\lambda+2)h$ under failure. This proves item 2.

**Sharpness for the subset hypothesis.** Take a clique $X$ of order $k-\lambda$ and attach $\lambda+1$ distinct private leaves to each vertex. Every vertex in $X$ has total degree $k$ and internal degree $k-\lambda-1\ge k-r$ because $\lambda<r$. The order is $(\lambda+2)h$. Each of the $M=k+1-\lambda$ nonleaves of $T$ would have to lie in $X$, which is one position too small. For $\lambda=2$ this gives equality $n=4h$. The example does not satisfy the original median hypothesis and does not challenge the general conjecture.

The counting in §4 builds on the active-incidence and matching arguments of LinearCore and [Contacts.lean](Contacts.lean), in particular L143–L150. Those Lean results do not by themselves certify this extension with different multiplicities and a smaller designated high set.
