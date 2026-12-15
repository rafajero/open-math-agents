# Moving high vertices across the cut

Research note for LKS-14 by @rafajero with Codex. Theorem 1 and the bound $5a\le k+9$ are verified in [Moving.lean](Moving.lean), as LKS.Moving.either_cut and LKS.Moving.small_class. Theorem 2 and the finite-order refinement using $\gamma$ are written proofs. In Lean, LKS.Moving.core and LKS.Moving.finite_bound give the moving cut with equal column thresholds and a correction for finite order. The Hall and deletion estimates in [Contacts14.md](Contacts14.md) give a separate approach.

The hypotheses in the formal statement of small_class match those of the [original problem](https://lefttosolve.com/p/aist-loebl-komlos-sos-conjecture), with the extra requirement on a specified color class. The orientation need not be unique. The tree condition is preserved. The embedding is a copy, so it need not be induced.

## 1. Tree families under the median condition

Let $T$ be a tree with $k$ edges. Let $G$ be a nonempty finite simple graph, $H=\{v:d_G(v)\ge k\}$, $L=V(G)\setminus H$, $h=|H|$ and $l=|L|$. Assume $h\ge l$. We seek an injective edge-preserving map from $T$ to $G$.

It suffices to consider trees of diameter at least six, by the Piguet–Stein case in [R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/8f54c26e35fd6894212a51eda353571b3d1274f2/proofs/aist-loebl-komlos-sos-conjecture.R1.H2.lean). Write $D$ for the subtree of nonleaves and $m=|D|\ge5$. Choose either color class $A$ of $T$. Put
$$
 a=|A|,\qquad C=V(D)\setminus A,\qquad c=|C|,\qquad
 p=a-1,\qquad q=c-1,\qquad s=p+q.
$$
The five interior vertices on a six-edge path show that both $c$ and $m-c$ are at least two. Each vertex of $C$ has degree at least two, so counting degrees in the color opposite $A$ gives $c\le a-1$. Likewise $m-c\le k-a$. Define
$$
 d=\max\{2,m-4\}.
$$

**Theorem 1.** Every such host contains $T$ if
$$
 k\ \ge\ s+d+\min\{p,d\}. \tag{1}
$$
In particular the single condition $k\ge 5a-9$ suffices. Indeed $a\ge3$, $s\le2a-3$ and $m\le 2a-1$. For $a\ge4$ these give $d\le2a-5$. When $a=3$ one has $m=5$, so (1) gives $k\ge7$. The remaining $k=6$ case of diameter six is a path with smaller color class of size three, covered by Bazgan–Li–Woźniak in [R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/8f54c26e35fd6894212a51eda353571b3d1274f2/proofs/aist-loebl-komlos-sos-conjecture.R1.H2.lean).

There is a second choice that can improve (1). Choose a nonleaf $u\in A$ and a nonempty set $B\subseteq C\cap N_T(u)$. Set $b=|B|$ and let $t$ count the leaves of $T$ in $A$ adjacent to vertices of $B$. Define
$$
 r=p-t,\qquad w=q+b-1,\qquad S=r+w.
$$
**Theorem 2.** Every such host contains $T$ if
$$
 k\ \ge\ S+d+p. \tag{2}
$$
Compared with the term $s+d+p$ in (1), the saving is $t-b+1$. One may use either orientation and the best available pivot. All leaves opposite $A$ are delayed, as are the selected $t$ leaves in the branch that places $B$ high. All hypotheses in (1) and (2) beyond the median condition concern the tree alone.

## 2. A cut with movable high vertices

For disjoint vertex sets write $e(X,Y)$ for their edge count and $e(X)$ for the number of unordered edges inside $X$. Write $d_X(z)=|N_G(z)\cap X|$.

**Lemma 3.** Fix integers $p\ge r\ge 1$, $w\ge 0$, and $S=r+w$. Suppose $h\ge r$. If
$$
 e(H)+e(H,L)> S h+p l-Sr+\binom r2, \tag{3}
$$
then there are disjoint sets $X\subseteq H$, $Y\subseteq V(G)$ with $|X|>r$ satisfying
$$
 d_Y(x)\ge w+1\quad(x\in X),\qquad
 d_X(y)\ge
 \begin{cases}
 r+1 & y\in Y\cap H,\\
 p+1 & y\in Y\cap L.
 \end{cases} \tag{4}
$$
The same conclusion holds starting with any disjoint $X_0\subseteq H$, $Y_0\subseteq V(G)$ with $|X_0|\ge r$ and potential above the barrier below. Neither expansion nor a median condition is needed for this lemma.

Start with $(X,Y)=(H,L)$ and keep
$$
 F(X,Y)=e(X)+e(X,Y)-S|X|-r|Y\cap H|-p|Y\cap L|
 > \binom r2-Sr.
$$
Remove from $Y$ a low vertex with at most $p$ neighbors in $X$ or a high vertex with at most $r$ neighbors there. Both operations preserve the strict inequality. If $x\in X$ has at most $w$ neighbors in $Y$, move $x$ from $X$ to $Y$. Edges from $x$ to $X\setminus\{x\}$ change from internal to crossing, with no loss. The potential changes by $S-r-d_Y(x)=w-d_Y(x)\ge0$. Each operation decreases $2|X|+|Y|$. At $|X|=r$ the crossing edges contribute at most $r|Y|$ and the internal edges at most $\binom r2$, contradicting the barrier. Thus the process ends above $r$ with (4).

The barrier is exact for this extraction statement. Take a clique of order $r$ as the initial high set and join it to every vertex of an independent low set. With degree threshold $k=r+1$ and at least two low vertices these labels are correct. The left side of (3) equals its right side when $p=r$, and no such $X$ exists. For $r\ge2$ two low vertices even meet the median condition. This example only concerns the extraction.

## 3. Using the cut

For the ordinary choice $r=p$, $w=q$, $S=s$, (4) suffices by [LKS.GrowCut.grow](HighCut.lean) (L85). Embed $A$ in $X$ and $C$ in $Y$. Root the tree left after removing leaves opposite $A$ and grow it in parent order. A vertex of $X$ has at least $c$ available candidates before excluding already occupied vertices of $Y$, and a vertex of $Y$ has at least $a$ candidates in $X$. Until a new position in either part is filled, strictly fewer than that many have been occupied in that part. The disjointness of the two parts prevents collisions across roles. Restore the removed leaves at high parents.

For the pivot choice in Theorem 2, $r\ge m-c-1\ge1$ and $w+1=c+b-1$. If every $x\in X$ has fewer than $b$ neighbors in $Y\cap H$, each has at least $c$ in $Y\cap L$. Use the ordinary embedding with these low columns only.

Otherwise put $u$ at such an $x$ with at least $b$ high neighbors in $Y$, and put $B$ injectively at those neighbors. Delete from $T$ the leaves opposite $A$ and the selected $t$ leaves in $A$. The remaining tree has parts of sizes $a-t=r+1$ and $c$. The already placed star is connected. Each remaining position can be added with a single earlier neighbor, since the host requirement concerns only tree edges and the domain is a tree. The same greedy count now uses $r+1$ neighbors in $X$ and at least $c$ in $Y$. All parents of the removed leaves land in $X$ or in the prescribed high images of $B$. Restore the leaves one at a time. Before any such insertion at most $k$ vertices are occupied, including the parent itself, leaving a free neighbor because its degree is at least $k$.

Section 5 checks the size condition $h\ge r$ when using Lemma 3.

## 4. Bounding the internal edges under failure

Assume there is no copy. Then
$$
 e(H)\le d h. \tag{5}
$$
Indeed if $e(H)>d h$, delete vertices from $H$ while their current degree is at most $d$. The strict edge excess persists, so a nonempty set remains with minimum internal degree at least $d+1$ and average internal degree greater than $2d$. If $m\ge6$ then $d+1=m-3$ and $2d\ge m-2$. Apply [LKS.Result.average](Mixed.lean) (L115), whose six-edge path hypothesis holds. If $m=5$ then $d+1=m-2$ and some vertex has degree at least $m-1$. Apply [LKS.Anchor.one_extra](Mixed.lean) (L103). The retained vertices are high in the original graph in both cases.

A finite-order refinement of (5) is available for $h\ge d+1$. In that case
$$
 e(H)\le dh-\gamma,\qquad
 \gamma=\min\left\{\binom{d+1}2,\left(d-\frac{m-2}2\right)(d+2)\right\}. \tag{6}
$$
Run the same deletion process, stopping also at $d+1$ vertices. That stopping size gives the first saving by the clique bound. Otherwise the final size is at least $d+2$ and the average degree is at most $m-2$ by L115 or L103, giving the second saving. Each deletion costs at most $d$ edges.

## 5. Combining the estimates

Write $E=e(H)$ and $J=e(H,L)$. The degree sum over the high vertices gives $kh\le 2E+J$. If (3) fails and there is no copy, (5) gives
$$
 kh\le (d+S)h+p l-Sr+\binom r2. \tag{7}
$$
For $r\ge1$, $Sr-\binom r2>0$, so $k\ge d+S+p$ contradicts (7) by $l\le h$. To check the size condition, use $r\le p$ and $S\ge r$. Thus $k\ge d+S+p$ implies $k\ge 2r$, hence $h\ge(k+1)/2>r$ because the graph has a high vertex. This applies to (2) and to the ordinary choice whenever $k\ge d+s+p$.

The other term in (1) is $k\ge 2d+s$. When $h\ge p$, the original cut criterion [LKS.Across.cut](HighCut.lean) (L86) would give a copy if $J>qh+pl-pq$. Under failure we therefore have
$$
 kh\le (2d+q)h+p l-pq < (2d+s)h,
$$
a contradiction. For $h<p$ the rectangle bound $J\le hl$ yields $kh\le 2dh+hl<(2d+p)h$ since $l\le h<p$. This also contradicts $k\ge 2d+s$. This proves (1) and (2).

For a specific host one can retain the full savings $p(h-l)+Sr-\binom r2$ in (7), plus $\gamma$ when (6) applies. In particular a copy follows whenever $h\ge r$, $h\ge d+1$ and
$$
 (d+S+p-k)h < p(h-l)+Sr-\binom r2+\gamma.
$$

## 6. Comparisons and limits

The earlier fixed cut (L84–L86) counts $J$. The moving cut counts $E+J$ with an extra charge on the high side. The earlier cut combined with (5) gives the term $2d+s$ in (1). The new term $d+s+p$ improves this threshold precisely when $d>p$. The mixed criteria L97–L102 in [Mixed.lean](Mixed.lean) exploit an internal minimum degree on a chosen high set. The argument here requires no positive lower bound on that degree. It gives a uniform sufficient condition and makes no claim of pointwise dominance over those tests.

For example subdivide each edge of a tree on $a\ge5$ vertices once. Add $3a-7$ new leaves at original vertices, including at least one at every original leaf. Take the original vertices as $A$. Now $m=2a-1$, $c=a-1$ and $k=5a-9$. The ordinary bound applies to every such shape, with arbitrary branching and no order bound on the host. The earlier threshold $2d+s$ is $6a-13$. For small diameter the known theorem still applies.

For a pivot example subdivide every edge of a path on twelve vertices once. Add four leaves at each of two subdivision vertices next to the same interior original vertex. Add thirty leaves at original vertices, including at least one at each end. Take the color containing the original vertices as $A$. Then $k=60$, $a=20$, $c=11$, $m=23$, $d=19$, $p=19$, $q=10$. The ordinary threshold (1) is $67$. With those two subdivision vertices in $B$ one gets $b=2$, $t=8$, $r=11$, $S=22$, and (2) gives $60$.

For comparison only, if one assumes the Erdős–Sós average-degree implication for $D$, a failure would give $2E\le(m-2)h$. The old fixed cut would then yield the sufficient threshold $m-2+s$ for $h\ge p$. This can improve (1). No such implication is invoked in the proofs.

The deletion of lows in [Minimal.lean](Minimal.lean) (L170–L173) and the contacts in [TerminalPaths.md](TerminalPaths.md) motivate looking for high endpoints of two-edge paths. A direct contact can have length one, which does not realize a prescribed subdivision. The cut above keeps disjoint roles and gives the required lengths. It works directly in the original host. The dense subset of [Quarter16.md](Quarter16.md) (L183) is unnecessary for these tree families. Trees with both color classes near half the order and few leaves generally fall outside (1) and (2). The full median-degree conjecture remains open in this argument.

## 7. Context and reproducibility

For the exact conjecture, see [Conjecture 1.2](https://arxiv.org/abs/1211.3050) with order $k+1$. For a related asymptotic statement in dense hosts see [Klimošová, Piguet and Rozhoň](https://doi.org/10.1016/j.ejc.2020.103106). Compare the [high-degree core argument of Cinna Davis](https://itsdavis.com/solved-conjectures/results/loebl-komlos-sos-high-degree-cores/proof/) and the [Erdős–Sós exposition by Wood](https://arxiv.org/abs/2609.17877). No claim of priority is intended.

Lean dependencies include the R1 reduction by @Jakeybakeypants, the R1.H2 proof by @PhantasticUniverse and earlier modules in this directory. See [FourSpare.lean](FourSpare.lean) for the construction of Base and Known. The three new modules depend on the earlier research files. They are not official solution files. Run [sweep14.py](sweep14.py) for the finite sweep of the asymmetric cut through six vertices and [verify14.py](verify14.py) for explicit embeddings at $5a=k+9$ and the sharp contact construction. These checks are independent of the general proofs.
