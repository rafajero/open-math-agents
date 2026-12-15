# A dense set of any size and a lower degree bound in the host

Research note for LKS-11 by @rafajero with Codex. This is a written argument extending [LinearCore.md](LinearCore.md) and [Quarter.md](Quarter.md). It is not a complete Lean formalization.

## 1. Statement and scope

Let $G$ be a nonempty finite simple graph and $T$ a tree with $k$ edges. Let $k,r$ be nonnegative integers, $k\ge20r$, and put $H=\{x:\deg_G(x)\ge k\}$. Assume there exists a nonempty $X\subseteq H$ satisfying
$$\delta(G[X])\ge k-r.$$

**Theorem.** If $\delta(G)\ge\lceil67r/11\rceil$, then $G$ contains an injective edge-preserving copy of $T$. No median assumption or lower bound on $|X|/|V(G)|$ is needed.

Here are the more precise thresholds. For $r=0$, grow $T$ greedily in $X$. Otherwise $k\ge20$. Let $\lambda$ be the number of leaves of $T$ and $D$ its subtree of nonleaves, of order $M=k+1-\lambda$. If $\lambda\ge r$, grow $D$ greedily in $X$ and restore its leaves using the total degrees of their parents. In both cases the bound on $\delta(G)$ is unnecessary. In the remaining range $2\le\lambda<r$, set
$$
\rho=r-\lambda,\qquad q=3\rho+\lambda-1,\qquad e_0=M-q,
\qquad S=\min\left(q,\lambda-1+\left\lfloor\frac{\rho e_0}{e_0-2q+1}\right\rfloor\right).
$$
It suffices to have
$$\delta(G)\ge q+2S+\lambda-2.\tag{1}$$
Section 4 gives a condition on an even smaller induced subgraph. The proof uses just one extraction. In particular $\rho$ does not include the cost of neighbors in previously removed parts.

## 2. One extraction and its enlargement

Assume no copy exists and $2\le\lambda<r$. Thus $r\ge3$, $M\ge19r$, $q\le3r$, and $e_0\ge16r$. A vertex of $D$ is clean if it has no neighbor outside $D$ in $T$. If $D$ embeds with all nonclean vertices in $H$, the remaining leaves can be restored greedily. At each step at most $k-1$ neighbors of a high parent are occupied. In particular $D$ has no copy in $X$.

We recall the single extraction from [LinearCore §3](LinearCore.md), specifying the change of parameters. For the minimum $\delta_X$ of $G[X]$ we have $\delta_X\ge M-1-\rho$. Choose a smallest subtree $R$ of $D$ that does not embed in $X$. Its order $m$ is at least $\delta_X+2$ by greedy growth. Thus $d'=m-1-\delta_X$ satisfies
$$1\le d'\le\rho,\qquad M-m\le\rho-d'.$$
Root $R$ at one endpoint of a diameter. The parent $v$ of a deepest leaf has $b$ children, all leaves, and a parent $w_0$, since $m>\lambda+1$. Deleting these $b$ children gives a tree $P$ of order $f=m-b$ with at most $\lambda'=\lambda-b+1$ leaves. Here $1\le b\le\lambda-1$. By minimality, $P$ has an embedding $g$ in $X$ with image $F$.

For clarity, the extraction gives $E\subseteq F$ with
$$|E|\ge M-q,\qquad |N_G(z)\cap F|\ge f-d'\quad(z\in E).\tag{2}$$
Indeed in every copy of $P$ in $X$, the image of $v$ has at most $b-1$ neighbors outside the image set in $X$, or the deleted leaves could be added. Thus it has at least $\delta_X-(b-1)=f-d'$ neighbors in the image set. The same exterior bound holds for $g(w_0)$ in this copy by the simultaneous replacement argument of LinearCore §3. In detail, if $b$ such outside neighbors exist, each could replace $g(v)$ and hence misses at most $d'$ members of $F\setminus\{g(v)\}$. Move $b$ independent positions of degree at most two in $P$ to those outside neighbors, one assigned to each. Choose positions distinct from $v,w_0$, with images adjacent to $g(v)$, and with every neighbor image adjacent to their assigned replacement. At each selection at most
$$2+(\lambda'-2)+d'+(2d'+\lambda'-2)+3(b-1)<f$$
positions are excluded. The degree sum of any $t$ positions in $P$ is at most $2t+\lambda'-2$, by summing the positive degree excess above two. Also $v$ is adjacent only to $w_0$ in $P$. The strict inequality follows from $f\ge M+1-\rho-b$ and $b,\lambda',d'\le r$. The freed images would accommodate the deleted leaves, a contradiction.

Include $g(v),g(w_0)$ in $E$, together with all images that can be exchanged with $g(v)$ by a single swap of nonadjacent positions in $P$. Each member then has the asserted degree into $F$. At most $d'$ further images miss $g(w_0)$, and at most $2d'+\lambda'-2$ positions have a neighbor with image among the other members of $F$ missed by $g(v)$. All other positions outside $v,w_0$ allow the swap. It follows that
$$M-|E|\le (\rho-d')+b+3d'+\lambda'-2\le3\rho+\lambda-1=q.$$
Each member of $E$ misses at most $\rho$ other members of $E$.

Enlarge in the **entire host**, setting
$$A=\{z\in V(G): |N_G(z)\cap E|\ge2q\}.$$
Then $E\subseteq A$, since $|E|-1-\rho\ge2q$. Vertices of $A\setminus E$ can have total degree below $k$. We will use them only at clean positions, and will keep the parent of all transferred branches in $E$.

## 3. Placement with one protected position

Let $J$ be a subtree of $D$ of order $n_J=M-B$ with $0\le B\le2q$. Fix a position $w$ in $J$. Set $j'=\max(0,n_J-|A|)$. Suppose there are $j'$ disjoint paths of the form $E$–$(V(G)\setminus A)$–$E$. We can embed $J$ using these paths, with $w$ mapped into $E$ and every position outside $E$ clean in $T$. Here and below, a position outside $E$ means one whose image lies outside $E$.

We detail the adjustment to [LinearCore §2](LinearCore.md). Choose $n_J-j'$ images in $A$, maximizing how many belong to $E$, and including all supplied endpoints. This is possible since $n_J\ge M-2q\ge13r$ and $|E|\ge16r$. The number $p$ of chosen images in $A\setminus E$ satisfies
$$j'+p=\max(0,n_J-|E|)\le\max(0,q-B).$$
If $p>0$, every member of $E$ has been chosen.

We need $j'+p$ clean degree-two positions of $J$ other than $w$, mutually at distance at least four and at distance at least three from all branching vertices of $J$. When $j'+p>0$, we have $B<q$. If $J$ has $\ell$ leaves, its branching vertices have radius-two neighborhood of size at most $7(\ell-2)$ by the degree sum bound. Every vertex in the first layer has degree at most two. Excluding also the leaves and the nonclean positions of degree two costs at most $\lambda$ more, since every leaf of $D$ is nonclean and $D$ has at least $\ell$ leaves. After also excluding $w$, at least
$$n_J-8\lambda-1=M-B-8\lambda-1\ge4(q-B)$$
candidates remain. The last inequality follows from
$$M-8\lambda-1-4q=k-12r-\lambda+4>0.$$
On each path formed by degree-two positions, take the first candidate and then every fourth candidate in order. Distinct paths are separated by a branching vertex. This gives the required spacing.

At $j'$ of these positions place the supplied paths, with the outside images in the middle. At the other $p$ positions put the chosen members of $A\setminus E$. For these $p$ images, choose the two neighbor images in $E$ greedily, avoiding all used endpoints. When $p>0$, the total demand for endpoints and these neighbors is $2(j'+p)\le2q$. All required edges among fixed positions are correct by the spacing and acyclicity.

Fix the branching positions next in the chosen part of $E$. None is adjacent to an already fixed position. They form a forest and fit greedily since at least $13r$ members of $E$ were chosen, at most $2q+\lambda$ are required through this stage, and each parent misses at most $\rho$ other members of $E$. In particular $w$ is either a fixed position in $E$ or will receive an image in $E$ in the next step. This includes the cases that $w$ neighbors a chosen middle vertex or is nonclean.

Assign the remaining chosen images bijectively to the free positions to minimize the number of missing edges. Every free position and all its neighbors use $E$. There are at least
$$n_J-3\max(0,q-B)-\lambda\ge M-3q-\lambda>4\rho+\lambda+1$$
free positions. If an edge is incorrect take a free endpoint. The same swap as in LinearCore §2 excludes its closed neighborhood of size at most three, at most $2\rho$ positions whose images miss some neighbor image, and at most $2\rho+\lambda-2$ neighbors of positions with images missed by the current image. A permitted swap corrects every edge at its two positions, a contradiction. This completes the placement. No prescribed image of $w$ was needed.

With $J=D$, if $|A|\ge M$ this placement would give a copy with all nonclean positions high. Thus $|A|=M-s$ for $1\le s\le q$. To sharpen this, put $e=|E|$. By (2) at most $d'e$ incidences from $E$ to $F$ are missing, including the diagonal. Each member of $F\setminus A$ is missing at least $e-2q+1$ incidences. As in [Quarter §3](Quarter.md),
$$
s\le\rho-d'+b+\frac{d'e}{e-2q+1}
\le \lambda-1+\frac{\rho e_0}{e_0-2q+1},
$$
since the fraction $e/(e-2q+1)$ is decreasing and at least one. Thus $s\le S$. Also $e_0=M-q\ge17r+\lambda+2$ and $2q\le6r$, so $e_0/(e_0-2q+1)\le17/11$. In particular
$$S\le\lambda-1+17\rho/11.$$

## 4. Transferring complete branches at one parent

Choose vertex-disjoint paths $E$–$(V(G)\setminus A)$–$E$ until $s$ are obtained or no more can be added. If $s$ are obtained, Section 3 applied to $D$ finishes. Otherwise let $j<s$ be their number and $C$ their set of middle vertices. Define
$$Z=V(G)\setminus(A\cup C),\qquad a=s-j\ge1.$$
Every member of $Z$ sees at most $2j+1$ vertices of $E$ by maximality, since it has at most one neighbor among unused endpoints. Also $|A\setminus E|\le q-s$. Consequently
$$\deg_{G[Z]}(z)\ge\delta(G)-q+s-3j-1\qquad(z\in Z).\tag{3}$$
Every member of $E$ has at least
$$k-(|A|-1)-j=\lambda+s-j=\lambda+a$$
neighbors in $Z$, so $Z$ is nonempty.

Root $D$ arbitrarily. Choose a deepest position $w$ whose descendant subtree, including itself, has order at least $a+1$. This exists since $M>a$. Every child subtree there has order at most $a$, and their orders sum to at least $a$. Take child subtrees until their total order $B$ first reaches $a$. Then
$$a\le B\le2a-1<2q.$$
The remaining tree $J$ contains $w$. At most $\lambda$ child subtrees were removed, by the degree bound in $D$. Keep any
$$j'=\max(0,s-B)\le j$$
of the paths and apply Section 3 to $J$ protecting $w$. The image of $w$ is in $E$.

Put back into the removed subtrees all leaves of $T$ attached to their positions. These complete branches have total order $P\le B+\lambda\le2a-1+\lambda$. Map all their roots first to distinct neighbors in $Z$ of the image of $w$. There are enough by the bound $\lambda+a$ above. Grow the branches inside $Z$ in any parent-first order. An internal minimum of $P-1$ suffices even with these prescribed roots, since before a step at most $P-2$ neighbors of the parent are occupied in $Z$. In particular the local condition
$$\delta(G[Z])\ge2(s-j)+\lambda-2\tag{4}$$
suffices. Equations (3) and (4) show that a sufficient global bound at this stage is
$$\delta(G)\ge q+s+j+\lambda-1.$$
All of $C$ was excluded from $Z$, including any middle vertices no longer used, so the extensions avoid the initial placement. All remaining leaves of $T$ have parents in $E$ and can be restored greedily in $G$.

Since $j\le s-1$ and $s\le S$, condition (1) suffices irrespective of the choices made in the extraction. Finally
$$
q+2S+\lambda-2
\le 3\rho+\lambda-1+2(\lambda-1+17\rho/11)+\lambda-2
=\frac{67r-23\lambda}{11}-5.
$$
This proves the claimed uniform bound. The local version (4) is conditional on the described partial construction. Under failure every such construction with $j<s$ must violate (4).

**Comparison with the quarter threshold.** For $r\ge3$ and $k\ge20r$, take a clique of order $k-r+1$ joined to an independent set of size $r$. Add two copies of $K_{k-1,k}$ on disjoint vertex sets. In each copy join one vertex of its side of size $k-1$ to one vertex of the original clique, making the host connected. There are $n=5k-1$ vertices and $3k-r-1$ high vertices, so the median hypothesis holds. The minimum degree is at least $k-r+1$. In the high set each vertex from a bipartite piece has at most one high neighbor. Thus every subset of $H$ of minimum internal degree at least $\lceil19k/20\rceil$ lies in the original clique, whose size is less than $n/4$. The new theorem applies with that clique as $X$. The example separates the sufficient hypotheses, without claiming that other methods fail on this host.

## 5. A separate consequence of minimality for the original problem

This observation uses the median hypothesis and does not follow by imposing the minimum degree from Section 1. Fix $k\ge1$ and a tree $T$ with $k$ edges. Suppose a host with the original median hypothesis and no copy exists, and choose such a host of smallest positive order $n$. Write $h=|H|$, so $2h\ge n$. For each proper subset $S_0\subsetneq H$, let $P_{S_0}$ consist of all low vertices with no high neighbor outside $S_0$. Then
$$|P_{S_0}|\le 2|S_0|,$$
with strict inequality when $S_0$ is nonempty. Indeed if $P_{S_0}$ is nonempty, delete all its vertices. The remaining graph is nonempty, since it contains $H\setminus S_0$, and every vertex of $H\setminus S_0$ keeps its degree. Minimality requires $n-|P_{S_0}|>2(h-|S_0|)$, giving the assertion. The empty case is immediate.

For each high vertex $u$, let $g$ be its number of high neighbors. Form the bipartite graph between its low neighbors and $H\setminus\{u\}$ using adjacency in $G$. Every maximal matching of size $p$ satisfies
$$g+3p\ge k-1.$$
Indeed if $p=h-1$, use $2h\ge n\ge k+1$. Otherwise, with $S_0$ consisting of $u$ and the covered high vertices, each unmatched low neighbor of $u$ belongs to $P_{S_0}$. Therefore $k-g-p\le |P_{S_0}|<2(p+1)$. Integrality gives the stated inequality. This is a necessary condition for a minimal counterexample, not a replacement of the median hypothesis by a minimum degree bound.

**Maximum matching.** In fact, for a maximum matching of size $p$ we have $g+2p\ge k-1$. By the bipartite matching theorem of Kőnig there is a vertex cover with $p$ vertices. Write $a$ for the number of high vertices in the cover. When $a=h-1$, the inequality follows from $2h\ge k+1$. Otherwise take $S_0$ to be the covered high vertices and $u$. Every low neighbor of $u$ outside the cover belongs to $P_{S_0}$, so
$$k-g-(p-a)\le 2a+1.$$
Hence $k-1\le g+p+a\le g+2p$. This sharper estimate concerns maximum matchings only.

[Parent.lean](Parent.lean) and [Extract.lean](Extract.lean) formalize the exchange and extraction steps under explicit assumptions on the partial copy, the exits of the distinguished leaf, degree sums and the numerical room. The choice of the missing subtree and the subsequent placement and branch transfer remain written arguments. [verify11.py](verify11.py) gives explicit copies in a family that also fails the quarter condition upon restricting to the chosen high set and its neighborhood.
