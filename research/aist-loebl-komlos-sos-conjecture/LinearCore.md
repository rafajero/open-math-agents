# Loebl–Komlós–Sós with at least 95% of the degree threshold inside the high set

Research note for LKS-09 by @rafajero with Codex. This is a written proof of a special case. The full proof below has not been formalized in Lean.

**Theorem.** Let $G$ be a nonempty finite simple graph, let $k,r$ be nonnegative integers, and put
$$H=\{v\in V(G):\deg_G(v)\ge k\},\qquad L=V(G)\setminus H.$$
Suppose that $|H|\ge |L|$, every vertex of $H$ has at least $k-r$ neighbors in $H$, and $k\ge20r$. Then every tree $T$ with $k$ edges admits an injective edge-preserving map into $G$.

Equivalently the extra assumption on the high set is $\delta(G[H])\ge\lceil19k/20\rceil$ when $r$ is chosen as large as allowed. Neither $|V(G)|$ nor the number of leaves is restricted.

The proof first partitions $H$ into sets with large subsets of high internal minimum degree. In each part we try to fit the whole subtree of nonleaves, using a few disjoint paths through $L$. If all such attempts fall short, a count of incidences supplies enough connections to other parts to take care of the shortage.

## 1. Tree notation and numerical bounds

Call vertices in $H$ high and those in $L$ low. We use the elementary fact that a nonempty graph of minimum degree at least $s-1$ contains every tree of order $s$, even with a prescribed root image. Grow the tree one vertex at a time from that root. Before a step, at most $s-2$ neighbors of the parent are occupied.

The set $H$ is nonempty. For $r=0$, grow $T$ in $H$ by this fact, including the one-vertex case. Otherwise $k\ge20$. Let $\lambda$ be the number of leaves of $T$ and let $D$ be the subtree induced by its nonleaves, of order $M=k+1-\lambda$. Call a vertex of $D$ clean if it has no neighbor outside $D$ in $T$. At most $\lambda$ vertices are not clean. If $D$ embeds with all its nonclean vertices high, restore the leaves one at a time. Each parent has at least $k$ neighbors and at most $k-1$ of them are occupied before a step. When $\lambda\ge r$, the inequality $M-1\le k-r$ suffices to grow $D$ inside $H$.

Assume henceforth that no copy exists and $2\le\lambda<r$. In particular no subset of $H$ contains a copy of $D$. Define
$$\rho=r-\lambda+\left\lfloor\frac{\lambda-1}{2}\right\rfloor,
\qquad q=3\rho+\lambda-1.$$
We record the following bounds for later use.
$$
\begin{aligned}
M&\ge20r+1-\lambda\ge19r,\\
\lceil\lambda/2\rceil&\le\rho\le r-\lambda/2,
&2\lambda&\le q\le3r-\lambda/2,\\
4q+8\lambda&\le12r+6\lambda\le M,
&2(\rho+3q)&\le20r-4\lambda\le M,\\
4(q+\rho)&\le16r\le M,
&2(3q+\lambda)&\le18r\le M.
\end{aligned}
$$
For the lower bound on $\rho$, use $r\ge\lambda+1$. The bounds for $q$ then follow from its definition and $\lambda\ge2$.

Every subtree of $T$ of order at least two has at most $\lambda$ leaves, by pruning leaves outside it one at a time. In a tree with $\ell$ leaves, summing degrees gives
$$\sum_v\max(0,\deg(v)-2)=\ell-2.$$
Thus there are at most $\ell-2$ vertices of degree at least three, called branching vertices, and any $a$ vertices have degree sum at most $2a+\ell-2$.

Root $D$ at a centroid $c$, so each branch at $c$ has order at most $M/2$. Such a vertex can be found by moving into a component of size greater than $M/2$ after deleting the current vertex, whenever there is one. Each move strictly decreases the largest component size. We keep this root throughout.

## 2. Embedding inside one part

We work with sets $E\subseteq A\subseteq H$ satisfying
$$
|E|\ge M-q,\qquad
|E\setminus (N_G(x)\cup\{x\})|\le\rho\quad (x\in E),\qquad
|N_G(x)\cap E|\ge2q\quad(x\in A).
\tag{1}
$$

**Placement lemma.** Let $J$ be a subtree of $D$ of order $n=M-B\ge M/2$. Prescribe distinct images in $E$ for $b_0\le\min(B,\lambda)$ pairwise nonadjacent leaves of $J$, each with neighbor of degree two in $J$. Put
$$j=\max(0,n-|A|).$$
Suppose we have $j$ vertex-disjoint paths of length two with endpoints in $E$ avoiding the prescriptions and middle vertex in $L$. Then $J$ embeds respecting the prescriptions, using these paths at clean middle positions of degree two in $J$, with all remaining vertices mapped into $A$.

**Proof.** Choose $n-j$ high images from $A$, including the prescribed images and the supplied endpoints, maximizing how many come from $E$. The number of chosen images in $A\setminus E$ is
$$p=\max(0,n-j-|E|),\qquad j+p=\max(0,n-|E|)\le\max(0,q-B).$$
The choice is possible since $n-j-p=\min(n,|E|)\ge M/2$ and $2j+b_0\le 2q+\lambda\le7r<M/2$. When $p>0$, all of $E$ is chosen.

We need $j+p$ positions at pairwise distances at least four. They must be clean, of degree two in $J$, and at distance at least three from all branching vertices and prescribed leaves of $J$. If $j+p=0$ there is nothing to choose. Otherwise $B<q$. Write $\ell$ for the number of leaves of $J$.

* Exclude the vertices at distance at most two from the branching vertices. There are at most $\ell-2$ branching vertices and their degree sum is at most $3(\ell-2)$. Each vertex of the first layer outside this set of branching vertices has degree at most two, so it contributes at most one new vertex of the second layer. At most $7(\ell-2)$ positions are excluded.
* Exclude all $\ell$ leaves and the positions at distance at most two from the prescribed leaves. This costs at most $\ell+2b_0$ additional positions, since a prescribed leaf has a neighbor of degree two.
* Of the remaining positions, at most $\lambda-\ell$ are nonclean. Indeed every leaf of $D$ is nonclean, $D$ has at least $\ell$ leaves, and a vertex of degree two in $J$ cannot be a leaf of $D$.

At least
$$n-8\lambda-2b_0\ge M-8\lambda-3B\ge4(q-B)$$
candidates remain. Removing the vertices of degree different from two leaves paths. On each path take the first candidate and then every fourth candidate in path order. This retains at least a quarter of the candidates. Between candidates on distinct paths there is a branching vertex, so their distance is at least six. This supplies the desired positions.

Use $j$ of these positions for the low middle vertices and their two neighbors for the supplied endpoints. Put the $p$ chosen images from $A\setminus E$ at the remaining positions. Fix their neighbors next, using distinct unused members of $E$ adjacent to the corresponding image in $A$. If $p>0$, each such image has at least $2q$ neighbors in $E$, all in our selected set. Including every neighbor still to be fixed, the demand in this step together with all supplied endpoints and prescribed leaves is
$$2p+2j+b_0\le2(q-B)+B\le2q.$$
Thus before each choice strictly fewer than $2q$ vertices of $E$ are occupied. The distance conditions and acyclicity show that all edges between fixed positions are correct. A neighbor of a chosen middle position can be an ordinary, unprescribed leaf of $J$.

Fix all branching positions of $J$ next. None is adjacent to a position already fixed, by the distance conditions and the hypothesis on the prescribed leaves. They induce a forest. Grow each component from an arbitrary root inside the chosen part of $E$. At least $M/2$ members of $E$ were chosen. At most $2(j+p)+b_0+\lambda-2\le2q+2\lambda$ are required in total up to this point, and a parent image misses at most $\rho$ other members. The bound $2q+2\lambda+\rho\le9r<M/2$ suffices.

Assign the remaining selected high images bijectively to the free positions, minimizing the number of missing edges. Every free position has degree at most two in $J$, and it and all its neighbors have images in $E$. At most $3(j+p)+2\lambda$ positions are fixed. For $B\le q$ the number of free positions is at least $M-B-3(q-B)-2\lambda\ge M-3q-2\lambda\ge8r$. For $B>q$ it is at least $M/2-2\lambda\ge 15r/2$. Both are strictly greater than $4\rho+\lambda+1$.

If an edge is incorrect, take a free endpoint $i$ and consider swapping its image with that of another free position $z$. Exclude the closed neighborhood of $i$ in $J$, at most three positions. At most $2\rho$ further choices have images missing a neighbor image of $i$. The current image of $i$ misses at most $\rho$ other members of $E$. The preimages in $J$ of those used have at most $2\rho+\lambda-2$ neighbors in total. Excluding them as well leaves a permitted swap. The two positions are nonadjacent, and after the swap all their incident edges are correct. No other edge changes. This contradicts minimality and proves the placement lemma.

In particular any pair satisfying (1) has $|A|<M$ under our no-copy assumption, by taking $J=D$ with no prescriptions and $j=0$ if $|A|\ge M$.

**Small forests.** Suppose we have pairwise disjoint sets $A_i$ with corresponding $E_i$ satisfying (1). Consider disjoint subtrees of $D$ with total order at most $3M/4$ and at most $\lambda$ roots, each with a distinct prescribed image in one of the $A_i$. We can place every other vertex of each subtree in the $E_i$ corresponding to its own root. First place all children of the roots, avoiding all prescribed images. The total number of roots and these children is at most $\lambda+2\lambda+\lambda-2<2q$ by the degree sum bound and $q\ge2\lambda$. After that, grow greedily. Each parent image in $E_i$ has at least $M-q-1-\rho\ge3M/4-1$ neighbors there, and the parent itself occupies a position. The construction uses only the sets assigned to roots.

## 3. Extracting a part and restoring the degree bound

We partition $H$ into sets $A_i$ satisfying (1) with their respective $E_i$. Let $X$ be the remaining high vertices, initially $H$. The invariant is that every vertex of $X$ has strictly fewer than $\lceil\lambda/2\rceil$ neighbors in $H\setminus X$. For nonempty $X$ its internal minimum $\delta$ therefore satisfies
$$\delta\ge k-r-\lfloor(\lambda-1)/2\rfloor=M-1-\rho.$$

Choose a smallest subtree $R$ of $D$ with no embedding inside $X$, and write $m=|R|$. Greedy growth gives $m\ge\delta+2$. The effective deficit
$$d'=m-1-\delta$$
satisfies $1\le d'\le\rho$ and $M-m\le\rho-d'$. The latter follows by subtracting $m-1-\delta$ from $M-1-\delta\le\rho$.

Root $R$ at one endpoint of a diameter. The parent $v$ of a deepest leaf has $b$ children, all leaves, and a parent $w$. Indeed $m\ge M+1-\rho>\lambda+1$ excludes a star. We have $1\le b\le\lambda-1$. Delete the $b$ children of $v$ to obtain $P$, a tree of order $f=m-b$ with at most
$$\lambda'=\lambda-b+1$$
leaves, since $v$ becomes a leaf. Minimality gives an embedding $g$ of $P$ in $X$. Write $F=g(P)$, $x=g(v)$ and $u=g(w)$.

For every embedding of $P$ in $X$, the image of $v$ has at most $b-1$ neighbors in $X$ outside the image set, or else $R$ embeds. In particular it sees at least
$$\delta-(b-1)=m-1-d'-b+1=f-d'$$
vertices inside the image set. Thus it misses at most $d'-1$, and in particular at most $d'$, of the other $f-1$ vertices. The same estimate applies to any member of $F$ once we know that it has at most $b-1$ neighbors in $X\setminus F$.

We show this exterior bound for $u$. Otherwise take $b$ distinct neighbors $z_1,\ldots,z_b$ of $u$ in $X\setminus F$. Each can replace $x$ in the embedding of $P$ because $v$ is a leaf of $P$. The preceding estimate on the new image set shows that $z_i$ misses at most $d'$ members of $F\setminus\{x\}$. For each $i$ in turn choose a position $y_i$ in $P$ distinct from $v,w$, of degree at most two, with $g(y_i)$ adjacent to $x$ and every neighbor image of $y_i$ adjacent to $z_i$. Require also that the $y_i$ be distinct and pairwise nonadjacent. At most
$$2+(\lambda'-2)+d'+(2d'+\lambda'-2)+3(b-1)< f$$
positions are excluded. Here $v$ has only neighbor $w$ in $P$, so the absence of a bound for adjacency from $z_i$ to $x$ causes no loss. The neighbor condition costs at most the degree sum of the preimages missed by $z_i$ in $F\setminus\{x\}$. The strict inequality follows from $f\ge M+1-\rho-b$, $M\ge19r$ and $b,\lambda',d'\le r$. Move all $y_i$ simultaneously to $z_i$ and use the freed images for the deleted leaves at $v$. This embeds $R$, a contradiction. Consequently $u$ also misses at most $d'$ other members of $F$.

Include $x,u$ in $E$. Also include $g(y)$ for every $y\in P\setminus\{v,w\}$ whose image sees $u$ and whose neighbors all have images adjacent to $x$. Interchanging $v,y$ in the original embedding gives a valid embedding of $P$ on $F$ with $g(y)$ as the image of $v$. Thus every member of $E$ misses at most $d'$ other members of $F$. To count exclusions from $F$, at most $d'$ images fail adjacency to $u$ outside the two included positions. For the other condition, the preimages of the at most $d'$ members of $F\setminus\{x\}$ missed by $x$ have at most $2d'+\lambda'-2$ neighbors in $P$. Again $v$ has only neighbor $w$, already included. Hence
$$
\begin{aligned}
f-|E|&\le3d'+\lambda'-2,\\
m-|E|&\le b+3d'+\lambda'-2=3d'+\lambda-1,\\
M-|E|&\le(\rho-d')+3d'+\lambda-1\le q.
\end{aligned}
$$

Set $A=\{z\in X: |N_G(z)\cap E|\ge2q\}$. Since $|E|-1-\rho\ge M-q-1-\rho\ge2q$, we have $E\subseteq A$. This proves (1). Section 2 gives $|A|<M$, so $|A\setminus E|\le q$.

Remove $A$ from $X$. Each remaining vertex lost at most $(2q-1)+q=3q-1$ neighbors in this step. Thus the new remaining set, if nonempty, has internal minimum at least
$$M-1-\rho-(3q-1)=M-\rho-3q\ge M/2.$$
Suppose a remaining vertex now has at least $\lceil\lambda/2\rceil$ neighbors among all removed sets. Put the centroid $c$ there. Order its branches by nonincreasing size and send the odd-indexed branches to removed sets, assigning their roots to distinct removed neighbors. This uses at most $\lceil\lambda/2\rceil$ roots since $\deg_D(c)\le\lambda$. The sum $S$ of their sizes lies between $(M-1)/2$ and $3M/4$. Indeed the alternating difference of the odd and even sums lies between zero and the first branch size, by pairing consecutive terms first from the first term and then from the second. The first size is at most $M/2$. Section 2 therefore embeds the odd-indexed branches in the removed sets. The rest, including $c$, has order $M-S\le\lfloor(M+1)/2\rfloor$. It fits greedily in the remaining set starting at the prescribed centroid, since it requires minimum at most $\lfloor(M+1)/2\rfloor-1$, also when $M$ is odd. This contradiction restores the invariant. Each step removes a nonempty set, completing the partition.

## 4. Finding enough connections between parts

Write $h_i=|A_i|=M-s_i$, so $1\le s_i\le q$. Independently in each part choose disjoint paths of length two with endpoints in $E_i$ and middle vertex in $L$. Stop at $s_i$ paths or when no further path can be added. If a part reaches $s_i$, apply the placement lemma to $D$ with those paths. This would complete the tree. Thus each part stops at $j_i<s_i$. These choices are provisional and may share low vertices across different parts.

Let $U_i$ be the vertices of $E_i$ other than the $2j_i$ endpoints. Call an incidence between $u\in U_i$ and an adjacent low vertex $y$ active if $y$ was not used as a middle vertex in part $i$. A low vertex has at most one active incidence from any one part, by maximality. Give each active incidence at $y$ weight $1/d_y$, with $d_y$ the total number of active incidences there. The total weight is at most $|L|$.

For each $i$, form a bipartite graph from $U_i$ to $H\setminus A_i$. Link $u$ to $z$ if they are adjacent in $G$ or some low vertex has active incidences with both. Put
$$a_i=s_i-j_i,\qquad t_i=\left\lceil\frac{\min(\lambda,a_i)}2\right\rceil.$$
We claim that for some $i$ there is a matching of size $t_i$ in this graph.

Suppose otherwise and take a maximal matching in each graph. In part $i$ at most $t_i-1$ vertices on each side are covered. Every uncovered $u\in U_i$ has all its linked vertices on the covered right side. Thus it has at most $t_i-1$ high neighbors outside $A_i$, at most $h_i-1$ inside, and at most $j_i$ inactive low neighbors. Its number of active incidences is at least
$$k-(h_i-1)-(t_i-1)-j_i=\lambda+a_i-t_i+1.$$
For each such incidence, all other active endpoints at its low vertex belong to the covered right side, so $d_y\le t_i$. The weight at $u$ is at least two, since $3t_i\le\lambda+a_i+1$. For this inequality put $m_0=\min(\lambda,a_i)\ge1$ and use $3\lceil m_0/2\rceil\le2m_0+1$.

The number of uncovered vertices in $U_i$ is at least
$$|E_i|-2j_i-t_i+1\ge M-3q-\lambda+1>M/2\ge h_i/2.$$
The total weight therefore exceeds $\sum_i h_i=|H|\ge |L|$, a contradiction.

Fix a successful part and omit its subscript. For each of $t$ matched pairs use the direct edge if present, and otherwise choose a low witness. These witnesses are distinct since each has at most one active incidence in the chosen part. They avoid all $j$ middle vertices originally chosen there. Discard the provisional choices made in other parts.

## 5. Cutting the tree and combining the embeddings

Use the centroid rooting of $D$. Call a vertex suitable if it is different from $c$, clean, and of degree two in $D$. On every path from $c$ to a leaf, mark the third vertex of the first run of three consecutive suitable vertices, if such a run exists. Count repetitions of the same mark only once. The marked vertices are pairwise incomparable in the rooted tree. Their descendant subtrees including the marked roots are disjoint. There are at most $\lambda$ of them since each contains a leaf of $D$, and each has order at most $M/2$.

Together they cover at least $M-8\lambda$ vertices. Indeed there are at most $2\lambda$ unsuitable vertices, counting the root, all nonclean vertices (including every leaf of $D$) and all branching vertices. Deleting these vertices leaves at most $1+2\lambda+\lambda-2\le3\lambda$ paths, since the increase of the number of components per deletion is at most the original degree minus one and the total positive degree excess is at most $\lambda-2$. Each remaining path is directed away from the root. At most its first two vertices can lie outside the marked subtrees.

Take the largest marked subtrees in order until their total size $B$ reaches $a=s-j$. At most $t$ subtrees are needed. If there are fewer than $t$, their total is at least $M-8\lambda\ge a$. Otherwise the largest $t$ have total at least $t(M-8\lambda)/\lambda$. When $a\le\lambda$, use $t\ge a/2$ and $M-8\lambda\ge2\lambda$. When $a>\lambda$, use $t\ge\lambda/2$ and $(M-8\lambda)/2\ge q\ge a$. We have
$$a\le B\le M/2.$$
Indeed if the largest subtree suffices, its order is at most $M/2$. Otherwise each selected subtree has size less than $a$, so $B<2a\le2q\le M/2$.

Assign distinct matched pairs to these subtrees. In the remaining tree $J$, prescribe the parent of each selected root at the left vertex of its pair in $U$. These parents are distinct pairwise nonadjacent leaves of $J$, each with neighbor of degree two in $J$. To see this, the two vertices immediately preceding each selected root are suitable and each has only one child in $D$. They stay in $J$, and no other cut can occur at either of them by incomparability. The number of prescriptions is at most $\min(B,\lambda)$.

For a direct pair place the selected root at the right vertex of the pair. For a pair using a low witness place that root at the witness and its unique child at the right vertex. The marked root is clean. In both cases the high subtrees still to be completed have distinct prescribed roots in the other parts. Their total order is at most $B\le M/2$, so complete them in those parts by the small-forest argument of Section 2.

Finally $J$ has order $n=M-B\ge M/2$. Of the $j$ paths provisionally chosen in the successful part, keep just
$$j'=\max(0,n-|A|)=\max(0,s-B)\le j$$
paths, using $B\ge s-j$. Their endpoints avoid the prescriptions in $U$. Apply the placement lemma to $J$ with these $j'$ paths. Each low middle position is clean in $T$, and all edges to cut-off subtrees are already secured at prescribed high leaves of $J$. All high images in $J$ lie in $A$, and none of its low images is a witness in a used pair. We have an embedding of $D$ with every nonclean position high. Restoring the leaves contradicts the assumption of no copy and proves the theorem.

This leaves the general Loebl–Komlós–Sós conjecture open. The additional condition is equivalently that every high vertex have at least $k-\lfloor k/20\rfloor$ high neighbors, when the largest permitted $r$ is taken.

## Credits, dependencies and reproducibility

[Left to Solve statement](https://lefttosolve.com/p/aist-loebl-komlos-sos-conjecture), formalized by @Rickxscz. The argument uses the elementary nonleaf reduction, related to the [high-core work by Cinna Davis](https://itsdavis.com/solved-conjectures/results/loebl-komlos-sos-high-degree-cores/proof/), and the classical graph-packing switch associated with Sauer and Spencer. See also [Bollobás, Extremal Graph Theory, §4.1](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Bollobas/Bollobas.pdf). The preceding [quadratic bound](LargeCore.md) uses a stronger auxiliary embedding conclusion for a single connected graph. The bridge example there explains why this linear argument uses the median assumption while processing all high vertices. Neither proof requires an Erdős–Sós theorem.

The proofs of the individual steps of Section 4 concerning weights and covered endpoints are available in [Contacts.lean](Contacts.lean), building on the Lean environment using R1 by @Jakeybakeypants and R1.H2 by @PhantasticUniverse. In the notation of Section 4 use the partition $A_i$, available sets $U_i$ and the active relation (false at every high outside the available sets). In LKS.Contacts.find_part_matching the inequality $h_i+j_i+3t_i\le k+2$ follows from $3t_i\le\lambda+a_i+1$, and $h_i+2t_i<2|U_i|+2$ is precisely the uncovered-majority estimate used there. LKS.Contacts.matching_witnesses gives distinct low witnesses. The construction and these substitutions into the formal lemmas remain written arguments. The entire theorem here is a written result only. [verify9.py](verify9.py) checks numerical inequalities at the threshold and builds explicit copies in two families of hosts. Run it with Python 3 and assertions enabled. These examples illustrate the role of low vertices inside one part and across different parts. They do not establish the general estimates.
