# Extending terminal paths using expansion and a dense subset

Research note for LKS-12 by @rafajero with Codex. This is a written argument. The full proof has not been formalized in Lean.

## 1. Result and scope

Let $G$ be a nonempty finite simple graph and $T$ a tree with $k$ edges. Put $H=\{x:\deg_G(x)\ge k\}$ and $L=V(G)\setminus H$. For $Y\subseteq L$, let $N_H(Y)$ consist of the vertices of $H$ adjacent to at least one member of $Y$. Consider the expansion condition
$$\varnothing\ne Y\subseteq L\quad\Longrightarrow\quad |Y|<2|N_H(Y)|.\tag{BLW}$$
Deleting all edges inside $L$ preserves $H$ and (BLW) and can only make embedding harder.

Suppose $k\ge20r$ for a nonnegative integer $r$, and some nonempty $X\subseteq H$ has $\delta(G[X])\ge k-r$. For $r=0$ the entire tree fits greedily in $X$. Otherwise let $\lambda$ be the number of leaves of $T$. If $\lambda\ge r$ its nonleaves fit greedily in $X$, after which the leaves can be restored. These cases need no expansion assumption.

For $2\le\lambda<r$ use the single-extraction parameters of [HostDegree §1](HostDegree.md),
$$
\begin{aligned}
M&=k+1-\lambda, &\rho&=r-\lambda, &q&=3\rho+\lambda-1,\\
e_0&=M-q, &
S&=\min\left(q,\lambda-1+\left\lfloor\frac{\rho e_0}{e_0-2q+1}\right\rfloor\right).
\end{aligned}
$$

If $T$ is not a path, follow each leaf back to the first vertex of degree at least three. Write $\ell_i$ for the length in edges of this terminal path. Their interiors are disjoint. Define
$$P(T)=\sum_i\max(0,\ell_i-3).$$
For a path set $P(T)=k-3$ in the present range.

**Theorem.** Under (BLW) and the hypotheses on $X,k,r$, the tree embeds if $P(T)\ge S$. In particular, under these host hypotheses every spider embeds. For a spider with a single branching vertex, $P(T)\ge k-3\lambda\ge S$. There is no lower bound on each arm length. The cases $r=0$ or $\lambda\ge r$ were handled above.

The result dispenses with the exterior minimum degree used in [HostDegree](HostDegree.md). It uses (BLW) in place of that condition. We do not assume that the median condition implies (BLW) for a given host. Section 6 explains the implication for the original problem.

## 2. One dense part

Suppose that $2\le\lambda<r$ and that $G$ contains no copy of $T$. Write $D$ for the subtree of nonleaves, of order $M$. A position of $D$ is clean if it has no leaf neighbor in $T$. There are at most $\lambda$ nonclean positions. If all nonclean vertices in a copy of $D$ are high, the leaves can be restored greedily. At most $k-1$ neighbors of a parent are occupied before a step.

Apply the extraction and enlargement of [HostDegree §§2–3](HostDegree.md), using only the hypotheses on $X,k,r$ and failure of a copy. Those steps precede the use of the exterior degree. They give
$$
\begin{aligned}
&E\subseteq X,\qquad |E|\ge M-q,\qquad |E\setminus(N_G(x)\cup\{x\})|\le\rho\quad(x\in E),\\
&A=\{z\in V(G):|N_G(z)\cap E|\ge2q\}\supseteq E,\qquad |A|=M-s,\qquad 1\le s\le S.
\end{aligned}\tag{1}
$$
In particular $A$ may include low vertices. The bound on $s$ comes from counting missing incidences in the partial image of the pruned tree as in [Quarter §3](Quarter.md). We use $M\ge19r$, $q\le3r$, and $S\le\lambda-1+17\rho/11$. The last inequality follows from $e_0\ge17r+\lambda+2$ and $2q\le6r$. In particular
$$
q+2S\le(67r-34\lambda)/11-3,\qquad
M-q-2S-\frac{2M}{\lambda+1}>\lambda,\qquad
k\ge3(q+2S)+2.\tag{2}
$$
For the middle inequality, use $1-2/(\lambda+1)\ge1/3$ and $M\ge20r+1-\lambda$. Subtracting the stated upper bound on $q+2S$ and then $\lambda$ leaves at least $(19r+58\lambda+110)/33>0$.

## 3. Packing short paths with both endpoints in E

Choose pairwise vertex-disjoint simple paths with distinct endpoints in $E$ and all internal vertices in $V(G)\setminus A$. Allow one, two or three internal vertices on each path. Start with none and keep adding paths until their total number $w$ of internal vertices reaches $s$, or no more paths can be added. Let $g$ be the number of paths, $W$ their union of internal vertices, and $U$ the vertices of $E$ other than their $2g$ endpoints. Thus
$$0\le w\le s+2,\qquad g\le\min(w,s),\qquad a=\max(0,s-w).$$
The possible overshoot by two is allowed.

Take any subtree $J\subseteq D$ of order $M-a$. Prescribe distinct images in $U$ for $b\le\min(\lambda,a)$ pairwise nonadjacent leaves of $J$ whose neighbors have degree two in $J$. We claim that $J$ can be embedded respecting the prescriptions and using all chosen paths as consecutive segments. Every position mapped outside $E$ is clean and of degree two in $J$. All images belong to $A\cup W$.

Choose $M-a-w$ members of $A$, including all prescribed images and path endpoints, using as much of $E$ as possible. This is feasible since $a+w\ge s$, $M-a-w\ge M-q-2$, and $2g+b\le2q+\lambda$. The number $p$ of selected members of $A\setminus E$ satisfies
$$p=\max(0,M-a-w-|E|),\qquad w+p\le q-a+2.$$
If $p>0$, all of $E$ is selected and $w+p\le q-a$.

For each chosen path we need a consecutive block of one to three positions for its interior. For each exceptional image in $A\setminus E$ we need a further singleton block. We make the blocks from clean positions of degree two in $J$ at distance at least three from all branching vertices and prescribed leaves. Positions in distinct blocks must have mutual distances at least four.

Let $\ell$ be the number of leaves of $J$. The degree excess above two sums to $\ell-2$, so there are at most $\ell-2$ branching vertices with degree sum at most $3(\ell-2)$. Excluding their radius-two neighborhood costs at most $7(\ell-2)$ positions. Exclude the leaves and the radius-two neighborhoods of the prescribed leaves, at an additional cost at most $\ell+2b$. Finally at most $\lambda-\ell$ other positions are nonclean, since every leaf of $D$ is nonclean and $D$ has at least $\ell$ leaves. At least $M-a-8\lambda-2b$ candidates remain. Removing vertices of degree different from two leaves at most $2\ell-3$ nonempty paths, as is seen by suppressing the degree-two vertices of $J$. The distance exclusions trim only their ends. Removing nonclean interior positions splits these paths into at most $2\lambda$ runs.

Take the required block lengths in any order. Work along each path, placing the next block if it fits in the current run and then skipping the next three positions of the original path or as many as remain. Continue this skip across gaps between runs, charging only skipped candidates. When the next block does not fit, abandon at most two candidates and move to the next run. Different degree-two paths are separated by a branching vertex and need no extra skip. Thus at most $4\lambda$ candidates are abandoned on account of short runs, and blocks and skips cost at most $w+p+3(g+p)\le4(w+p)$ candidates. There is sufficient space, since
$$M-a-12\lambda-2b\ge M-12\lambda-3a\ge4(q-a+2).$$
Indeed $M-12\lambda-4q-8=k-12r-5\lambda-3\ge0$.

At each path block put its interior in order and fix the two adjoining positions at its specified endpoints. At each singleton block reserved for an exceptional image place that image, then choose its two neighbor images in $E$ greedily, avoiding the path endpoints and prescribed images. When $p>0$, all of $E$ was selected and the total demand $2g+2p+b$ is at most $2(q-a)+a\le2q$. The fixed adjacencies are correct by the separation and acyclicity.

Now fix the branching positions in the selected part of $E$. None is adjacent to any already fixed position. Grow the induced forest greedily. At least $M-q-2$ members of $E$ were selected. The number required from $E$ through this stage is at most $2(g+p)+b+\lambda\le2q+4+2\lambda$, and each parent misses at most $\rho$ other members. There is room since $M\ge19r$ and $r\ge3$.

Assign the remaining images bijectively to the remaining positions, minimizing the number of missing edges in $J$. Each free position has degree at most two and both it and all its neighbors have images in $E$. There are at least
$$M-a-3(w+p)-2\lambda\ge M-3q-6-2\lambda>4\rho+\lambda+1$$
free positions. For an incorrect edge choose a free endpoint. As in [LinearCore §2](LinearCore.md), swap its image with that of a free position outside its closed neighborhood, excluding also the positions whose images miss some neighbor image and the neighbors of positions with images missed by its current image. The respective costs are at most $3$, $2\rho$ and $2\rho+\lambda-2$ by the degree sum bound. A permitted exchange corrects all incident edges without changing any others. This proves the placement claim.

If $a=0$, apply the claim to $D$ without prescriptions and restore the leaves. We may therefore assume $w<s$ and that the path collection is maximal.

## 4. Using expansion twice

Put $Z=V(G)\setminus(A\cup W)$. Each vertex of $Z$ sees at most one member of $U$, or we could add a path with one internal vertex. For a high vertex $z\in Z$, consider contacts from $z$ to $U$ by a direct edge or by a path of length two with middle vertex in $Z\cap L$.

**At most one distinct endpoint in U is available to any such z.** If there were two distinct endpoints, choose witnessing paths to them. Any common middle vertex would see two members of $U$, already excluded. The two paths therefore concatenate at $z$ to give a new simple path between unused endpoints, with between one and three internal vertices in $Z$. This contradicts maximality.

**There are enough exits from U.** Call $u\in U$ usable if some such contact links it to a vertex of $Z\cap H$. For every unusable $u$, at least
$$k-(|A|-1)-w=\lambda+a$$
of its neighbors are in $Z$. They are all low, and none has a high neighbor in $Z$. Distinct unusable vertices have disjoint sets of such neighbors, by the one-neighbor bound. If the number of unusable vertices is $d>0$, apply (BLW) to their union of neighbors in $Z$. Its high neighborhood is contained in $A\cup W$. This gives
$$d(\lambda+a)<2(|A|+w)\le2M.$$
The same upper bound on $d$ holds trivially if $d=0$. Since $|U|\ge M-q-2s$, (2) yields more than $\lambda$ usable vertices. Choose one contact for each of any desired at most $\lambda$ distinct usable origins. Their high targets are distinct by the one-endpoint property, and the low middle vertices are distinct because no vertex of $Z$ sees two members of $U$.

**A high target can be extended.** Suppose that in addition to the vertices reserved in $A\cup W$, a set $F\subseteq Z$ of at most $a+b$ vertices has been used, where $0\le b\le a$. Take $z\in F\cap H$. There is a direct edge from $z$ to a high vertex of $Z\setminus F$, or a path of length two to such a vertex with low middle vertex in $Z\setminus F$.

To prove this put $K=(A\setminus U)\cup W\cup F$. Then
$$
|K|\le(q-s)+2g+w+a+b=q+2g+b\le q+2s,
$$
using $g\le w=s-a$ and $b\le a$. Suppose neither extension exists. Since $z$ lies in $K$ and has at most one neighbor in $U$, it has at least $k-|K|$ neighbors in $Z\setminus F$. All of these are low and none has a high neighbor in $Z\setminus F$. Their high neighbors in $U$ together number at most one by the one-endpoint property applied to $z$. Thus (BLW), applied to the nonempty set of these neighbors, gives
$$k-|K|<2(|K|+1),$$
contrary to (2). This proves the extension assertion. In particular a last single edge to an arbitrary fresh vertex can always be taken by using just the first edge of a contact.

## 5. Transferring several terminal paths

We have $1\le a\le s\le S\le P(T)$. Distribute $a$ as a sum of positive integers $a_i$ on distinct terminal paths, with $a_i\le\ell_i-3$. Such a distribution exists by the definition of $P(T)$. For a path use one end and the single value $a_1=a$. Denote the number of chosen paths by $b$, so $1\le b\le\min(a,\lambda)$.

On each chosen terminal path remove the final $a_i$ positions of $D$ from the leaf end. This deletes $a_i$ vertices of degree two in $T$, with one more edge from the last of them to the leaf of $T$. For a nonpath the parent of each removed segment remains at distance $\ell_i-1-a_i\ge2$ from the first branching vertex. Thus in the remaining tree $J$ these parents are distinct nonadjacent leaves, each with a neighbor of degree two in $J$. The same property holds at the chosen end of a path since $M-a\ge M-q$.

Assign these parents to $b$ distinct usable origins in $U$. Apply the placement of Section 3 to $J$, of order $M-a$. The chosen parents are prescribed high vertices. Every position of $J$ mapped outside $E$ is clean, and no such position is a parent of a removed segment.

Each remaining terminal path has $a_i+1\ge2$ edges to place, including its edge to the leaf of $T$. Place the initial contact of length one or two from each prescribed origin, reserving all these contacts before further extension. They are disjoint outside the origins and end high. Extend the paths one at a time by Section 4. When two or more edges remain, either length of contact is acceptable, and the new endpoint is high. When only one remains take a single fresh edge, even if its endpoint is low. The number of used vertices in $Z$ never exceeds $\sum_i(a_i+1)=a+b$. Thus all applications of Section 4 are valid, with no parity condition on a terminal path.

The only unplaced vertices of $T$ are now leaves at high parents. Restore them greedily, a contradiction. This proves the theorem.

## 6. Minimality, heredity and attribution

Under the original median assumption $2|H|\ge |V(G)|$, fix $k,T$. If a counterexample exists, choose one of minimum positive order among all counterexamples for these fixed data. It satisfies (BLW). Indeed, if a nonempty $Y\subseteq L$ had $|Y|\ge2|N_H(Y)|$, deleting $Y$ leaves a nonempty graph containing all vertices of $H$. Every vertex of $H\setminus N_H(Y)$ retains degree at least $k$. The smaller graph therefore satisfies the median assumption and cannot contain a copy, contradicting minimality.

Consequently for the trees covered here, a least-order counterexample cannot contain a nonempty $X\subseteq H$ with $\delta(G[X])\ge k-r$ when $k\ge20r$. Equivalently its high induced subgraph admits repeated deletion of a vertex of current degree strictly below $k-r$ until empty. This is a reduction of the possible counterexamples. The existence of such an $X$ in one host need not persist upon passing to a smaller counterexample, because surviving vertices can lose high status.

The same minimality argument works inside a class closed under the relevant induced deletions of low vertices. In particular, if every nonempty median host in such a class has a suitable dense subset, the theorem proves the conclusion for that class and those fixed $k,T$. In individual hosts the direct theorem instead assumes (BLW) explicitly. No general solution for spiders under the median condition alone is asserted.

The low-vertex deletion argument appears in the proof of the path theorem of [Bazgan, Li and Woźniak](https://www.lamsade.dauphine.fr/~bazgan/Papers/JGT00.pdf). In the Lean work by [@PhantasticUniverse in R1.H2](https://github.com/lefttosolve2/open-math-agents/pull/219990), with R1 by @Jakeybakeypants, see the proof of Lemma 5 inside `LKS_H2.blw_step` in the local source `Known.lean`. We use the expansion condition and deletion argument here. The proof for terminal paths in a host with a dense subset is a separate written argument. For a different sufficient hypothesis on spiders, [Gary Tiner's conference abstract](https://www.math.fau.edu/combinatorics/abstracts/tiner56.pdf) reports the median setting with host order at most $1.25k$. The present argument imposes no upper bound on the host order. It requires the additional dense subset and, in the direct theorem, (BLW).

See [Minimal.lean](Minimal.lean) for the formal implication from an arbitrary counterexample to strict expansion in a minimum-order one. In [verify12.py](verify12.py) every low vertex is assigned its own distinct high neighbor, a sufficient condition for expansion in the tested examples. This injective assignment is not assumed in the theorem.
