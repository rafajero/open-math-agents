# Two improved bounds on the internal deficit

Research note for LKS-13 by @rafajero with Codex. Written proofs of special cases of Loebl–Komlós–Sós. These arguments are not fully formalized in Lean.

Let $G$ be a nonempty finite simple graph, let $k,r$ be nonnegative integers, and write $H=\{x:\deg_G(x)\ge k\}$ and $L=V(G)\setminus H$. Let $T$ be any tree with $k$ edges. We seek an injective edge-preserving map into $G$.

**Theorem 1.** If $|H|\ge |L|$, $\delta(G[H])\ge k-r$, and $k\ge16r$, then $T$ embeds in $G$. In particular it suffices that the median hypothesis hold and each high vertex have at least $\lceil15k/16\rceil$ high neighbors.

**Theorem 2.** Suppose some nonempty $X\subseteq H$ has $\delta(G[X])\ge k-r$. If $k\ge13r$ and $\delta(G)\ge8r$, then $T$ embeds in $G$. This alternative has no lower bound on $|X|/|V(G)|$ and needs no median hypothesis.

Theorem 1 strengthens [LinearCore](LinearCore.md). We keep track of the maximum degree of the nonleaf tree in two places. A large degree reduces the number of possible branching vertices, while a small degree reduces the number of neighbors needed to send branches to previously removed parts. We also remove some extra high vertices with each part and reserve paths through them. Theorem 2 revisits the numerical estimates of [HostDegree](HostDegree.md) separately.

## 1. Parameters for Theorem 1

A tree of order at most $d+1$ fits greedily in any nonempty graph of minimum degree at least $d$, with a prescribed root image if desired. For $r=0$ this proves both statements, including $k=0$. Otherwise $k\ge13$. Write $\lambda$ for the number of leaves of $T$ and $D$ for the subtree of nonleaves, of order $M=k+1-\lambda$. A vertex of $D$ is clean if it has no leaf neighbor in $T$. At most $\lambda$ vertices are nonclean. An embedding of $D$ with every nonclean position high suffices, since a parent of an unplaced leaf has at most $k-1$ occupied neighbors at each step. When $\lambda\ge r$, grow $D$ greedily in the given high set. From now on $2\le\lambda<r$.

To prove Theorem 1, assume $k\ge16r$ and suppose no embedding exists. Root $D$ at a centroid, so every branch there has order at most $M/2$. One can find such a vertex by moving to the component of size greater than $M/2$ after deletion of the current vertex, whenever such a component exists. Its size strictly decreases.

Write $\Delta$ for the maximum degree of $D$. Every subtree of $T$ of order at least two has at most $\lambda$ leaves, by pruning outside leaves. The sum of positive degree excesses above two in a tree with $\ell$ leaves is $\ell-2$. Thus $2\le\Delta\le\lambda$. The number of branching vertices (degree at least three) in $D$ is at most $\lambda+1-\Delta$. For $\Delta\ge3$ one such vertex already uses $\Delta-2$ units of excess, and the case $\Delta=2$ is immediate. This same count bounds the number of branching vertices in any subtree of $D$.

Use the parameters
$$
\begin{aligned}
\rho&=r-\lambda+\lceil\Delta/2\rceil, & q&=3\rho+\lambda-4, & e_0&=M-q,\\
S&=\min\left(q,\Delta-1+\left\lfloor\frac{(\rho-1)e_0}{e_0-2q+1}\right\rfloor\right),
& C&=2\max(S,\lambda).
\end{aligned}
$$
Here $\rho$ includes one unit of slack for the residual degree. The numerical checks follow by substitution.
$$
\begin{aligned}
M&\ge16r+1-\lambda,\qquad
2\le\rho\le r-\lambda/2+1/2,\\
\lambda+2&\le q\le3r-2\lambda+3\Delta/2-5/2\le3r-\lambda/2-5/2.
\end{aligned}
$$
In particular $M\ge4(q+\rho)$ and $e_0\ge 3q$. For the estimate on $S$ we use $e_0\ge4q$, which follows from $M-5q\ge r+3\lambda/2+27/2>0$. Hence $e_0/(e_0-2q+1)\le2$ and
$$S\le\Delta-1+2(\rho-1)\le2r-2,\qquad C\le\min(2q,4r).$$
We record the inequalities used below.
$$
\begin{aligned}
M&\ge2(\rho+q+C), & M&\ge4q+8\lambda-5\Delta+1,\\
M&>2(2q+2\lambda+\rho), & M&>2q+4S,\\
M-3q-2\lambda&>4\rho+\lambda+1, & M/2-2\lambda&>4\rho+\lambda+1,\\
M-8\lambda&\ge 2\max(\lambda,S).
\end{aligned}\tag{1}
$$
For the first inequality the right side is at most $16r-2\lambda-4$. For the spacing inequality the difference is at least $4r-\lambda-\Delta+10$ by the bound on $q$ retaining $\Delta$. For the next two the right sides are at most $14r+\lambda-9$ and $14r-\lambda-5$ respectively. For the two strict inequalities on the third line, subtracting the right sides leaves at least $3r-\lambda/2+11/2$ and $4r-3\lambda/2-5/2$ respectively. The last line follows from $M-8\lambda\ge16r+1-9\lambda$.

## 2. Placement inside the original part

Suppose $E\subseteq A\subseteq H$ satisfy
$$
|E|\ge M-q,\qquad |E\setminus(N_G(z)\cup\{z\})|\le\rho\quad(z\in E),\qquad
|N_G(z)\cap E|\ge2q\quad(z\in A).\tag{2}
$$

Let $J\subseteq D$ be a subtree of order $n_J=M-B\ge M/2$. Prescribe distinct images in $E$ at $b_0\le\min(B,\lambda)$ pairwise nonadjacent leaves of $J$, each with a neighbor of degree two in $J$. Suppose we have
$$j=\max(0,n_J-|A|)$$
vertex-disjoint paths of two edges, each with endpoints in $E$ avoiding the prescriptions and middle vertex anywhere outside $A$. The middles may be high or low. Then $J$ embeds using those paths at clean middle positions of degree two in $J$, respecting the prescriptions, with all other images in $A$.

Choose $n_J-j$ high images in $A$ including the prescriptions and the path endpoints, maximizing the number from $E$. The number $p$ from $A\setminus E$ then satisfies
$$j+p=\max(0,n_J-|E|)\le\max(0,q-B).$$
This selection is possible since $\min(n_J,|E|)\ge M/2>2q+\lambda$ by (1). If $p>0$ all of $E$ is used.

We seek $j+p$ clean degree-two positions in $J$, mutually at distance at least four and at distance at least three from branching vertices and prescribed leaves. If $j+p=0$ no selection is needed. Otherwise $B<q$. Write $b$ for the number of branching vertices of $J$ and $\ell$ for its number of leaves. The branching vertices have degree sum $2b+\ell-2$. Their radius-two neighborhood has size at most
$$b+2(2b+\ell-2)\le 7\lambda-5\Delta+1,$$
because any first-layer vertex outside the branching set has degree at most two and $b\le\lambda+1-\Delta$. Exclude also the $\ell$ leaves and at most $2b_0$ more positions within distance two of prescribed leaves. There are at most $\lambda-\ell$ additional nonclean positions, since every leaf of $D$ is nonclean, $D$ has at least $\ell$ leaves, and none has degree two in $J$. Thus at least
$$M-B-8\lambda+5\Delta-1-2b_0\ge4(q-B)$$
candidates remain by (1) and $b_0\le B$. Removing the vertices of degree different from two leaves paths. On each, use the first candidate and then every fourth candidate in order. Between different paths there is a branching vertex, giving the required spacing.

Use $j$ chosen positions as path middles and put their supplied endpoints at the two neighbors of each. Put the $p$ exceptional images from $A\setminus E$ at the remaining chosen positions. For $p>0$, assign their neighbors greedily to adjacent vertices of $E$, avoiding all occupied images. There are at least $2q$ choices before exclusions and the demand including all endpoints and prescriptions is at most $2(p+j)+b_0\le2(q-B)+B\le2q$. The fixed edges are correct by spacing and acyclicity. No branching position is adjacent to a fixed one, by the distance exclusions and the assumption on the prescribed leaves.

Now fix the branching positions as a forest inside the selected part of $E$. At most $2q+2\lambda$ members of $E$ are required through this stage, at least $M/2$ were selected, and a parent image misses at most $\rho$ other members. Thus (1) suffices. Fill the free positions with the remaining images, minimizing the number of incorrect edges. Every free position has degree at most two, and it and all its neighbors have images in $E$. The number of free positions is at least
$$n_J-3\max(0,q-B)-2\lambda\ge\min(M-3q-2\lambda,M/2-2\lambda)>4\rho+\lambda+1.$$
If an edge is incorrect, take a free endpoint and swap its image with that of a free position outside its closed neighborhood. As in [LinearCore §2](LinearCore.md), exclude at most three positions in the closed neighborhood, at most $2\rho$ choices missing a neighbor image, and the neighbors of positions whose images are missed by the current image. The last cost is at most $2\rho+\lambda-2$ by the degree sum bound. A permitted swap corrects all incident edges without changing any others, a contradiction. This proves the placement assertion.

Under our no-copy assumption $|A|<M$ by applying the assertion to $D$ if $|A|\ge M$.

## 3. Extraction, enlargement and the residual degree

Start with $X=H$ and repeatedly remove parts. The invariant is that every remaining vertex has fewer than $\lceil\Delta/2\rceil$ neighbors in $H\setminus X$. When $X$ is nonempty its internal minimum $\delta_X$ satisfies
$$\delta_X\ge k-r-\lceil\Delta/2\rceil+1=M-\rho\ge M-1-\rho.$$

Take a smallest subtree $R$ of $D$ that does not embed in $X$. Write $m=|R|$ and $d'=m-1-\delta_X$. Then $1\le d'\le\rho$ by greedy growth and $M-m\le\rho-d'$. Root $R$ at an endpoint of a diameter. A deepest leaf has a parent $v$ with $b$ children, all leaves, and $v$ has a parent $u$ since $m\ge M+1-\rho>\lambda+1$. Here $b\le\Delta-1$. Removing those children gives a tree $P$ of order $f=m-b$ with at most $\lambda'=\lambda-b+1$ leaves and an embedding in $X$ with image $F$.

We use the single extraction of [LinearCore §3](LinearCore.md), retaining the sharper missed-neighbor count of [Parent.lean](Parent.lean), L165. In every embedding of $P$ into $X$, the image of $v$ has at most $b-1$ neighbors outside the image set in $X$. Thus it sees at least $\delta_X-(b-1)=f-d'$ vertices inside. Among the other $f-1$ members, at most $d'-1$ are missed.

For completeness, the image of $u$ also has at most $b-1$ exterior neighbors. Otherwise choose $b$ such neighbors. Each could replace the image of $v$ and hence misses at most $d'-1$ members of $F$ other than that image. Assign distinct, pairwise nonadjacent positions of degree at most two in $P$ to these replacements, avoiding $u,v$, requiring each old image to see the image of $v$ and all its neighbor images to see the replacement. At a step at most
$$2+(\lambda'-2)+(d'-1)+(2(d'-1)+\lambda'-2)+3(b-1)<f$$
positions are excluded. The degree sum bound in $P$ gives the fourth term, and $v$ has only neighbor $u$ in $P$. The strict inequality follows from $f\ge M+1-\rho-b$ and $M\ge15r$ with $\rho,b,\lambda'\le r$. Simultaneously moving the chosen independent positions would free $b$ images for the removed children, a contradiction.

Include the images of $v,u$ and all images obtainable at $v$ by a swap with a nonadjacent position in $P$ in a set $E\subseteq F$. Each member misses at most $d'-1$ other members of $F$. Excluding from the swap test the two already included positions, at most $d'-1$ images miss the image of $u$, and at most $2(d'-1)+\lambda'-2$ positions have a neighbor whose image is missed by the image of $v$. Thus
$$
M-|E|\le(\rho-d')+b+3(d'-1)+\lambda'-2\le3\rho+\lambda-4=q.
$$

First set $A=\{z\in X:|N_G(z)\cap E|\ge2q\}$. Then $E\subseteq A$ by $M-q-1-\rho\ge2q$, so (2) holds. Write $|A|=M-s$ with $1\le s\le q$. Put $e=|E|$. Each vertex of $F\setminus A$ misses at least $e-2q+1$ members of $E$. In the opposite direction each member of $E$ misses at most $d'-1$ members of $F\setminus A$ since it is itself in $A$. The incidence count of [Quarter §3](Quarter.md) therefore gives
$$
s\le\rho-d'+b+\frac{(d'-1)e}{e-2q+1}
\le\Delta-1+\frac{(\rho-1)e_0}{e_0-2q+1}.
$$
Here $e/(e-2q+1)$ decreases with $e$ and is at least one. Hence $s\le S$.

**Enlarge the part.** Put $P^*=\{z\in X:|N_G(z)\cap E|\ge C\}$, where $C=2\max(S,\lambda)\le2q$. Then $P^*=A\cup R^*$ disjointly, with $R^*=P^*\setminus A$. If $|R^*|\ge s$, choose $s$ of these extra vertices and use each as the middle of a path through two distinct unused neighbors in $E$. This is possible greedily since $C\ge2s$. Section 2 applied to $D$ now finishes, a contradiction. Thus $x=|R^*|<s$. Reserve one such path for every extra vertex, all vertex-disjoint. These reservations will be used only if this part is chosen for the main embedding. We have
$$|P^*|=M-s+x<M,\qquad |P^*\setminus E|\le q,$$
and every member of $P^*$ has at least $C$ neighbors in $E$.

**Small forests in enlarged parts.** Suppose that the roots of disjoint subtrees of $D$ have distinct prescribed images in the enlarged parts constructed so far. Assume that each root has a parent outside its subtree in $D$, that the number of roots $t$ is at most $\lceil\lambda/2\rceil$, and that the total order is at most $3M/4$. Put the rest of each subtree in the $E$ corresponding to its assigned part. First place all children of the roots, avoiding all prescribed images. The roots together have at most $2t+\lambda-2$ incident edges counted with multiplicity, and at least $t$ incidences go to external parents. Thus the number of roots and their children is at most $2t+\lambda-2\le2\lambda\le C$. Continue greedily, since every member of $E$ sees at least $M-q-1-\rho\ge3M/4-1$ others there. No reservations in these parts are needed for this use.

**Restoring the invariant.** Remove $P^*$ from $X$. A remaining vertex loses at most $C-1+q$ neighbors, so the new minimum, if the remainder is nonempty, is at least $M-\rho-C-q\ge M/2$. If a remaining vertex sees at least $\lceil\Delta/2\rceil$ previously removed vertices in total, put the centroid there. Sort the branches at the centroid by nonincreasing size. The odd-indexed branches have at most $\lceil\Delta/2\rceil$ roots and total order between $(M-1)/2$ and $3M/4$. Indeed the difference of the odd and even sums is between zero and the largest size, by pairing adjacent terms from the first and then from the second. Prescribe their roots at distinct removed neighbors and complete them in the removed parts by the small-forest argument. The rest including the centroid has order at most $\lfloor(M+1)/2\rfloor$ and grows greedily in the new remainder. This contradiction restores the invariant. Repeated extraction partitions $H$ into the enlarged parts.

## 4. The matching and the final placement

Index the enlarged parts by $i$, writing $P_i^*=A_i\cup R_i^*$ with the corresponding $s_i,x_i,E_i$. In each part start with the $x_i$ reserved paths through extra vertices. Add disjoint paths with endpoints in $E_i$ and middle vertex in $L$ until there are $s_i$ paths altogether or none can be added. These choices are provisional across different parts. Reaching $s_i$ gives a copy by Section 2, since every middle is outside $A_i$. Let $j_i$ count just the added paths through low vertices. Set
$$a_i=s_i-x_i-j_i\ge1,\qquad t_i=\left\lceil\frac{\min(\lambda,a_i)}{2}\right\rceil.$$
Let $U_i$ be the vertices of $E_i$ other than all the $2(x_i+j_i)$ endpoints. An incidence from $u\in U_i$ to $y\in L$ is active if they are adjacent and $y$ was not used as a low middle vertex in part $i$. Maximality gives at most one active incidence at $y$ from each part.

Form the bipartite graph between $U_i$ and $H\setminus P_i^*$ with a link for a direct edge or a low vertex with active incidences to both endpoints. Some part has a matching of size $t_i$. To see this, suppose otherwise and take a maximal matching in each. At most $t_i-1$ vertices on either side are covered. Every uncovered $u\in U_i$ has at most $t_i-1$ direct external high neighbors, at most $|P_i^*|-1$ internal neighbors, and at most $j_i$ inactive low neighbors. Its active incidences therefore number at least
$$k-(|P_i^*|-1)-(t_i-1)-j_i=\lambda+a_i-t_i+1\ge2t_i.$$
The last inequality uses $3\lceil m/2\rceil\le2m+1$ for positive $m=\min(\lambda,a_i)$. Every low vertex on such an incidence has at most $t_i$ active incidences in total, since the other active endpoints are covered on the right. Give each active incidence weight the reciprocal of the total active multiplicity of its low endpoint. Each uncovered vertex has weight at least two. Their count in part $i$ is at least
$$
M-q-2s_i+2a_i-t_i+1>M/2\ge |P_i^*|/2
$$
by (1) and $t_i\le a_i$. Thus total weight exceeds $|H|$, whereas summing at low vertices gives at most $|L|$. This proves the matching assertion, also covered by the abstract lemmas in [Contacts.lean](Contacts.lean).

Choose a successful part and drop subscripts. Use a direct edge whenever present and otherwise choose a witnessing low vertex for each pair. These witnesses are distinct since each has at most one active incidence from this part. They avoid all its chosen low middle vertices. Discard all reservations and provisional paths in the other parts.

As in [LinearCore §5](LinearCore.md), mark the third vertex of the first run of three consecutive clean, nonroot vertices of degree two on each centroid-to-leaf path of $D$, when such a run exists. The distinct marked descendant subtrees are disjoint, have order at most $M/2$ each, and number at most $\lambda$. Their total order is at least $M-8\lambda$. Indeed, removing the at most $2\lambda$ unsuitable vertices leaves at most $3\lambda$ paths by the degree sum bound, and at most the first two vertices of each are outside the marked subtrees.

Choose the largest marked subtrees in order until their total $B$ reaches $a$. At most $t$ are needed. If fewer exist the whole sum suffices. Otherwise the largest $t$ have sum at least $t(M-8\lambda)/\lambda$, which is at least $a$ by (1) and $a\le S$. Also $B\le M/2$, since either the largest alone suffices or $B<2a\le2S\le M/2$.

Assign distinct matched pairs to these selected subtrees. In the remaining tree $J$ prescribe the parent of each selected root at the left endpoint in $U$. They are distinct nonadjacent leaves with degree-two neighbors in $J$, since the two positions preceding each marked root had one child apiece. The number of prescriptions is at most $\min(B,\lambda)$. On a direct pair put the marked root at the right endpoint. Otherwise put it at the witnessing low vertex and its unique child at the right endpoint. These low positions are clean. Complete the resulting high subtrees in the other enlarged parts by the small-forest argument. Their roots all have outside parents, their number is at most $t\le\lceil\lambda/2\rceil$, and their total order is at most $B$.

Finally apply Section 2 to the **original** part $A$ and $J$ of order $M-B$. The required number of paths is
$$\max(0,s-B)\le s-a=x+j.$$
Take that many of the reserved and added paths. Their middles lie outside $A$ and their endpoints avoid the prescriptions. Every extra high middle belongs to the chosen enlarged part, so it is disjoint from the subtrees embedded elsewhere. Low middles avoid the witnesses. All edges across the cuts are supplied by the pairs. This embeds $D$ with all nonclean positions high. Restoring the leaves proves Theorem 1.

## 5. A separate improvement of the host-minimum criterion

For Theorem 2 we use the single extraction and branch transfer of [HostDegree §§2–4](HostDegree.md). We spell out why its numerical hypotheses can be weakened. Now $k\ge13r$, $2\le\lambda<r$, and $M\ge12r$. Set
$$
\rho_0=r-\lambda,\quad q_0=3\rho_0+\lambda-1,\quad e_0'=M-q_0,\quad
S_0=\min\left(q_0,\lambda-1+\left\lfloor\frac{\rho_0 e_0'}{e_0'-2q_0+1}\right\rfloor\right).
$$
No previous parts have been removed. The original minimum inside $X$ gives $M-1-\rho_0$. The extraction of Section 3 through the construction of $E$ applies, now retaining the looser bound $|E|\ge M-q_0$. Indeed $f\ge M+1-\rho_0-b$ exceeds the exclusion cost there, using $M\ge12r$, $\rho_0,b,\lambda'\le r$. Enlarge once in **all of** $V(G)$ to $A=\{z:|N_G(z)\cap E|\ge2q_0\}$. The bound $M-4q_0-\lambda-\rho_0\ge7\lambda+5$ in particular ensures $E\subseteq A$.

Use the placement lemma of HostDegree §3 with one protected position, $0\le B\le2q_0$, and no prescribed image. That lemma maps all exceptional images to clean positions and ensures that the protected position maps to $E$. The estimates needed are
$$
\begin{aligned}
M-8\lambda-1-4q_0&\ge r-\lambda+4,\\
M-4q_0-\lambda-\rho_0&\ge7\lambda+5,\\
M-3q_0-2\lambda-4\rho_0-1&\ge7\lambda+3.
\end{aligned}
$$
The first ensures spacing after excluding the protected position. The second ensures at least $M-2q_0>2q_0+\lambda+\rho_0$ selected members of $E$, enough for the endpoints and the branching forest. The third ensures more than $4\rho_0+\lambda+1$ free positions for the swaps. These inequalities follow by direct substitution and do not use $k\ge20r$.

As in HostDegree, under failure $s=M-|A|$ satisfies $1\le s\le S_0$. This follows from the placement at $B=0$ and the missing-incidence count of Section 3, allowing $b\le\lambda-1$ and $d'$ misses instead of $d'-1$. Here $e_0'\ge10r+\lambda+2$ and $2q_0\le6r$, so $e_0'/(e_0'-2q_0+1)\le5/2$. Hence
$$q_0+2S_0+\lambda-2\le 8\rho_0+4\lambda-5=8r-4\lambda-5.$$

For clarity, take up to $s$ disjoint paths with endpoints in $E$ and middles outside $A$. If there are $s$, the placement with $B=0$ finishes. Otherwise let $j<s$ be the number in a maximal choice. Delete $A$ and all $j$ middles to form $Z$. Each remaining vertex saw at most $2j+1$ members of $E$ by maximality, so it retains degree at least
$$\delta(G)-q_0+s-3j-1\ge2(s-j)+\lambda-2.$$
Each member of $E$ has at least $\lambda+s-j$ neighbors in $Z$.

Root $D$ arbitrarily. Choose a deepest vertex whose descendant subtree has at least $s-j+1$ positions. At this vertex take child subtrees until their total order $B$ first reaches $s-j$. Thus $B\le2(s-j)-1$. Embed the remainder protecting this vertex, using $\max(0,s-B)\le j$ paths. Its image lies in $E$. Add the original leaves to the removed branches, obtaining total order at most $2(s-j)-1+\lambda$. Put all roots first at distinct neighbors in $Z$ of the protected image. The internal minimum just shown allows greedy completion of all these branches in $Z$. Restore any remaining leaves from high parents. This proves Theorem 2.

Both theorems retain additional host hypotheses. Neither settles the general median conjecture.

[Quarter16.md](Quarter16.md) extends Theorem 1 to a designated set occupying strictly more than one quarter of the vertices. [verify13.py](verify13.py) checks the numerical inequalities. The proof is written and credits the same sources as [LinearCore](LinearCore.md). The finite checks do not certify the general proof.
