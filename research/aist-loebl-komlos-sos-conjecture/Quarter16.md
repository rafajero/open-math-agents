# A quarter of the host with internal degree at least 15k/16

Research note by @rafajero with Codex, LKS-13. Written proof. This note uses [Sixteen.md](Sixteen.md) and the marked subtrees and private-neighbor argument of [Quarter.md](Quarter.md). The combined theorem is not formalized in Lean.

**Theorem.** In a nonempty finite simple graph $G$ of order $n$, let $X$ consist of vertices of total degree at least $k$ (other such vertices may be outside $X$). If
$$4|X|>n,\quad \delta(G[X])\ge k-r,\quad k\ge16r$$
for nonnegative integers $k,r$, then every tree $T$ with $k$ edges embeds. Taking $r=\lfloor k/16\rfloor$ gives the bound in the title with the usual integer rounding. The strict fraction is best possible without additional assumptions. For $k\ge48$, a clique of order $k-2$ with three private leaves per vertex meets the other hypotheses with $r=3$ and $4|X|=n$, but does not contain a path of $k$ edges. Its $k-1$ internal positions would all require distinct clique vertices.

## The partition

Use the notation of Sixteen. The cases $r=0$ and $\lambda\ge r$, where $\lambda$ is the number of leaves, are greedy. Under failure suppose $2\le\lambda<r$, write $Y=V(G)\setminus X$, and use $X$ as the designated high set. The partition proof preceding the weight count in Sixteen only uses the minimum inside $X$ and the total degrees on $X$. In particular it does not need an upper degree bound on $Y$ or a lower bound on the fraction of high vertices. Write the resulting parts as
$$P=A\cup B,\quad E\subseteq A,\quad |A|=M-s,\quad |B|=b<s\le S.$$
Here $B$ denotes the extra vertices, $M=k+1-\lambda$ is the order of the nonleaf tree $D$, and $E$ has size at least $M-q$. Every vertex of $A$ sees at least $2q$ vertices of $E$, every extra sees at least $C=2\max(S,\lambda)$ of them, and $C\le2q$. Each extra has a reserved two-edge path through it with endpoints in $E$, disjoint from the paths of the other extras in that part. The constants of Sixteen satisfy
$$q\le3r-\lambda/2-5/2,\quad S\le2r-2,\quad M\ge16r+1-\lambda.$$

## Five or more leaves

Start with the $b$ reserved paths. Complete the selection greedily with paths through $Y$, aiming for $s$ in total. As in Sixteen no part reaches $s$. Use $j$ for the total selected in the part including its extras, $a=s-j$, and $U$ for $E$ minus the $2j$ endpoints. A vertex $y\in Y$ adjacent to $u\in U$ gives an active incidence unless it is already a middle vertex in this part. It has at most one active incidence in each part. Link $U$ to $X\setminus P$ by edges or shared active neighbors in $Y$. Put
$$t=\left\lceil\frac{\lambda a}{M-8\lambda}\right\rceil\le\min(\lambda,a).$$
Indeed $M-8\lambda\ge7r$ and $a\le S\le2r$. In particular $t\le\lceil\lambda/2\rceil$, as needed for the small-forest step. A matching of size $t$ suffices. The marked descendant subtrees from Quarter §2 cover at least $M-8\lambda$ positions and number at most $\lambda$. The largest $t$ therefore cover at least $a$, using all if there are fewer. Stop upon first reaching $a$. As in Quarter §4 their total is at most $M/2$ since each has at most that many vertices and $2a\le M/2$. The small-forest and placement arguments of Sixteen now work unchanged. In particular, if the removed order is $D_0$, at most $\max(0,s-D_0)\le j$ paths are needed. Any discarded extras are simply left unused. All link targets belong to other parts and the witnesses in $Y$ avoid this part's selected paths.

Thus a maximal matching in each part covers at most $t-1$ vertices on either side. An uncovered $u$ has at most $|P|-1$ neighbors in the part, $t-1$ neighbors in $X$ outside it and $j-b$ inactive neighbors in $Y$. Its active degree is at least $\lambda+a-t+1$. The active multiplicity at every neighbor counted there is at most $t$ by maximality on the right. Giving an incidence weight equal to the reciprocal of that multiplicity, the weight at $u$ is at least six. For $t=1$ this follows from $\lambda\ge5$ and $a\ge1$. For $t\ge2$ we have
$$a>(7+17/\lambda)(t-1),\qquad
\lambda+a-t+1>\lambda+(6+17/\lambda)(t-1)\ge6t.$$
The first bound uses $r\ge\lambda+1$.

The number of uncovered origins is at least $M-q-2s+2a-t+1$. This exceeds $M/2\ge |P|/2$ by $M>2q+4S$ and $t\le a$. Summing gives weight greater than $3|X|$, impossible since each vertex of $Y$ supplies at most one unit and $|Y|<3|X|$.

## Two to four leaves

For $\lambda=2,3,4$ respectively, the bounds on $\Delta$ give $q\le3r-5,3r-4,3r-6$ and $\rho\le r-1,r-1,r-2$. Substitution gives
$$M-8\lambda>\lambda(q+\rho-1),\qquad M-11\lambda+20\ge4q.$$
For the first inequality the three margins at $k=16r$ are at least $8r-3,4r-8,1$. For the second they are at least $4r+17,4r+1,4r-3$.

The largest marked subtree of $D$ now has order between $q+\rho$ and $M/2$. Both it and its complement have order at most $M-q-\rho$. Either side can be embedded with an arbitrary prescribed root in one part $P$, placing the root's children first in $E$ and growing greedily there. Every vertex of $P$ sees at least $C\ge2\lambda$ vertices of $E$, whose internal minimum is at least $M-q-\rho-1$. Thus, as in Quarter §5, any edge between two different parts gives an embedding. So does any member of $Y$ meeting two parts, since it can host the clean marked root with its parent and only child in different parts. Under failure the sets $Y_P$ of outside neighbors of the respective parts are therefore disjoint subsets of $Y$.

### Arbitrary endpoints in the enlarged part

Put $s'=M-|P|=s-b$. We show that $s'$ vertex-disjoint two-edge paths with endpoints anywhere in $P$ and middles in $Y_P$ would suffice. Use all of $P$. Of the supplied endpoints let $x$ lie outside $E$, and put $p=|P\setminus E|-x$, so $s'+p+x=M-|E|\le q$. We need $s'$ clean degree-two centers to hold the paths, and $p$ more for the remaining exceptional vertices in $P\setminus E$.

Use the candidates in Quarter §5, excluding vertices within distance three of a branching vertex, leaves of $D$ and all nonclean positions. The radius-three neighborhoods cost at most $10(\ell-2)$ positions if $D$ has $\ell$ leaves. Each leaf of $D$ is nonclean. Thus at least $M-11\lambda+20\ge4q$ candidates remain. Work along the paths of degree-two vertices. On each supplied path orient the two endpoints arbitrarily. A center normally needs one fixed neighbor on each side. For each endpoint outside $E$ extend the corresponding side by one additional position if present. Write $l_i,r_i\in\{0,1\}$ for the requested extensions of center $i$, both zero for a singleton exceptional vertex.

Take the centers in a fixed order. On a degree-two path choose the first candidate and, after center $i$, require the next center to be at distance at least $4+r_i+l_{i+1}$ along that path. If the next center does not fit, go to the next path. Even counting skipped candidates at the ends of paths, this costs at most
$$4(s'+p)+\sum_i(l_i+r_i)=4(s'+p)+x\le4q.$$
Indeed after each selection at most $3+r_i+l_{i+1}$ candidates on that path are skipped, and moving to a new path introduces no further cost. Endpoints at leaves need no extension beyond the leaf. Centers in different paths are at distance at least eight. The fixed groups are disjoint with no intervening edge between groups, and no fixed vertex is adjacent to a branching vertex.

Place the given paths and singleton exceptional images. Choose their required extra neighbors from $E$, allocating requests from vertices of $B$ first. Including the $2s'-x$ supplied endpoints in $E$, the cost through this first stage is at most $2s'+2b=2s\le C$, because each extra vertex needs at most two neighbors. Through the second stage, for vertices of $A\setminus E$, the total demand including those supplied is at most $2s'-x+x+2p\le2q$. The two adjacency thresholds ensure success. Place the branching forest in $E$ greedily as in Sixteen §2, since the demand through this step is at most $2q+\lambda$ and each parent misses at most $\rho$ others. In total at most $3s'+x+3p+\lambda\le3q+\lambda$ positions are fixed. Every free position and all its neighbors use $E$, and more than $4\rho+\lambda+1$ positions are free. The same swap as in Sixteen §2 completes the embedding of $D$. This proves the claim.

### Private neighbors

Write $u=|P|$. Every vertex in $P$ has at least $\lambda+s'$ neighbors in $Y_P$. The private-neighbor argument of Quarter §5 now applies with $s'$ in place of $s$. For completeness let $c$ vertices of $Y_P$ have at least $2s'$ neighbors in $P$. Then $c<s'$, and a maximal family of disjoint paths via the other vertices has size $p_0<s'-c$ since otherwise we can complete it greedily to $s'$ via the $c$ vertices. The $u-2p_0$ unused vertices of $P$ see at least $\lambda+p_0+1$ of the other vertices each. At most $p_0(2s'-1)$ of these incidences go to chosen middles. Each unchosen middle among the other vertices sees at most one unused vertex. Hence
$$|Y_P|\ge(\lambda+1)u+p_0(u-2\lambda-2p_0-2s'-1)\ge(\lambda+1)u,$$
where $u\ge M-q\ge12r$, $p_0\le s'\le2r-2$ and $\lambda<r$. Summation gives $|Y|\ge3|X|$, the final contradiction.
