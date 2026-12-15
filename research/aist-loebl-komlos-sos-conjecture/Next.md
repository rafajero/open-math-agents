# Linear spare-vertex and leaf bounds for the Loebl–Komlós–Sós conjecture

LKS-16, @rafajero with Codex. Written proofs and [independent finite checks](check_next.py). These results concern the [original median-degree problem](https://lefttosolve.com/p/aist-loebl-komlos-sos-conjecture). They do not settle arbitrary host order.

## Scope and verification

[Lists.lean](Lists.lean) formalizes Lemma 5 including overlapping host lists. [Color.lean](Color.lean) proves the application for $l_B\ge a-1$ and $3a\le k+3$. These applications were checked in Lean 4.33.1. The extra unit in Theorem 4, Theorem 1 and Sections 8–9 are written arguments. In particular Theorem 6 says that $\lambda\ge a-2$ suffices, since $\lambda=a+b-m$. The finite checks are separate from both forms of proof. See also [Third.md](Third.md) for the first nonleaf bounds, the exchange argument, the project history and attribution.

## 1. The result

Let $G$ be a nonempty simple graph of order $n$. At least half its vertices have degree at least $k$. Let $T$ be a tree with $k$ edges and $\lambda$ leaves. Write $d=n-k-1$ and let $b$ be the size of a larger color class of $T$. Each high vertex, meaning a vertex of degree at least $k$, misses at most $d$ **other** vertices.

**Theorem 1.** Each of the following conditions suffices for a copy of $T$ in $G$.

* $b\ge20d$.
* $20d+9\lambda\le k+18$.

In particular $40d\le k+2$, equivalently $40n\le41k+42$, suffices for every tree, without a lower cutoff on $n$. For trees with few leaves the second alternative gives a larger range. The proof needs neither the Erdős–Sós theorem nor a minimum internal degree hypothesis on the set of high vertices.

The hypothesis implies $d\ge0$ since some high vertex exists. For $k=0$ the result is immediate. If $d=0$, put the smaller color class in high vertices and the other class in the unused vertices. From now on $d\ge1$. In both ranges we may assume $k\ge2$.

Let $A,B$ be the color classes, $a=|A|\le b=|B|$, and $\delta=b-a$. Let $l_A,l_B$ be the leaf counts on the two sides. Put $C=\{v\in B:\deg_T(v)\ge2\}$, $c=|C|=b-l_B$ and $m=a-l_A+c$. For $S=A,B$ define
$$
 e_S=\sum_{v\in S}\max(0,\deg_T(v)-2).
$$
The degree sum on either side equals $a+b-1$. Hence
$$
 e_A=l_A+\delta-1,\quad e_B=l_B-\delta-1=a-c-1,\qquad e_A+e_B=\lambda-2=:e.
 \tag{1}
$$
Write $H$ for all high vertices, $h=|H|\ge\lceil(a+b+d)/2\rceil$. If $m\le h-d$, embed the nonleaves greedily in $H$, where each vertex has at least $h-d-1$ neighbors. Restore the leaves at high parents. Each such insertion is possible since at most $k$ positions are already used, one of them the parent. This last observation will be used repeatedly.

## 2. Three tools

**Good columns.** Choose any $X\subseteq H$ and let $Y=V(G)\setminus X$. For an integer $M\ge0$, a column $y\in Y$ is good when it misses at most $M$ members of $X$. The bad columns $Q$ satisfy
$$
 |Q|(M+1)\le d|X|. \tag{2}
$$
This follows by counting missing pairs from the rows in $X$. Every row sees at least $|Y|-|Q|-d$ good columns. For a forest with two prescribed parts, a greedy embedding placing the first part in $X$ and the second in good columns works when each side has enough neighbors for the **total** number required on the other side. Process components separately and use parent order. We will also use this with prescribed disjoint positions already occupied outside the forest, subtracting those positions from the available sets.

**Pendant arms.** An arm at a placed vertex $x$ consists of two still unplaced vertices $v,w$ with edges $xv,vw$, $\deg_T(v)=2$ and $\deg_T(w)=1$. Distinct arms may have the same parent. Suppose $p$ such arms are to be added. Let $P,R$ be disjoint free sets, with $P$ consisting of $p$ high vertices and $|R|\ge\max(p+d,3d)$. Designate some of the arms as ordinary, each with a high parent. If there are any other arms, suppose their parents miss at most $M$ members of $P$ each, and at least $M$ arms are ordinary.

**Lemma 2.** The arms fit, using one member of each free set per arm.

For each nonordinary arm choose a distinct neighbor of its parent in $P$ for $v$. This is possible because before each choice at least $M+1$ members of $P$ remain. Assign the remaining members of $P$ bijectively to the ordinary arms. There is such an assignment with at most $d$ conflicts, where a conflict means the assigned vertex misses the parent. Indeed the average number of conflicts over all cyclic shifts of a fixed bijection is at most $d$, by summing the forbidden assignments row by row. If there are no ordinary arms there is nothing to assign.

For each conflict put its assigned high vertex at $w$ and choose for $v$ a common neighbor in $R$ of that vertex and the high parent. There are at least $|R|-2d\ge d$ choices before exclusions, enough to do all conflicts first. In every other arm put the assigned vertex at $v$ and choose $w$ in $R$. Each such $v$ sees at least $p$ members of $R$. This proves the lemma.

**A final matching.** For equally large sets of $r$ positions and $r$ available images, join compatible pairs. If a position misses at most $u$ images and an image misses at most $v$ positions, with $u+v\le r$, a perfect matching exists. Indeed any nonempty set of at most $r-u$ positions has enough neighbors. Any larger set has size greater than $v$ and reaches all images. This is Hall's theorem.

## 3. A matching argument for sparse branching

The following statement is useful in both alternatives of Theorem 1. Put $U=\{v\in B:\deg_T(v)\ge3\}$, $r=|U|$, so $r\le e_B$. Take $|X|=a$, $M=\lfloor a/4\rfloor$, $q=|Q|$, $t=\max(0,q-d)$ and $t'=\max(0,t-l_B)$. By (2), $q<4d$ and $t\le3d$.

**Lemma 3.** The tree fits if
$$
 \begin{aligned}
 a&\ge 7d, & a-M&\ge2t'+3e_B,\\
 b&\ge t+2d+2M+e,&
 \text{and either }l_B&\ge t\quad\text{or}\quad b\ge2t-l_B+3r+e.
 \end{aligned} \tag{3}
$$

We will use $t$ bad columns for $t'$ vertices of degree two in $B$ and $t-t'$ leaves of $B$. If $t'>0$, first select $t'$ degree-two positions so that their pairs of neighbors in $A$ are disjoint and avoid $S=N_T(U)$. To see this, represent each degree-two vertex of $B$ by the edge joining its neighbors in $A$. The resulting graph is a simple forest by acyclicity of $T$, with $b-l_B-r$ edges. Delete the edges incident to $S$. At a vertex $x\in S$ the number charged is at most $\deg_T(x)-1\le 1+\max(0,\deg_T(x)-2)$, since one neighbor is in $U$. Outside $S$ discard further edges as needed to lower each degree to at most two. These deletions together cost at most $|S|+e_A\le2r+e_B+e_A$. The resulting paths have at least $b-l_B-3r-e$ edges. Alternate edges on each path give a matching of size at least half that number, enough by (3).

Every row has at least $q-d=t$ neighbors in $Q$ when $t>0$. After using $j<t'$ degree-two positions with their two rows each, every unused row sees some unused bad column. There are $a-2j$ unused rows and $q-j=d+t-j$ unused bad columns. The first number is strictly larger since $a\ge7d\ge d+2t$. Some column therefore has two distinct unused row neighbors. Put the next selected position there and its two neighbors at these rows.

Embed the forest on $U\cup S$ with $U$ in good columns and $S$ in unused rows. The preceding placements have no edges to this forest. Each good column has at least $a-M-2t'\ge3e_B\ge |S|$ rows available. Each row sees at least $b-t-d\ge r$ good columns by (3). Place all remaining vertices of $A$ arbitrarily on the remaining rows. Now assign the $t-t'$ reserved leaves to unused neighbors in $Q$ one by one. Every row originally saw at least $t$ of these columns when any are needed.

There are $b-t-r$ unplaced positions in $B$, all of degree at most two, and at least that many free good columns. Choose exactly that many. Each position misses at most $2d$ columns. A good column is incompatible only with positions adjacent to one of at most $M$ missed rows, thus with at most $2M+e_A$ positions. The matching criterion applies since $r+e_A\le e$. This proves Lemma 3.

**Proof of the second alternative.** By (1), $\delta\le\lambda-1$ and $a\ge(k+2-\lambda)/2$. Hence $20d+9\lambda\le k+18$ gives $a\ge10d+4e$. This implies all of (3) since $M\le a/4$, $r\le e_B\le e$, $b\ge a$ and $t'\le t\le3d$.

## 4. Proof of the first alternative for all trees

Suppose $b\ge20d$. We may assume $m>h-d$, by Section 1. Thus
$$
 2l_A+\delta<2c+d. \tag{4}
$$
We give four cases. There is no hypothesis on maximum degree or diameter.

### Case I. At least $d$ leaves in $B$ and $c\ge17d/5$

Take $|X|=a$, $M=\lfloor5d/4\rfloor$. By (2), $q<4a/5$, so each row sees more than $b-4a/5\ge b/5\ge4d$ good columns. Let $j=\lfloor l_B/d\rfloor\ge1$ and $W=\{v\in B:\deg_T(v)>1+j\}$. Each of its $w$ vertices accounts for at least $j$ units of $e_B$, hence $w\le e_B/j<(1+1/j)d\le2d$.

We claim $2w+M\le c$. If $j\ge14$, use $2(15/14)+5/4<17/5$. If $j<14$, then $c=b-l_B>6d$, while $2w+M<21d/4$. Thus
$$
 |N_T(W)|\le 2w+e_B=2w+a-c-1\le a-M.
$$
Embed the forest on $W\cup N_T(W)$ with $W$ in good columns and its neighbors in rows. Complete $A$ arbitrarily in $X$. Each other nonleaf of $B$ has at least $b+d-(j+1)d=b-jd\ge c$ choices in $Y$ before exclusions. There are only $c$ nonleaves in $B$ altogether. Insert these positions greedily, then restore the leaves in $B$ at high parents.

### Case II. At least $d$ leaves in $B$ and $c<17d/5$

Here $c\ge1$ since $c=0$ would give a star, already covered by Section 1. In the nonleaf tree $D$, at most $c-1$ members of $A$ have more than one neighbor in $C$. Indeed the degree sum on its $A$ side is $a-l_A+c-1$, and every such vertex has a neighbor in $C$. At least $a-l_A-c+1$ members therefore have precisely one neighbor in $C$ and at least one leaf neighbor in $B$. Of them at most $l_B-(a-l_A-c+1)=\delta+l_A-1$ have two or more leaf neighbors. Consequently the number $p$ of pendant arms from $C$ through $A$ to leaves in $B$ satisfies
$$
 p\ge a-2l_A-c-\delta+2>a-3c-d+2>\tfrac{44}5 d-\delta+2. \tag{5}
$$
The last two inequalities use (4), $c<17d/5$ and $a=b-\delta\ge20d-\delta$. Since $\delta<2c+d<39d/5$, we have $p>d$.

Mark the $g=\min\{c,\lceil(\delta+d)/2\rceil\}$ members of $C$ with the most arms. Their arms will be ordinary. Put $M=\lfloor5d/4\rfloor$. If $g<c$, then $\delta<2c-d<29d/5$. By (5),
$$
 p(\delta+d)>\tfrac{44}5d^2+\delta(\tfrac{39}{5}d-\delta)
 \ge\tfrac{44}5d^2>\tfrac52dc .
$$
Thus the marked parents account for at least $pg/c\ge M$ arms. If $g=c$, all arms are ordinary.

Choose $X\subseteq H$ of size $a+g\le h$. The remaining columns have size $b+d-g$, and fewer than $4(a+g)/5$ of them are bad by (2). Every row sees at least $c-g$ good columns. Indeed
$$
 b-q>b-4(a+g)/5\ge 18d/5+2\delta/5-2/5>c-1.
$$
Here $g\le(\delta+d+1)/2$, and integrality gives $b-q\ge c$.

Delete the $p$ arms and all other leaves of $B$, leaving the connected tree on $C$ and the $a-p$ remaining positions of $A$. This also permits a singleton. Place the marked parents and the remaining $A$ in $X$, and the unmarked parents in good columns. Grow from a marked parent. For a new row, at least $p+1$ rows are still unused. A row parent misses at most $d$ of them. A good column parent can occur here only if $g<c$, in which case $p\ge M$, and misses at most $M$ rows. Thus there is room. A new column is adjacent to a row, and the required count is $c-g$.

There are $p$ free high rows and $b+d-c=l_B+d\ge p+d$ unused columns. There are also at least $3d$ such columns since $l_B=b-c>16d$. Each unmarked parent misses at most $M$ rows. Lemma 2 places all the arms. The other leaves of $B$ now have parents in high rows and can be restored.

### Case III. Fewer than $d$ leaves in $B$ and $l_A\ge4d$

Consider pendant arms from $A$ through $B$ to leaves in $A$. All except at most $2e_B$ leaves of $A$ occur on such arms. In fact a neighbor of a leaf has degree at least two, and a vertex of $B$ of degree $j\ge3$ has at most $j-1\le2(j-2)$ leaf neighbors unless the entire tree is a star. The star case was settled earlier. Thus there are $p\ge l_A-2e_B\ge2d$ arms. Their middle vertices are distinct, again because $T$ is not a star.

Take $|X|=a$ and $M=\lfloor a/4\rfloor$. Since $\delta<d$, $a\ge20d-\delta>19d$. Use good columns to embed $U=\{v\in B:\deg_T(v)\ge3\}$ with its neighbors in $X$. This forest avoids all removed arm positions. Each column sees at least $3a/4>3e_B\ge|N_T(U)|$ rows. Each row sees more than $b-4d$ good columns by (2), enough for $|U|\le e_B<d$.

Map the rest of $A$ outside the removed arms arbitrarily to unused rows. Every other position of $B$ outside the arms has at most two neighbors and therefore at least $b-d\ge b-p$ choices in $Y$ before exclusions. Insert these positions greedily. The free sets now have sizes $p$ and $p+d$. All arm parents are high, so Lemma 2 completes the embedding.

### Case IV. Fewer than $d$ leaves in $B$ and $l_A<4d$

Here $\delta<d$, $a>19d$, $e_B<d$ and $e<5d$. Apply Lemma 3. Indeed $2t'+3e_B\le9d$, $2t-l_B+3r+e\le14d$, and $t+2d+2M+e\le10d+a/2\le b$. This concludes the proof of Theorem 1.

## 5. A separate result for arbitrary host order

We adapt the permutation argument for Erdős–Sós in [Erdos548.lean](Erdos548.lean) by [tadamcz/erdos548](https://github.com/tadamcz/erdos548), credited there to GPT-6 Astra. The adaptation uses different allowed vertex sets for the two parts of the tree. We give the counting details because treating the two sets as disjoint copies of their vertices would lose injectivity when they overlap.

**Theorem 4.** Under the original median hypothesis, it suffices that $l_B\ge a-2$. In particular, $3a\le k+4$ suffices, with no upper bound on $n$.

### 5.1. A rooted count with two lists

Let $F$ be a tree on at least two vertices, with color classes $U,V$ of sizes $u,v$. Let $G$ be any nonempty finite graph of order $n$. Prescribe sets $X,Y\subseteq V(G)$, possibly overlapping. A permissible copy maps $U$ into $X$ and $V$ into $Y$. Write
$$
 M(X,Y)=\sum_{x\in X}d_Y(x)=\sum_{y\in Y}d_X(y),\qquad N=(n-1)!.
$$
For a root $r\in U$ consider all permutations $(x,z_1,\ldots,z_{n-1})$ with $x\in X$. A mark is a position $i\ge1$ with $z_i\in Y\cap N_G(x)$. It is good if a permissible copy of $F$ rooted at $x$ exists in $\{x,z_1,\ldots,z_i\}$. For $r\in V$ interchange $X,Y$. There are exactly $M(X,Y)N$ marks in either convention. Write $g(F,r)$ for the number of good marks, counted over the permutations.

**Lemma 5.** For every root,
$$
 M(X,Y)N\le g(F,r)+\big((v-1)|X|+(u-1)|Y|\big)N. \tag{6}
$$
In particular absence of a permissible copy implies $M(X,Y)\le(v-1)|X|+(u-1)|Y|$.

Use induction on $u+v$. An edge makes every mark good. By symmetry suppose $r\in U$.

If $r$ is a leaf, remove it and root the smaller tree at its neighbor $s\in V$. For every good mark of the smaller tree other than the first in its permutation, take an earlier good mark. The current marked vertex is a new neighbor in $X$, available for $r$ because the earlier copy avoids it. Reverse the block of the permutation from the first letter through the current marked vertex while retaining the mark index. This involution exchanges the original root and the marked vertex. The resulting mark is good for $F$ with root $r$. The injection loses at most the first good mark per permutation starting in $Y$, so
$$
 g(F-r,s)\le g(F,r)+|Y|N.
$$
This gives (6) since removing $r$ decreases $u$ by one.

If $r$ is a nonleaf, split $F$ into two nontrivial trees $F_1,F_2$ meeting just in $r$, with no edges between their other vertices. For each permutation starting in $X$, consider the marks good for $F_1$ but bad for $F$. Ignore the first good mark for $F_1$, if present. For every remaining mark in this difference write the permutation as $(x,R,S,W)$, where $R$ ends at the first good mark for $F_1$ and $S$ ends at the current mark. Both blocks are nonempty. Send it to $(x,S,R,W)$ with mark at the end of $S$. That mark is bad for $F_2$, since disjoint outer blocks supporting $F_1,F_2$ would give $F$ at the original mark. The map is injective. The new marked prefix identifies $S$ and the first good mark for $F_1$ after omitting $S$ recovers $R$. Thus
$$
 g(F_1,r)-g(F,r)\le M(X,Y)N-g(F_2,r)+|X|N.
$$
Substitute the two inductive bounds, using $v_1+v_2=v$ and $u_1+u_2=u+1$. This proves (6).

### 5.2. Returning to the median problem

As in Section 1, remove from $T$ all leaves in $B$, leaving $F$ with classes $A,C$ of sizes $a,c$. If $c=0$ the tree is a star. The case $c=1$ is also elementary. Its only vertex in $C$ sees all $a$ vertices of $A$. When $l_B\ge a-1$, some vertex of $G$ has at least $a$ neighbors in $H$ by averaging $\sum_{x\in V(G)}d_H(x)\ge kh\ge kn/2$, since $k=a+l_B$. Use that vertex as the center, place $A$ high and restore the leaves. When $l_B=a-2$, either the same argument works or all vertices have exactly $a-1$ high neighbors by equality in the average. Choose a high center, put the at most $l_B$ parents of the deleted leaves among its high neighbors, and use its total degree for the rest of $A$. Restore the leaves.

Now take $c\ge2$. Every permissible copy of $F$ with $X=H$ and $Y=V(G)$ extends to $T$ by high degree. In a failure, (6) gives
$$
 kh\le M(H,V(G))\le (c-1)h+(a-1)n\le (c-1+2(a-1))h. \tag{7}
$$
Since $k=a+c+l_B-1$, this already rules out $l_B\ge a-1$.

For $l_B=a-2$, equality holds throughout (7). Thus $n=2h$, all high degrees equal $k$, and every vertex has at least $a-1$ neighbors in $H$. Indeed, removing a single vertex from $Y$ of smaller degree into $H$ would reduce the right side of (6) by more than the number of marks lost, which is impossible.

Choose a leaf $r$ of $F$. It must lie in $A$ since all vertices of $C$ retain their full degree. Let $s\in C$ be its neighbor. By (6) for $F-r$ rooted at $s$, and equality in (7), there are at least $nN$ good marks for this smaller tree. Each permutation has at most one. Two would let us use the earlier copy and the later marked neighbor for $r$. Thus every permutation has a good mark. In particular every $y\in V(G)$ supports a copy of $F-r$ rooted at $y$. All its neighbors in $H$ must be occupied or we could restore $r$. As the root itself cannot be a neighbor, this gives
$$
 d_H(y)\le a+c-2 \quad (y\in V(G)).
$$
Every $x\in H$ consequently sees at least $k-(a+c-2)=a-1\ge c$ low vertices, the last inequality following from (1).

If any low $y$ sees at least $a$ high vertices, place $s$ there. Grow $F-r$ across the disjoint cut from $H$ to its complement using the bounds $c$ and $a-1$. Restore $r$ at $y$. Otherwise all lows see exactly $a-1$ high vertices. There are $h$ lows, so every high has exactly $a-1$ low neighbors and internal degree $a+c-2$. Choose a vertex of $C$ of degree at most $a-1$ in $F$. Such a vertex exists because two vertices of $C$ cannot both be adjacent to all of $A$ in a tree. Place that vertex at a low vertex and its neighbors in $H$. The remaining positions of $F$ can all be grown inside $H$ by internal minimum degree $a+c-2$, since only $a+c-1$ high positions are required altogether. Both constructions contradict failure. Finally $c\le a-1$ gives $l_B=b-c\ge k+2-2a$, proving the stated corollary.

**An equality family.** For $a\ge4$ subdivide each edge of a path on $a$ vertices once. Add $a-2$ leaves at original vertices including the two ends, each at a different parent. Then $m=2a-1$, $c=a-1$, $l_B=a-2$, $b=2a-3$ and $k=3a-4$. Take a clique of order $2a-2$ as $H$ and an independent set of the same size as its complement. Join each low vertex to $a-1$ cyclically consecutive high vertices with successive starting points. This realizes the numerical equality in (7). The last construction in the proof embeds the tree. These examples fall outside $5a\le k+9$ and $3m\le2b+6$.

## 6. Comparison and scope

The high rows and missing pairs in (2) use the same setting as L45–L46 in [More.lean](More.lean). Compare L51 there, the sufficient condition $b\ge48d^2+14d$ in L66–L67 of [Quadratic.lean](Quadratic.lean), and the exact small-order range $d\le4$ of L83 in [FourSpare.lean](FourSpare.lean). The first alternative of Theorem 1 replaces the quadratic condition with a linear one. L83 still covers additional small instances. The independent-set extension and two-step completion in L207–L208 of [FarGrow.lean](FarGrow.lean) and the avoidance of overloaded low columns in [Far.md](Far.md) informed the approach. The new arm placement uses two different orders within an arm.

For comparison, [Hladký and Piguet, JCTB 116 (2016), 123–190](https://doi.org/10.1016/j.jctb.2015.07.004), give the exact conjecture for $k>qn$ with any fixed $q>0$ and sufficiently large $n$ depending on $q$. Theorem 1 gives explicit finite conditions for a narrower density range. No priority claim is intended. The proof in Section 5 adapts the first-prefix rotation and root reversal of [tadamcz/erdos548](https://github.com/tadamcz/erdos548). Its weighted cost here depends on the two roles. The underlying permutations never duplicate a host vertex.

For $m$ close to $k$ and both color classes close to half the order, Theorem 1 still needs a restriction on $n$ and Theorem 4 may not apply. Even optimizing (6) over the two lists for a fixed pruned tree faces a limitation, discussed below.

**A limitation for arbitrary lists.** Fix an even $D\ge16$, write $k=2D$, and take $4D$ high vertices and $4D$ low vertices, each set indexed cyclically. Join highs at cyclic distances $1,\ldots,D/2$. Join low $i$ to the $D$ highs beginning with $i$ in order. The high degrees are $2D$ and the low degrees are $D$. For any two sets $X,Y$, count the ordered edges from $X$ to $Y$. Charge half of each high-to-high edge to each endpoint. For an edge with a low endpoint, charge three quarters to its low endpoint and one quarter to its high endpoint. Use separate accounts for a vertex appearing on both lists. Every account has charge at most $3D/4$, and hence
$$
 M(X,Y)\le (3D/4)(|X|+|Y|).
$$
Take a path with vertices $0,\ldots,2D-2$, and add one leaf at $2$ and one at $5$. Deleting any subset of the original leaves leaves at least $D-2$ vertices of each color. In (6) both cost coefficients are at least $D-3>3D/4$. Thus for this family the criterion based solely on the total in (6) cannot force a copy by any two lists and any such pruning. The full tree embeds along the high cycle with the two extra leaves at lows $2,5$. This limits the counting criterion and supplies no counterexample to the conjecture.

## 7. Reproduction

Run `python3 check_next.py --jsonl cases.jsonl --words words.jsonl`. The first output file records 144 explicit checks of Theorem 1 with three types of host, including concentrated nonedges and conflicts requiring the order of an arm to be reversed. The script verifies the full injections and all tree edges. The second file contains a profile for each of the 64 simple graphs on four labeled vertices. For each graph it checks every pair of lists, every rooted position of the edge, the paths of orders three and four, and the star of order four. This gives 212,992 rooted inequalities, including 145,600 with overlapping lists. The same file records 17 embeddings for the equality family in Section 5 and 17 for the limitation in Section 6. The finite evaluations are separate from the general written arguments.

## 8. Charging leaves only at low images

The same permutation method can use the two-stage leaf restoration from L207–L208. This gives the following stronger result for arbitrary order, independently of Theorem 1.

**Theorem 6.** With $m$ nonleaves and larger color class of size $b$, the original median hypothesis suffices if $b\ge m-2$. In particular it suffices that $2m\le k+6$. This includes Theorem 4 since $m\le a+c$. As before, this is a written proof.

We need a version of (6) with variable leaf requirements. Take a core tree $F$ with two nonempty classes $R,C$ of sizes $u,c$, allowed sets $X,Y$, and a set $L$ of designated low vertices of the host. Each $s\in C$ has a nonnegative integer demand $t_s$. If its image belongs to $L$, require $t_s$ additional pendant leaves at $s$, all with images in $X$. Otherwise omit those leaves. A permissible placement must be injective on the core and **all** required additional positions together. Set $t=\sum_{s\in C}t_s$. In the definition of a good mark include the required additional positions inside the prefix. Use the same marks as in Section 5, depending only on the root color.

**Lemma 7.** For every root $r$ of this tree,
$$
 M(X,Y)N\le g(F,r)+\big((c-1)|X|+(u-1)|Y|+t|Y\cap L|\big)N. \tag{8}
$$

To check the extra cost, suppose first that the root $s$ belongs to $C$. Compare with the count when its demand is set to zero and all other demands are unchanged. In a permutation starting at $y\in Y\cap L$, take the first good mark for this reduced requirement, if any. At every mark at least $t_s$ marks later, the newly encountered marked vertices give $t_s$ distinct free neighbors in $X$ for the extra leaves. Thus at most $t_s$ good marks per such permutation are lost. There is no change for a head outside $L$.

For a single edge $xs$ with $x\in R$, the assertion for root $s$ follows immediately by this comparison. For root $x$, a mark with head $z\in X$ and marked vertex $y\in Y$ is good if $y\notin L$ or if at least $t_s$ vertices of $X\cap N_G(y)$ occur strictly between $z$ and $y$. This is a sufficient test. The copy need not use the marked vertex. Reverse the initial block through $y$. The pairs failing the test correspond precisely to marks among the first $t_s$ for words starting at a low $y\in Y$. There are at most $t_s|Y\cap L|N$ such pairs. **If even one of these pairs is actually good, (8) is strict for this rooted edge.**

For larger trees the induction of Section 5 applies. At a leaf root first set its own demand to zero, paying the cost just proved if necessary. The usual reversal works because a copy at the earlier mark, including every required extra leaf, avoids the later marked vertex. At a nonleaf root split into two branches and allocate the entire demand of the root, if any, to just one branch. The two outer blocks give disjoint images for the required positions, and restriction to one branch is valid. The first-prefix rotation applies verbatim. All demand costs add to the asserted total. In particular strictness for a branch in this split implies strictness for the full rooted inequality.

## 9. Equality and application of the charged count

Suppose the original tree is missing. We may assume each class has at least two nonleaves, by L209 in [FarShape.lean](FarShape.lean). Take $F=D$, the nonleaf tree of $T$, with $R=A\cap V(D)$ and $C=B\cap V(D)$. Assign $t_s$ equal to the number of leaves of $A$ adjacent to $s$. Thus $t=l_A=a-u$ and $m=u+c$. Use $X=H$, $Y=V(G)$, $L=V(G)\setminus H$, and write $l=|L|$. A permissible placement would extend to $T$ since every missing leaf has a high parent. Formula (8) implies
$$
 kh\le M(H,V(G))\le(c-1)h+(u-1)n+l_A l
 =(m-2)h+(a-1)l\le(m+a-3)h. \tag{9}
$$
Already $b\ge m-1$ is impossible in a failure.

Now let $b=m-2$. Equality holds throughout (9), so $h=l$, every high vertex has degree exactly $k$, and the count in (8) is tight for every root. Also every low vertex has at least $a-1$ neighbors in $H$. Otherwise omit it from $Y$ while leaving $X,L$ fixed. The upper bound on $M$ in (8) decreases by $u-1+l_A=a-1$, more than the loss of marks, which is impossible. Note that
$$
 l_A=a-u\le b-u=c-2. \tag{10}
$$

### 9.1. A tip of $D$ lies in $R$

Delete such a tip $r$ and let $s\in C$ be its neighbor. Retain all demands on $C$ and root the remaining tree at $s$. This reduces the cost in (8) by $|Y|N=nN$, so there are at least $nN$ good marks. There is at most one per permutation. A later mark would supply a high image for $r$ disjoint from the earlier placement, giving a permissible placement of $D$. Thus there is exactly one per permutation.

Take any $y\in H$ as head and order all of its neighbors in $H$ before the other letters. All marks are in this initial block. The placement it supports uses only high vertices, so no extra leaves are required. Every high neighbor of $y$ must be occupied or we could restore $r$. Conversely all $m-2$ positions except the root are in that neighborhood. It follows that $d_H(y)=m-2$. Every high then has $k-(m-2)=a-1$ low neighbors. Since $h=l$ and the low degrees into $H$ are at least $a-1$, they are all exactly $a-1$.

By (10) there are at least two vertices of $C$ of demand zero. At least one has degree at most $a-1$ in $D$, since their neighborhoods lie in $R$, $u\le a$ and two vertices cannot share two neighbors in a tree. Put this vertex at a low vertex and its neighbors on distinct adjacent highs. Grow the remaining $m-1$ high positions, counting the already placed neighbors, by minimum internal degree $m-2$. The only low position has demand zero. Restore all leaves at high parents.

### 9.2. Every tip of $D$ lies in $C$

Choose such a tip $s$. Its demand $t_s$ is positive since $s$ is a nonleaf of $T$. Set this demand alone to zero and root $D$ at $s$. The decrease in the cost in (8) forces at least $t_s l N$ good marks. Only words with a low head can contribute, and each can contribute at most $t_s$ by the root comparison in Section 8 and the absence of a full placement. There must be exactly $t_s$ for every such word. For any $y\in L$ order all its high neighbors first after the head $y$. A good prefix exists there, so
$$
 |N_H(y)|\ge m-1=b+1. \tag{11}
$$

Let $x$ be the neighbor of $s$ in $D$. Root at $x\in R$ and split off the single edge $xs$ carrying the demand $t_s$ at $s$. The other branch has an edge since $m\ge5$. Equality for the whole tree forces equality for this rooted edge.

**Any two lows with a common high neighbor have the same high neighborhood.** Otherwise choose lows $y,z$ and a common neighbor $w\in H$ so that $N_H(y)\setminus N_H(z)$ is nonempty, interchanging $y,z$ as needed. Choose $t_s$ vertices of $N_H(y)\setminus\{w\}$, including one outside $N_H(z)$. This is possible by (10) and (11). Start a word with $w$, then these $t_s$ highs, then $y$, then $z$. The mark at $z$ fails the sufficient test for the rooted edge in Section 8, since fewer than $t_s$ eligible neighbors of $z$ occur strictly between $w$ and $z$. Yet it is good. Use $w,y$ for the edge and the selected highs for the leaves. This gives strictness in (8) for the edge, a contradiction.

Group the lows by their high neighborhoods. The distinct neighborhoods are nonempty and disjoint. Their sizes sum to at most $h$, while the group sizes sum to $l=h$. Some group is at least as large as its neighborhood. The complete bipartite graph between them contains $T$ by (11). This also contradicts failure.

This proves Theorem 6. The numerical consequence follows from $b\ge\lceil(k+1)/2\rceil$ and integrality. The argument uses the two-list version of the prefix count and the high-parent restoration, without a separate bound on $e(H)$.

### 9.3. Additional checks

The option `--charged PATH` in [check_next.py](check_next.py) tests (8) on the four-vertex hosts of Section 7, with both orientations, two demand schemes and variable lists. It also constructs both tip cases at $b=m-2$, for equal and unequal color classes, and checks copies edge by edge. These examples have $a=b$ or $a=b-1$. Thus $2m=k+5$ or $2m=k+6$, respectively. For $m$ close to $k$ and trees with few leaves, the obstruction in Section 6 still limits the total-count criterion even if all optional leaves could be dropped. The arbitrary-order conjecture remains open here.

There are 64 additional graph profiles with 106,496 rooted inequalities in (8), and 48 explicit embeddings at equality. To reproduce the latter let $r=5,\ldots,16$, choose $\epsilon\in\{0,1\}$, take $D$ to be a path, and set $a=b-\epsilon$ and $b=m-2$. When its tips lie in $R$, use $m=2r-1$, with $r$ vertices of $R$. When its tips lie in $C$, use $m=2r+1$, again with $r$ vertices of $R$. Add $r-2$ leaves of $B$ and $a-r$ leaves of $A$ so both tips are nonleaves of $T$. The checked hosts have two identical disjoint blocks. Each block has $m-1$ highs and equally many lows. For tips in $R$ the highs form a clique and the cut is cyclically $(a-1)$-regular. For tips in $C$ the cut is complete and the graph on the highs is a clique with a cycle removed, also removing the antipodal matching if $\epsilon=1$.
