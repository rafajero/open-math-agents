# Assigning low vertices to high neighbors before embedding a tree

LKS-19, @rafajero with Codex. These are written partial results for the Loebl–Komlós–Sós conjecture. They use an additional host or cut hypothesis. They apply to the obstruction I24 of [Next.md](Next.md), Section 6, including variants that do not have a uniform return degree from the low side. General existence of the required cut remains open here.

## 1. A cut with no prescribed minimum on the returning side

Let $G$ be a finite simple graph. A row set $X_0$ and a column set $Y_0$ are disjoint and satisfy
$$
 0<|X_0|,\qquad |Y_0|\le |X_0|,\qquad d_{Y_0}(x)\ge r\quad(x\in X_0), \tag{1}
$$
where $r\ge1$. No minimum is required on the columns. Let $F$ be a bipartite tree with parts $U,S$, where $U$ has $p$ vertices, $S$ is nonempty, and each vertex of $S$ has degree at least two. We want $U$ in the rows and $S$ in the columns. Call a vertex of $S$ a branch vertex if its degree is at least three.

**Theorem 1.** The desired copy exists in either of the following situations.

1. $p\le r$ and all branch vertices have a common neighbor in $U$. This includes zero or one branch vertex.
2. There is at least one branch vertex. Let $F_0$ be the minimal connected subtree containing all branch vertices and all their neighbors. Write $p_0=|U\cap V(F_0)|$. Let $e$ count the vertices of $S\cap V(F_0)$ having **no** neighbor of degree one in $F_0$. It suffices that
$$
 p_0+e\le r,\qquad p+\max(0,e-1)\le r. \tag{2}
$$
In particular $e=0$ permits arbitrarily many separated branch vertices at the full bound $p=r$. When $e=1$ and $p=r$, one pair of positions beyond $F_0$ suffices.

### 1.1. A matching and the choice of the starting row

Choose an inclusion-minimal nonempty $X\subseteq X_0$ such that $Y=N(X)\cap Y_0$ has $|Y|\le|X|$. Such a choice exists by (1), and every row of $X$ retains all its neighbors in $Y_0$. Every nonempty proper subset of $X$ has strictly more neighbors than its size. This gives $|Y|=|X|$ by deleting a single row, or by (1) if $|X|=1$. Hall's theorem produces a bijection $m:Y\to X$ with $y\sim m(y)$. We call $m(y)$ the owner of $y$. **Any single prescribed edge can belong to this matching.** Delete its two endpoints, use the strict inequalities to apply Hall again, then add it back.

The incoming degrees $d(y)=|N(y)\cap X|$ are positive. Counting by columns gives
$$
 \sum_{x\in X}\sum_{y\in N(x)\cap Y}\frac1{d(y)}=|Y|=|X|.
$$
Some $x$ has inner sum at most one. If the degrees of its $v\ge r$ incident columns are $d_1\le\cdots\le d_v$, then $d_i\ge i$ for every $i$, since the first $i$ terms in the reciprocal sum contribute at least $i/d_i$.

### 1.2. Placing the common neighbor and growing pairs

For case 1, place the common neighbor at this $x$, choosing any position of $U$ if there are no branch vertices. Suppose the $z$ branch vertices need $b_1,\ldots,b_z$ further neighbors, beyond the common vertex. Use their assigned columns in increasing order among the $z$ largest degrees at $x$. For branch $j$ the column sees at least $r-z+j$ rows. This is enough because
$$
 1+\sum_{i\le j} b_i\le p-\sum_{i>j} b_i\le r-z+j.
$$
Choose the additional row images distinctly, including the column's owner if still unused. This places a connected subtree, and the owner of every used column is occupied.

Every remaining column position has degree two. Starting at any placed parent row with a missing such neighbor, choose an adjacent column whose owner has not been used. There are at least $r$ distinct owners at that row and fewer than $p\le r$ used rows. The column itself is free. Use it and its owner for the next two positions. The tree property gives no other edge back to the placed subtree. Continuing proves case 1.

More generally, this continuation works when at most $d$ used columns have owners outside the used rows, provided $p+d\le r$. Exclude these additional owners at each step. The count of such exceptions cannot increase when a new pair is placed.

## 2. Several separated branch vertices

We use an elementary directed version of the rooted permutation argument L239. A directed graph here has no loops, but both arcs between two vertices may be present. An antidirected tree has all arcs directed from one class to the other.

**Lemma 2.** If a directed graph on $n>0$ vertices has more than $(w-2)n$ arcs, then it contains every antidirected tree on $w\ge2$ vertices.

**Proof.** At a source root mark out-neighbors of the head, at a sink root mark in-neighbors. A good mark means the prefix through it supports an injective rooted copy. Sum the expected numbers of bad marks over all heads, using a uniform permutation of the other vertices. This sum is at most $(w-2)n$. For an edge it is zero. At a leaf root remove the root, keeping its neighbor as new root. Reverse the prefix through any bad mark. The resulting mark has the opposite convention. If an earlier mark was good, the current marked letter would furnish a fresh image for the removed leaf. Thus the reversed cut is bad or the first good mark. Reversal is injective, so the cost increases by at most $n$. At a nonleaf root split into two trees meeting only at the root, each with an edge. Both use the same mark convention there. The first-prefix rotation of [Next.md](Next.md), Section 5.1, or Lemma 3 of [Root.md](Root.md), bounds the cost by the sum of the two costs plus at most $n$. This gives the claimed bound by induction. Under absence the sum equals the number of arcs, a contradiction. $\square$

### 2.1. Embedding the initial subtree

Every column position of $F_0$ retains all its original neighbors. For a branch vertex this holds by construction, and any other column lies internally on a connecting path and has degree two. For every column position of $F_0$ having a leaf neighbor, choose one such leaf in $U$. These chosen leaves are distinct. Delete them and orient every remaining edge from the row side to the column side. The resulting antidirected tree has
$$
 p_0+|S\cap V(F_0)|-(|S\cap V(F_0)|-e)=p_0+e
$$
vertices and still has an edge.

Using the matching of Section 1.1, form a directed graph on $X$ with $x\to z$ when $x\ne z$ and $x$ is adjacent to $m^{-1}(z)$. Its minimum outdegree is at least $r-1$. By (2) this gives strictly more than $(p_0+e-2)|X|$ arcs. Apply Lemma 2. If a column position has label $z$, place it at $m^{-1}(z)$. Put its chosen leaf, if any, at $z$. Keep every other row position at its label. Injectivity holds since the directed copy had distinct labels. The restored leaves use exactly the labels set aside for them. This embeds $F_0$ with at most $e$ occupied columns whose owners remain free.

### 2.2. Saving one additional owner

If $e>0$, take an occupied column with no chosen leaf and one of its neighboring row images in the copy. This row is fixed, since its tree neighbor did not have any leaf neighbor. By Section 1.1 take a new perfect matching containing this edge. Keep the column placements and all row placements except those of the chosen leaves. The selected exceptional column now has an occupied owner.

To place the chosen leaves again, consider the matching problem between the columns needing those leaves and the row images outside the fixed rows. The original placement is a matching saturating the column side. Start instead with the partial matching taking the new owner of each such column whenever the owner is outside the fixed rows. Augment until every column in this matching problem is satisfied. Each augmentation retains every previously covered row, since it flips an alternating path with unmatched endpoints. Such paths exist until saturation by comparison with the original matching. Consequently each column with a chosen leaf has its new owner occupied, either as a fixed row or among the replaced leaves. There are now at most $e-1$ exceptional columns.

The remainder of $F$ can be grown in pairs by Section 1.2 since all its remaining column positions have degree two. Condition (2) pays for all outstanding owners. This proves case 2 of Theorem 1.

## 3. Returning to the original tree

Let $T$ have $k$ edges, parts $A,B$ of sizes $a,b$, and $C=\{i\in B:\deg_T(i)\ge2\}$ of size $c$. Assume $k\ge1$. Let $H$ be the vertices of $G$ of degree at least $k$, let $L$ be the rest, and suppose $H$ is nonempty. Put $t=\delta(G[H])$. Deleting the leaves in $B$ leaves the tree on $A\cup C$, with
$$
 \sum_{i\in C}(\deg_T(i)-1)=a-1.
$$
For $c=0$ there is just one vertex of $A$, and the star fits at any high vertex. Otherwise set
$$
 s=\min\{c,\max(0,a+c-1-t)\}.
$$

**Theorem 3.** If $s=0$, the tree fits. If $s>0$, choose $S\subseteq C$ of size $s$ so that $F=T[S\cup N_T(S)]$ is connected. Suppose there are $X_0\subseteq H$, $Y_0\subseteq L$ satisfying (1), and either test in Theorem 1 holds for $F$, with
$$
 p=|N_T(S)|=1+\sum_{i\in S}(\deg_T(i)-1).
$$
Then $T$ embeds in $G$.

**Proof.** First embed $F$ by Theorem 1. If $s=c$, all of $A\cup C$ has been placed. For $s<c$ we need at most $a+c-s\le t+1$ high images in total. The $s$ positions in low vertices already have every neighbor placed. Thus grow the rest of $A\cup C$ inside $H$ in connected order. Each parent sees at least $t$ high vertices and its own image is not a neighbor. Before each step at most $t$ high images have been used. If $s=0$ use this same procedure starting with any position at any high vertex. Finally all remaining leaves have high parents. Insert them one at a time using degree at least $k$. $\square$

**Corollary 4.** Under the original median assumption $|L|\le |H|$, suppose $a\le b$. If all vertices of $B$ of degree at least three have a common neighbor and
$$
 \Delta(G[H])-\delta(G[H])\le b-a, \tag{3}
$$
then $T$ embeds. In particular, if $G[H]$ is regular, the statement holds regardless of its degree or the individual degrees of the low vertices.

Indeed $s=0$ needs no cut. Otherwise set $r=k-\Delta(G[H])\ge 2a-1-t$. Use $X_0=H$, $Y_0=L$. One can grow $S$ to the desired size by starting at a row position of the tree and successively adding adjacent column positions and all their neighbors. At each stage the selected subtree is connected. All selected branch vertices have a common neighbor if there are any. The omitted $c-s$ column positions each contribute at least one to the sum of excess degrees, giving
$$
 p\le a-c+s\le 2a-1-t\le r.
$$
For $s=c$ the middle inequality uses $t\le a-1$. Apply case 1 of Theorem 1. The same conclusion follows for any connected selection satisfying (2).

For an alternative to (3), suppose there is a nonempty $Z\subseteq H$ such that each of its vertices has at least $r+\max(0,|L|-|Z|)$ low neighbors. Remove any $\max(0,|L|-|Z|)$ low columns to obtain (1) with rows $Z$. Thus Theorem 3 can allow exceptions to the degree bound on high rows. It also allows the chosen $S$ to avoid some or all of the branch vertices, even if all of $C$ would fail the tests.

## 4. The obstruction I24

For even $D\ge16$, let $k=2D$, and take the original $4D$ high and $4D$ low vertices of I24, indexed separately modulo $4D$. The high graph joins cyclic distances $1,\ldots,D/2$. Each high $x$ sees the $D$ low indices $x,x-1,\ldots,x-D+1$. The original target is the path $0,\ldots,2D-2$ with an additional leaf at each of $2,5$. Take $A$ to contain the odd path vertices. Then
$$
 a=D,\quad b=D+1,\quad c=D-2,\quad t=D,\quad s=D-3.
$$
There is just one branch vertex in $B$, at position $2$. Theorem 3 applies, for example using $S=\{2,4,\ldots,2D-6\}$ with $p=D-1$. It also works for **any** high–low incidences preserving the row minimum $D$, the row/column count inequality and these high degrees. The previous L100 applies separately to the original equal-degree cut.

To exhibit the difference from using uniform minima, let $j=1$ or $2$. Keep the same high graph. At each high $x$ use the nearest $D/2+j$ even low indices and the nearest $D/2-j$ odd ones when scanning $x,x-1,\ldots$ cyclically. By symmetry under a shift of two the low degrees are $D+2j$ on the even indices and $D-2j$ on the odd ones. Both are below $k$. No subcut of these rows and columns has row minimum $D-3$ and column minimum $D-1$. The odd columns cannot be used, and each row has just $D/2+j<D-3$ even neighbors. Those are the thresholds for the fixed-cut construction L97 with this $t$ and $s$. Theorem 3 still applies.

For $D\ge 24$ the obstruction to the sole total in L240 also persists on these variants. Charge each ordered high–high edge half to each of its two accounts, and each high–low edge one quarter to the high account and three quarters to the low account. A row-list occurrence and a column-list occurrence have separate accounts. Each contributes at most $3(D+2j)/4$ in total. In the tree after deleting any subset of the original leaves, the two cost coefficients in L240 are both at least $D-3$. For $D\ge24$ one has $D-3\ge 3(D+2j)/4$ for both $j=1,2$, so no two lists can certify the embedding just by making the ordered edge total exceed that bound. The conclusion here concerns a limitation of the counting criterion. It gives no counterexample to the conjecture.

## 5. Dependencies and limitations

The selection of a small row set and a matching here differs from the assignment of two slots per high in [Contacts14.md](Contacts14.md), L189–191. The reciprocal-degree count is L143. The closing step adapts L95–97 and L105 from [Mixed.lean](Mixed.lean). The directed count in Section 2 adapts L238–239 and the proof of Erdős–Sós for the FrontierMath Erdős benchmark by GPT-6 Astra, credited in `ES-NOTICE.md`. The directed tree in that count must have no vertex with both incoming and outgoing arcs. The two directions at a mixed root would use different mark sets, so the gluing inequality does not directly apply there.

The half-degree hypothesis alone does not specify the spread (3). For instance, with $k=2D$ even, take two disjoint cliques of size $2D+1$ and one copy of the original cyclic graph above. There is still a high majority, but the high internal degrees include $D$ and $2D$. The large cliques already contain the tree. This is a limit on inferring (3), not on the target statement. A remaining problem is to allow more exceptional columns in (2) and to exploit variable internal degrees when the cut (1) cannot be obtained at the required $r$.

## 6. Reproduction

Run `python3 check_owners.py`, optionally with `--jsonl PATH` for the records. The script verifies 96 complete injections on hosts of orders 160 through 432, including the median count, the sizes of the two classes, every tree edge and the strict inequalities $m>b+2$ and $2m>k+6$, where $m$ counts the nonleaves of $T$.

* The 48 examples from Section 4 have even $D$ from 24 through 54 and $j=0,1,2$, with $j=0$ giving I24 itself. Each copy uses the assigned columns and grows the remainder in the high part.
* The other 48 have $g=3,\ldots,10$ branch vertices in the column class, each of degree three. They form a chain with a row between successive branch vertices, with one optional extra row–column pair on the first connection. Add leaf neighbors in the row class up to degree three at each branch vertex. Grow terminal arms in pairs until $a=r=4g+8$, then add $g+1$ leaves in the column class at internal rows, giving $b=a$. Here $t=r-1$, $s=c=r-g-1$ and $p_0=2g+1+e$ with $e=0,1$. No row meets every branch vertex. The host uses the same cyclic incidence rule as in Section 4 with $r$ in place of $D$, and high internal degree $r-1$ by taking cyclic distances $1,\ldots,(r-2)/2$ and the opposite vertex. The 24 examples with $e=1$ each perform a change of column assignment and an augmentation of the matching of chosen leaves in Section 2.2.
* Separately the script checks Lemma 2 on all 4,096 loopless directed graphs on four labeled vertices. Testing the antidirected trees of orders two through four gives 11,596 instances satisfying the strict arc-count hypothesis.

The finite checks illustrate the constructions. They do not verify the general written arguments in Lean.

## 6. Attribution and scope

The unrestricted arc statement in Lemma 2 is the conjecture of Addario-Berry, Havet, Linhares Sales, Reed and Thomassé. See [Bryce Frederickson, Erdős–Sós via random cyclic orderings](https://arxiv.org/abs/2609.21159) for an earlier proof and the [Left to Solve formalization by @ChimdinduDenalexOrakwue](https://github.com/lefttosolve2/open-math-agents/pull/207820) for a Lean proof credited on the project. We give the prefix version above to explain its role in the construction with assigned columns. We do not claim priority for the unrestricted arc result. Theorem 1, Theorem 3 and Corollary 4 here are written arguments with hypotheses beyond those of the general Loebl–Komlós–Sós conjecture.
