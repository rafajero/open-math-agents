# Restoring leaves at arbitrarily separated parents

Research note for LKS-15 by @rafajero with Codex, including work by the coordinating and planning agents. The problem is the [Loebl–Komlós–Sós conjecture](https://lefttosolve.com/p/aist-loebl-komlos-sos-conjecture), with the order convention in [Conjecture 1.2](https://arxiv.org/abs/1211.3050) shifted by one. The original tree has $k$ edges. Every embedding below is injective and preserves edges. Extra edges are allowed.

Theorem 1 and the main argument of Sections 1–3 are formalized in [Far.lean](Far.lean) and its imports. The use of arbitrary disjoint sets in (3) and Sections 4–7 give additional written proofs. None of these results settles the entire conjecture. No Erdős–Sós theorem or conjectural average-degree implication is assumed.

## 1. Results and notation

Let $G$ be a nonempty finite simple graph, $H=\{x:d_G(x)\ge k\}$, $L=V(G)\setminus H$, $h=|H|$ and $l=|L|$. Assume $h\ge l$. Let $T$ be any tree with $k$ edges, $D$ its subtree of vertices of degree at least two and $m=|D|$. Let $a\le b$ be the sizes of the two color classes of $T$, so $a+b=k+1$.

**Theorem 1.** If $b\ge 2m-6$, then $G$ contains $T$. In particular it suffices that $4m\le k+14$.

The two declarations are `LKS.Far.larger_side` and `LKS.Far.few_nonleaves`. Indeed $2b\ge k+1$, so $4m\le k+14$ implies $2m\le b+6$ by integrality. Both parities occur at the boundary in Section 3. The condition in Theorem 1 contains $5a\le k+9$ from [Moving.lean](Moving.lean) since $m\le 2a-1$ for $k\ge1$ and then $b\ge 4a-8$.

**Theorem 2 (written).** Set $\alpha=(\sqrt{37}-1)/6$. It also suffices that
$$
 b\ge m+\alpha(m-4).
$$
In particular $20b\ge37m-68$ suffices. This improves the coefficient of $m$ in Theorem 1 for large $m$. For each tree one can take the least of the applicable thresholds in this note.

Write $e(X)$ for the number of edges inside $X$, $e(X,Y)$ for the number joining disjoint sets, and $d_X(v)=|X\cap N(v)|$. A missing copy implies $k\ge8$ and diameter at least six by the earlier reductions, including the small-diameter and path cases in [R1.H2](https://github.com/lefttosolve2/open-math-agents/pull/219990). The formal interface is [FarShape.lean](FarShape.lean). In the rest of Sections 1–3 assume a missing copy. Thus $m\ge5$, and at least two nonleaves belong to each color class.

Choose either class $A$, writing $a_A=|A|$ and $b_A=k+1-a_A$. Define
$$
 R=A\cap V(D),\quad C=V(D)\setminus A,\quad
 r=|R|-1,\quad q=|C|-1,\quad p=a_A-1,\quad s=r+q=m-2.
$$
The key necessary inequality, in `LKS.Far.lower`, is
$$
 e(H)>(b_A-m+2)h. \tag{1}
$$
In particular any upper estimate $e(H)\le d h$ in a failure gives the sufficient condition $b\ge m-2+d$. The number $d$ can be real.

## 2. A cut and two rounds of leaf extension

First consider arbitrary disjoint host sets $X_0,Y_0$. Give every vertex a nonnegative price $w(v)$, at most $r$ for a vertex of $X_0$. Choose an integer $j\le |X_0|$ with $w(v)\ge j$ everywhere. Suppose
$$
 e(X_0)+e(X_0,Y_0)>s|X_0|+\sum_{y\in Y_0}w(y)-sj+\binom j2. \tag{2}
$$
Then some disjoint $X\subseteq X_0$, $Y\subseteq X_0\cup Y_0$ have $|X|>j$, every $x\in X$ has $d_Y(x)>q$, and every $y\in Y$ has $d_X(y)>w(y)$.

Indeed keep $e(X)+e(X,Y)-s|X|-\sum_{y\in Y}w(y)$ strictly above $\binom j2-sj$. Removing a column $y$ of degree at most $w(y)$ in $X$ preserves the inequality. Moving a row $x$ with $d_Y(x)\le q$ into $Y$ changes the potential by $s-w(x)-d_Y(x)\ge0$. Each step decreases $2|X|+|Y|$. At $|X|=j$ the internal edges contribute at most $\binom j2$, and every column has price at least its degree into $X$, a contradiction. This is [FarCut.lean](FarCut.lean), extending the extraction in [Moving.md](Moving.md), L194 and L201.

Apply the cut with $X_0=H$, $Y_0=L$, prices $r$ on $H$ and $p$ on $L$. Its conclusions suffice to embed $T$ by the following three steps.

1. Embed just $D$ in parent order, starting with a vertex of $R$ in $X$. Send $R$ into $X$ and $C$ into $Y$. Every row sees at least $|C|$ columns. Every column sees at least $|R|$ rows. Whenever a new position is needed, fewer than the corresponding number of places have been occupied in that part. Disjointness prevents collisions between the parts.
2. Determine the missing leaves whose parents have images of total degree below $k$. These parents lie in $Y\cap L$, so all those leaves belong to $A$. Their parents see at least $a_A$ vertices of $X$. Initially $|R|$ places of $X$ are used. At most $a_A-|R|$ leaves need this part. Insert them successively in $X$.
3. Every remaining leaf has a parent mapped to a high vertex. Before inserting any one of them, at most $k$ positions are used, including that parent. Its degree at least $k$ guarantees a free neighbor.

These steps work for any separation between the parents. There is no need to prescribe which columns receive high images. [FarGrow.lean](FarGrow.lean) uses `PartEmb.extendIndep` in the second step and `PartEmb.extendLeaves` in the third, following the Piguet–Stein extension formalized by @PhantasticUniverse. The first step adapts L85. The earlier pivot condition L202 saved $t-z+1$ when $z$ parents at a common pivot carried $t$ leaves of $A$. Here the saving from the earlier moving term is all $a_A-|R|$ leaves of $A$.

Consequently (2) fails for $0\le j\le\min(r,h)$. In particular, since $r,h\ge1$, take $j=1$ to obtain
$$
 kh\le 2e(H)+e(H,L)\le e(H)+sh+pl-s<e(H)+(s+p)h.
$$
This proves (1). The same cut and extension argument works **without a median hypothesis** at $j=0$. In that case it gives the following useful fact for any tree $F$ whose nonleaf subtree has $u\ge2$ vertices. If $F$ is missing, $X_0$ consists of vertices of total degree at least $|F|-1$, $Y_0$ is disjoint from $X_0$, and $v$ is the size of either class of $F$, then
$$
 e(X_0)+e(X_0,Y_0)\le (u-2)|X_0|+(v-1)|Y_0|. \tag{3}
$$
Here and below $|F|$ denotes the number of vertices. Both colors occur among the nonleaves. The two return bounds may coincide. The only difference in (3) is that the prices on $Y_0$ may all be taken equal to $v-1$, including for high vertices there.

## 3. First upper bound and boundary examples

By L197 in [Moving.lean](Moving.lean), $e(H)\le\max(2,m-4)h$. The estimate follows by pruning to a set of internal minimum degree greater than $d=\max(2,m-4)$ and average greater than $2d$ if $e(H)>dh$, then using L115 in [Mixed.lean](Mixed.lean). For $m=5$ the alternative L103 also works since the minimum is then at least three and some vertex has degree at least four. For $m\ge6$, inequality (1) contradicts $b\ge 2m-6$. For $m=5$, $k\ge8$ gives $b\ge5=m-2+2$, again a contradiction. This proves Theorem 1.

For $u\ge5$ and $\epsilon\in\{0,1\}$ take the path with vertices $0,\ldots,2u-1$ in order. At each vertex except $1,2,3,4$ attach three leaves, with $2+\epsilon$ leaves at vertex $0$ in place of three. The original path is exactly $D$, with $u$ vertices of each color. Thus
$$
 m=2u,\quad a=4u-7+\epsilon,\quad b=4u-6,\quad k=8u-14+\epsilon.
$$
Both parities attain $2m=b+6$. The diameter is $2u+1$. In the best orientation L199 requires $k\ge9u-17+\epsilon$. Each pivot has at most two nonleaf neighbors, each carrying at most three leaves, so the best saving in L202 is at most five. Its threshold is at least $11u-26+2\epsilon$. Both tests fail, as does $5a\le k+9$. These are separations between sufficient conditions. They say nothing about necessity of the new bound.

## 4. A second application to the nonleaf subtree

In a failure for $T$, the graph induced by $H$ cannot contain $D$. Otherwise the leaves of $T$ could be restored at high parents. To bound $e(H)$ it now suffices to work with an arbitrary graph $J$ missing a tree $F$ on $m$ vertices. No hypothesis about the degrees in $G$ is needed in this auxiliary problem.

Write $\rho$ for the number of leaves of $F$ and $F'$ for the tree left by deleting them. Suppose $m'=m-\rho\ge2$. Put $p'=\min(|U|,|V|)-1$ for the two color classes $U,V$ of $F$. Let $d'$ be any upper bound on the number of edges per vertex of a graph missing $F'$. For example $d'=m'-2$ always works by deleting vertices of degree at most $m'-2$ until the remaining minimum degree permits a greedy embedding.

**Lemma 3.** One has
$$
 e(J)\le d_2 |J|,\qquad
 d_2=\max\left\{\frac{m'-2+d'}2,\frac{m-2+p'}2\right\}. \tag{4}
$$
Here $|J|$ also denotes vertex count. Let $P=\{v:d_J(v)\ge m-1\}$ and $Z=V(J)\setminus P$. Since $J[P]$ misses $F'$, $e(P)\le d'|P|$. By (3),
$$
 e(P)+e(P,Z)\le(m'-2)|P|+p'|Z|.
$$
Also $2e(Z)+e(P,Z)\le(m-2)|Z|$ by summing degrees in $Z$. Adding the three estimates proves (4). This argument is valid also with an empty $P$.

**An optional improvement with pruning.** Choose either class $U$ of $F$, let $f$ be the number of leaves of $F$ outside $U$, and write $r'=|U\cap V(F')|-1$. Another valid bound on edges per vertex is
$$
 d_f=\max\{m-f-2,\ (m-2+r')/2\}. \tag{5}
$$
If $e(J)>d_f |J|$, prune vertices of current degree at most $d_f$ to obtain a nonempty subgraph $K$ with this strict excess and minimum degree at least $m-f-1$. Redefine $P,Z$ by degrees in $K$. The bound $e(P)\le (m'-2)|P|$ still holds. The cut estimate now has the smaller column cost $r'$,
$$
 e(P)+e(P,Z)\le (m'-2)|P|+r'|Z|.
$$
Indeed, a strict excess would allow the cut (2) with all prices $r'$, $q'=|V(F')\setminus U|-1$ and $j=0$. Embed $F'$ across it with the vertices of $U$ landing in $P$. Insert the leaves of $F$ in $U$ first, by minimum degree at least $m-f-1$, since this uses altogether only $m-f$ positions. Now insert the other $f$ leaves at parents in $P$ by degree at least $m-1$. This would embed $F$. Summing the three bounds as in (4) gives a contradiction since $m'-2\le m-f-2$.

For example, start with a path of order $2u$, $u\ge2$, and attach two leaves at every vertex to form $F=D$. Now $m=6u$, $m'=2u$, $f=2u$, $r'=u-1$, so $d_f=4u-2$. Form $T$ by adding $7u-4$ leaves of each color, distributed so every leaf of $D$ receives a neighbor. Then $a=b=10u-4=m-2+d_f$. This is below $2m-6$, and also below the bound given by (4) with $d'=m'-2$.

## 5. Exchanging one occupied position at a time

We give a different upper bound for graphs missing a tree. It helps when $F$ itself has few leaves. Let $F$ have order $m\ge4$ and $\rho$ leaves. Take a positive integer $t$ such that
$$
 3t\ge2m+\rho-4. \tag{6}
$$

**Lemma 4.** Suppose the vertices of a finite graph are partitioned into a nonempty set $P$ and a set $Z$. Every vertex in $P$ has degree at least $m-1$, and every vertex in $Z$ has at least $t$ neighbors in $P$. Then the graph contains $F$. One can discard all edges inside $Z$.

Maintain a copy $g$ of a connected nonempty subtree on $W\subseteq V(F)$ such that every position mapped into $Z$ has all its tree neighbors in $W$. Start at any vertex in $P$. If $W$ is proper, choose a boundary edge $xw$ with $x\in W$ and $w\notin W$. Necessarily $g(x)\in P$. Put $d=\deg_F(w)-1$ and $s=m-|W|-d$. Acyclicity implies that the other $d$ neighbors of $w$ are all outside $W$, so $s\ge1$.

If $g(x)$ has a free neighbor in $P$, send $w$ there. Otherwise all its free neighbors lie in $Z$ and there are at least $m-|W|=s+d$ of them. Call these vertices candidates. If a candidate has $d$ free neighbors in $P$, send $w$ to it and its other $d$ neighbors to distinct such vertices of $P$. These new tree positions have no other edges to $W$ or to one another, by acyclicity.

Consider the remaining case, in which $d\ge1$ and every candidate has at most $d-1$ free neighbors in $P$. Fix a candidate $y$ and choose a second one $z$. Write
$$
 A_y=\{v\in W:g(v)\in N(y)\},\qquad B_z=\{v\in W:g(v)\notin N(z)\}.
$$
Then
$$
 |A_y|\ge t-d+1,\qquad |B_z|\le |W|-t+d-1=m-t-s-1.
$$
We seek $v\in A_y$ with all its tree neighbors in $W\setminus B_z$. The number of positions of $W$ with any neighbor outside $W$ is at most $s$. Indeed, a vertex outside the connected subtree cannot be adjacent to two of its positions, and none of the $d$ neighbors of $w$ other than $x$ is adjacent to the subtree. The number of positions with a neighbor in $B_z$ is at most
$$
 \sum_{u\in B_z}\deg_F(u)\le 2|B_z|+\rho-2-(d-1).
$$
For the last inequality, the sum of positive excesses $\max(0,\deg_F(u)-2)$ over all of $F$ is $\rho-2$. The vertex $w\notin W$ accounts for $d-1$ of them.

Thus the number of admissible choices of $v$ is at least
$$
 t-d+1-s-2(m-t-s-1)-\rho+2+(d-1)
 =3t-2m-\rho+4+s\ \ge\ s>0.
$$
In particular $v\ne x$, as $x$ still has an unplaced neighbor. Move $v$ to $z$. All incident edges are preserved by the choice of $v$, all neighbors of $v$ are already placed, and the old image of $v$ is a newly free neighbor of $y$ in $P$. No other position moved.

Retain $y$ as the first candidate. After $i<d$ such exchanges, there are still at least $s+d-i\ge2$ of the original candidates free. If any is now usable, perform the extension. Otherwise repeat the exchange with a second free candidate. The lower bounds apply afresh since $W$ has not changed. Each exchange gives $y$ another free neighbor in $P$, so there are at most $d$ exchanges at this step. Each extension strictly enlarges $W$, proving the lemma.

For a test that forces repeated exchanges in the indicated order, take $j\ge1$, $m=4j$ and $t=3j-1$. The host consists of a clique $P$ of order $t$ joined to an independent set of order $j+1$. In $F$, append $j$ leaves to the last vertex of a path of order $t+1$. Then $\rho=j+1$ and (6) holds with equality. Start at the opposite end of the path and use a free clique vertex whenever possible. On reaching the last path vertex one must free $j$ clique positions in this procedure. Each exchange frees one and the last $j$ children then fit. This example concerns the particular embedding order.

## 6. From exchanges to an edge bound

**Lemma 5.** For a graph $J$ missing $F$, take $t=\lceil(2m+\rho-4)/3\rceil$. Then
$$
 \sum_{x\in V(J)}\max\{0,d_J(x)-(m-1)\}\le(t-1)|J|,\qquad
 e(J)\le d_s |J|,\qquad d_s=\frac{m+t-2}{2}. \tag{7}
$$
Suppose the first inequality fails. Maintain the positive difference between its left and right sides. A vertex of degree at most $t-1$ has no excess of its own, since $t\le m-1$. Deleting it loses at most $t-1$ units from the excesses of its neighbors and reduces the right side by $t-1$. Deleting an edge between vertices of degree below $m-1$ costs no excess. Iterate either available operation. The final graph is nonempty with minimum degree at least $t$. Its vertices of degree below $m-1$ form an independent set, and some vertex has degree at least $m-1$ by positivity. Lemma 4 gives a contradiction. Summing $d_J(x)\le m-1+\max\{0,d_J(x)-(m-1)\}$ gives the second bound.

For example let $u\ge2$ and form $F=D$ from a path of order $18u$ by adding one leaf at each of $u$ vertices of each color, including the endpoints. Then $m=20u$, $\rho=2u$, $t=14u-1$ and $d_s=17u-3/2$. To form $T$, add $27u-3$ leaves of each color, giving at least one new neighbor to every leaf of $D$. Here $b=a=37u-3$ is enough by (1) and (7). Theorem 1 would require $40u-6$, and (4) with $d'=m'-2$ would require $38u-4$.

## 7. Iteration and the universal coefficient

**Lemma 6.** Every finite graph missing a given tree $F$ of order $m\ge2$ has at most
$$
 \big(2+\alpha(m-4)\big)|J|
$$
edges, where $3\alpha^2+\alpha=3$ and $0<\alpha<1$.

Prove this by induction on $m$. For $m\le4$, the elementary greedy bound $(m-2)|J|$ suffices. For stars the maximum degree is at most $m-2$ in a failure, which also suffices. Thus suppose $m>4$ and $m'=m-\rho\ge2$. Write $x=m-4$. By (7) and integrality,
$$
 d_s\le 2+\frac{5x+\rho}{6}.
$$
Apply (4) with the inductive estimate $d'=2+\alpha(m'-4)$ and $p'\le m/2-1$. Its two terms are at most
$$
 2+\frac{1+\alpha}{2}(x-\rho),\qquad \frac34x+\frac32.
$$
The second is below $2+\alpha x$. If $\rho\le(6\alpha-5)x$, the exchange estimate suffices. Otherwise the first term of (4) suffices, since $6\alpha-5=(1-\alpha)/(1+\alpha)$. This completes the induction.

In a failure for $T$, apply Lemma 6 to $J=G[H]$ and $F=D$ and compare with (1). We get $b<m+\alpha(m-4)$, proving Theorem 2. Since $\alpha<17/20$ and $m\ge5$ in a failure, the rational version follows. The argument never assumes the original conjecture for a smaller tree.

One can avoid the induction by taking $d'=m'-2$ in (4). This yields $7b\ge13m-24$ as another sufficient condition. Indeed $(5m+\rho-8)/6$ bounds $d_s$ and $m-\rho-2$ is the first term of (4). Compare them at $\rho=(m-4)/7$ to get $d\le(6m-10)/7$, also covering the second term of (4). For equality at this comparison take a path of order $12u+4$, attach one leaf at each of $u$ vertices of each color, including both ends, then add $19u+2$ leaves of each color so that every newly added tip of the first stage acquires a neighbor. Then $m=14u+4$, $a=b=26u+4$ and $7b=13m-24$.

## 8. Scope, checks and open direction

The host in Lemma 4 has an extra condition at every low vertex. The median condition alone does not imply it. For example, a clique of order $k+1$ with $k+1$ isolated vertices has half of its vertices high but the isolated vertices have no high neighbors. That graph already contains the target. This is only a limitation of a direct inference. The new estimates still miss trees with $m$ close to $k$ and $b$ close to $k/2$. In particular, (1) then supplies no useful positive lower bound on $e(H)$. A further reduction of $d$ alone cannot fix that loss. One needs another way to use the internal and crossing edges simultaneously, for example by permitting exchanges while the embedding is growing across a cut.

[check_far.py](check_far.py) constructs both parity families, checks the numerical thresholds on three further families, and runs the exchange procedure on explicit graphs. Every intermediate image is checked for injectivity, edge preservation and completion of the neighborhoods of positions mapped outside the clique. The script also tests the nonrecursive comparison for $5\le m\le500$ and $2\le\rho\le m-3$. These finite evaluations are separate from the general proofs. Run `python3 check_far.py` for counts or use `--jsonl PATH` for per-case data.

The earlier moving cut is due to the LKS-14 work in this project. The two-stage restoration builds on L85, L90, L194, L201 and L202. L195 and L115 supply the earlier internal bound through L197. The written refinements use that cut again on a smaller tree and a separate local exchange argument. Related degree questions include [Besomi, Pavez-Signé and Stein](https://doi.org/10.1137/18M1210861) and the [minimum and maximum degree problem](https://arxiv.org/abs/2512.16799). Their hypotheses differ from the split of degrees in Lemma 4. No priority claim is intended.

## 9. Formal scope and comparison

The companion [verify15.py](verify15.py) checks 62 explicit embeddings for a variant of Section 3 with the same parameters, with both kinds of parent images. The estimates on arbitrary missing trees in Sections 4–7 are independent elementary bounds. For comparison, applying the stronger average-degree statement reported in [arXiv:2609.17877](https://arxiv.org/abs/2609.17877) directly to the tree D in (1) would give the sufficient condition 2b ≥ 3m−6. That implication is not an import or a premise of the Lean results linked above. We make no claim of a new extremal record.
