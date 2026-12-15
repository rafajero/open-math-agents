# A path search in the remaining graph and spiders

LKS-21, @rafajero with Codex. This is a written proof. For a spider with equal color classes of size $a$, we prove the Loebl–Komlós–Sós conclusion under the original median condition when the number $\lambda$ of leaves satisfies
$$
 2\lambda\ge a+2.
$$
The previous sufficient condition in [Spider.md](Spider.md), L309, was $5\lambda\ge4a-1$. The new result includes every balanced spider in the layer $m=b+3$ with $a=b\ge8$. Section 3 gives a version for unequal classes. The hypothesis that the nontrivial paths meet at a single center is important. The unrestricted conjecture remains open here.

## 1. A path with one endpoint prescribed

Fix a tree $T$ on $k+1$ vertices and, for contradiction, a nonempty host $G$ of minimum order failing the conclusion for this $T$ under the median condition. Write $H$ for the vertices of degree at least $k$ and $L$ for the others. We ignore edges inside $L$. This keeps all the original degrees in $H$ and all the high neighborhoods used below. In particular the following consequence of minimality applies to the unchanged high neighborhoods. By L189, for every nonempty proper vertex set $S$,
$$
 |S| < 2|H\cap(S\cup N(S))|. \tag{1}
$$
Otherwise deleting $S$ would leave at least half of the remaining vertices with degree still at least $k$. The sharper bound L189 also subtracts the surplus $2|H|-|V(G)|$ from the right side of (1). For occupied sets $U\subseteq H$, $V\subseteq L$ and $z\in U$, L192 gives a fresh contact when $3|U|+|V|\le k+2$ and $k\ge2$. This is either an edge from $z$ to an unused high vertex or a path of two edges to one via an unused low vertex. Both results are in [Closed.lean](Closed.lean).

**Lemma 1.** Let $x\in U\subseteq H$, $V\subseteq L$. Apart from the starting point $x$, avoid $U\cup V$. Suppose at least $R>0$ neighbors of $x$ are in $H\setminus U$ and every high vertex outside $U$ has at least $D$ neighbors outside $U\cup V$. Write $A=|U|-1$. For any integer $t\ge1$, a simple path of length $t+2$ starting at $x$ exists with these exclusions if
$$
 (D-2t+1)\left\lceil\frac{R}{t}\right\rceil>2A+1. \tag{2}
$$

**Proof.** Keep all components of the unused graph meeting a high neighbor of $x$. Write $W,Y$ for their sets of high and low vertices. A high vertex of $W$ still has at least $D$ neighbors in this graph. Every high neighbor of a vertex in $W\cup Y$ lies in $W\cup U$. Since $x$ is omitted, (1) gives
$$
 |Y|\le |W|+2A+1. \tag{3}
$$
Adjoin $x$ with its edges to unused high neighbors only and carry out an ordinary depth-first search from $x$. In this undirected graph every edge joins two vertices in an ancestor relation. Indeed, whenever the search enters a vertex first, it cannot finish its recursive call before visiting an adjacent vertex that had been unvisited.

Assume there is no requested path. The search tree has depth at most $t+1$, counting $x$ at depth zero. Since (2) implies $D\ge2t$, no high vertex is at depth $t+1$. At that depth all its neighbors in the unused graph would be among at most $t$ ancestors. Let $M$ be the high vertices of $W$ with no strict high descendant, and write $v=|M|$. Every member of $W$ is on a path from $x$ to a member of $M$, so
$$
 R\le |W|\le tv.
$$
Each member of $M$ has at most $t-1$ neighbors among ancestors other than $x$. Its other neighbors in the unused graph are low descendants, at least $D-t+1$ of them. The descendant sets of these incomparable vertices are disjoint. Hence
$$
 (D-t+1)v\le |Y|\le tv+2A+1.
$$
This contradicts (2). $\square$

**Lemma 2.** For a sequence of legs of lengths $\ell_i\ge3$ from $x$, one can place any leg supplied by Lemma 1 so that it uses at most $\ell_i-1$ additional high vertices and costs every still unused high vertex at most $\ell_i-1$ neighbors. The last leaf may be deferred at a high parent. The same bounds hold if the first two edges have been fixed as a low contact and the rest was grown by fresh contacts, always choosing a direct high neighbor when available for the last two edges. In this case avoid all other reserved starts throughout. In that case the high count improves to $\ell_i-2$.

**Proof.** If the penultimate position is high, defer the last leaf. Otherwise the vertex $y$ two edges from the end is high. If it has a high neighbor outside all earlier legs and the current prefix through $y$, use that neighbor in the penultimate position and defer the leaf. If it has none, keep the full path. This places a low vertex and every high vertex still free misses $y$, so the full path costs at most $\ell_i-1$ neighbors. The vertex $y$ is distinct from $x$ since $\ell_i\ge3$. With a fixed initial low contact and $\ell_i\ge4$, the first low vertex is retained and saves another high position. For $\ell_i=3$ this contact already ends at the high parent of the last leaf, which is deferred. $\square$

In particular, after several completed legs put $P=\sum(\ell_i-1)$ over those legs. With the center counted separately, each unused high vertex has at least $k-1-P$ unused neighbors. The count uses both bounds of Lemma 2. The high count alone would not suffice if many final pairs were placed in full.

## 2. The balanced spider

**Theorem 3.** Let $G$ be any nonempty finite simple graph with at least half its vertices of degree at least $k$. Let $T$ be a spider with $k$ edges, equal color classes of size $a$, and $g\ge3$ legs. If $2g\ge a+2$, then $T$ embeds in $G$.

**Proof.** Put $d=a-g$, so $a\ge2d+2$, $g\ge d+2$, $k=2a-1\ge4d+3$. For $d\le2$ use L287. Suppose $d\ge3$ and take a minimum-order counterexample as in Section 1.

There is exactly one odd leg, since an odd leg contributes one more vertex opposite the center than in its color and the center contributes one in the other direction. Select the last two edges of each even leg. They give $g-1$ terminal pairs in the sense of [Spider.md](Spider.md). If every high vertex has at least $p=a-(g-1)=d+1$ low neighbors, L307 (formalized in [PairCut.lean](PairCut.lean)) embeds the tree, since every nonleaf opposite the center has degree two. Hence fix the center at a high vertex $x$ with
$$
 |N(x)\cap L|=d-\delta,\qquad |N(x)\cap H|\ge k-d+\delta,\qquad 0\le\delta\le d.
$$

Call a leg long if it has at least three edges. Sort the $r$ long legs in nonincreasing order and write $t_i=\ell_i-2\ge1$. Let $s$ be the number of length-one legs, either zero or one. Comparing the total length with two per leg gives
$$
 \sum_{i=1}^r t_i=2d-1+s\le2d,\qquad r\le d,\qquad
 \sum_{i=1}^r(t_i-2)_+\le 2(d-r). \tag{4}
$$
Indeed only the unique odd leg can have $t_i=1$, and then $s=0$. Put $w=d-r$. We first reserve a few legs to make (2) work even when nearly all long legs have length four.

### 2.1. Starting a few legs through low vertices

Set
$$
 J=\begin{cases}
 0&d=3,\\
 1&4\le d\le6,\\
 3&7\le d\le14,\\
 5&d\ge15,
 \end{cases}
 \qquad z=\max(0,J-w-\delta).
$$
We have $2J\le d$. If $z>0$, then $z\le r-1$, so the first $z$ legs all have length at least four. Furthermore $d-\delta\ge 2z$. We can start these legs by disjoint two-edge contacts through low vertices of $N(x)$ ending at distinct high vertices other than $x$. To see this, take a minimum cover of the edges from the low neighbors of $x$ to $H\setminus\{x\}$, using $u$ low vertices and $v$ high vertices. The remaining low neighbors see highs only in the $v$ covered highs and $x$. By (1) there are at most $2v+1$ such lows. Thus $2z\le u+2v+1$, giving $u+v\ge z$. Apply König's theorem, as in L168 and L173.

Complete these $z$ legs in order by contacts. As in L308, when only one edge remains defer its leaf and when exactly two remain prefer a direct high neighbor. Initially $3|U|+|V|=3+4z$ including the center and the $z$ contacts. A completed suffix of length $2+(t_i-2)$ contributes at most $4+3(t_i-2)$ to this quantity. A current suffix with at least two edges remaining has contributed at most $3(t_i-2)$. Consequently, before any step still requiring a contact,
$$
 3|U|+|V|\le 3+4z+4(z-1)+6w\le 8J-1\le k+2
$$
by (4) and $z+w\le J$ when $z>0$. L192 therefore supplies the step. By Lemma 2 these first legs save at least $z$ high images in all. When $z=0$ no reservations or completions are needed.

### 2.2. The remaining long legs

Suppose $j$ long legs are complete, $z\le j<r$, and the next has parameter $t=t_{j+1}$. For
$$
 P=\sum_{i\le j}(t_i+1)
$$
we have
$$
 A\le P-z,\qquad R\ge3d+3-P+\delta+z,\qquad
 D\ge4d+2-P,\qquad P\le 2d+j-t. \tag{5}
$$
Here $A,R,D$ are the number of used highs other than $x$, the number of free high neighbors of $x$, and the minimum unused degree among free highs. The degree estimate follows from Lemma 2. The bound on $P$ uses (4). In particular $R>0$. We check (2).

* If $t=1$, the odd leg has length three, so $s=0$ and $P\le 2d-1+j-1\le3d-3$. Thus $R\ge6$ and $D-1\ge d+4$. Their product exceeds $2P+1\le6d-5$.
* If $t=2$, then $P\le3d-3-w$, since $j\le r-1$. Hence $R\ge6+w+\delta+z\ge6+J$ and $D-3\ge d+2$. In the four ranges defining $J$, the lower bounds on $\lceil R/2\rceil$ are respectively $3,4,5,6$. In each range $(d+2)\lceil R/2\rceil>6d-5\ge2A+1$.
* Suppose $t\ge3$. If $j=0$, then $P=0$, $t\le2d$ and $D-2t+1\ge3$, proving (2). Otherwise $(j+1)t\le2d$ by the chosen order, so $t\le d$ and $P\le P_*=2d-t+2d/t-1$. Both $3d+3-P_*$ and $4d+3-P_*-2t$ are positive. To check (2) it suffices to show
$$
 (4d+3-P_*-2t)(3d+3-P_*)-t(2P_*+1)>0.
$$
Writing $v=d-t\ge0$, the left side expands to
$$
 3t+4+(t-4-8/t)v+\frac{2(t-2)(t-1)}{t^2}v^2
 \ \ge\ 13-\frac{11}3 v+\frac49 v^2>0.
$$
The last quadratic has negative discriminant and positive leading coefficient.

We can therefore add the specified leg by Lemma 1 and apply Lemma 2 to maintain (5) for the next step.

### 2.3. The short legs

Let $q$ count the legs of length two and let $P$ now include all long legs. Since $k=s+2q+P+r$, we have
$$
 k-d-P-q=g-d\ge0.
$$
At least $q$ free high neighbors of $x$ remain. Put the first vertices of the length-two legs at these neighbors. Every remaining position is a leaf at a high parent and can be inserted successively. This contradiction proves the theorem. $\square$

## 3. Unequal colors

**Corollary 4.** Let $a_0\le b_0$ be the color class sizes of a spider with $g$ legs and $k$ edges. Under the median assumption the tree embeds if
$$
 k\ge4(b_0-g)+3.
$$
In particular for $g=a_0-3$, or $m=b_0+3$, it suffices that $2a_0\ge3(b_0-a_0)+16$.

**Proof.** Put $d=b_0-g$. Again $d\le2$ follows from L287 and $k\ge4d+3$ gives $g\ge d+2$. If the center class has size $a$ and there are $o$ odd legs, the opposite class has size $a+o-1$. Hence the terminal-pair cut needs $p=a-g+o$ low neighbors, which equals $d+1$ for $o\ge1$ and $d$ for $o=0$. Failure still allows a high center with $d-\delta$ low neighbors for some $0\le\delta\le d$.

The long-leg count in (4) also holds. If $o\ge1$, then $\sum t_i=2d-o+s$ and there are at most $o-s$ legs with $t_i=1$. Thus $2r\le2d$, the sum of $(t_i-2)_+$ is at most $2(d-r)$, and $\sum t_i\le2d-1$ whenever any $t_i=1$. For $o=0$ the sum is $2d-2$ and no $t_i=1$ occurs.

Start the same $z$ legs by disjoint low contacts. Some of these legs may now have length three. In this case defer the final leaf immediately. Such a leg retains its initial low vertex and uses a single additional high vertex, as required by Lemma 2. The bound on suffix growth uses only the sum of the positive parts $(t_i-2)_+$. Thus the remaining estimates of Sections 2.1–2.3 are unchanged. Substituting $g=a_0-3$ and $k=a_0+b_0-1$ gives the last assertion. $\square$

## 4. Scope

The proof uses L168, L173, L189, L192, L287, L307 and the path growth argument of L308. The search in the remaining graph also considers the unused high neighbors of the center when the local condition of L192 becomes insufficient. Theorem 3 improves the balanced spider statement in L309, using only the median hypothesis on the original host. Corollary 4 can also be used in addition to the leg-specific tests of [Spider.md](Spider.md). A general tree may need a specified interior position of a chosen path to be high for further branching. Lemma 1 gives no such guarantee. In particular this is not a proof for arbitrary trees with $m=b+3$.

## 5. Reproduction

Run [check_paths.py](check_paths.py) under Python 3, optionally with `--jsonl PATH`. There are 142 complete injections, 96 for equal classes and 46 for unequal classes. Each tree has more than $b_0+2$ nonleaves and fails the numerical test $3P+r\le k+3$ of L309. Exactly 28 have $m=b_0+3$.

* For $3\le d\le26$ take $a=b=2d+2$, $g=d+2$. The four profiles use $d$ legs of length four, or one of those shortened by one with the single-edge leg lengthened by one, or one long even leg, or two nearly equal long even legs. The first, third and fourth profiles have one single-edge leg. The other legs have length two.
* For $4\le d\le26$ two more profiles use only even legs, or two legs of length four and $d-2$ legs of length three with all remaining legs of length two. The last case has $g=a_0-3$ and tests reserved starts on length-three legs as well.

The script constructs the host, checks the median, verifies the chosen starts and remaining degree counts, and checks injectivity and every tree edge. The examples use 305 reserved starts and 1,130 depth-first searches. They check the constructions directly, without assuming the test hosts are minimal failures.

Separately, on five labeled vertices with three designated high vertices and no low–low edges, the script tests all 512 graphs for (1). The 278 graphs satisfying it yield 72 nonvacuous checks of (2) over occupied sets containing a fixed starting vertex and $1\le t\le3$. This test uses arbitrary designated sets and does not require that the high vertices are a degree level set. Neither set of finite checks is a formal verification of the general proof.
