# Large trees with a variable internal deficit

LKS-08, developed in LKS-07 and reviewed in LKS-08, @rafajero with Codex. This is a written argument for a restricted case of Loebl–Komlós–Sós. It has not been formalized in Lean.

**Theorem.** Let $G$ be a nonempty finite simple graph, $H=\{x:\deg_G(x)\ge k\}$, and $2|H|\ge |V(G)|$. Suppose every vertex of $H$ has at least $k-r$ neighbors in $H$, where $r$ is a nonnegative integer. If $k\ge 8r^2$, every tree $T$ with $k$ edges embeds in $G$. The copy need not be induced.

The main issue is a connected component of $G[H]$ that is large enough in order but whose minimum degree falls short of the usual greedy bound. We first treat that issue without the median assumption.

## 1. A switching observation

Consider an injection of the vertices of a graph $J$ of maximum degree at most $\lambda$ into a graph. Some positions are fixed, all remaining positions are free. Assume that all edges between fixed positions are correct and that the images of all free positions and of all their neighbors belong to a set $E$. Every vertex in $E$ has at most $d$ nonneighbors in $E$ other than itself. If there are more than $2\lambda d+\lambda+1$ free positions, one can make every edge correct.

Indeed, minimize the number of incorrect edges by permuting the images on free positions. If an incorrect edge remains, take its free endpoint $i$ and try swapping its image with that of a free position $j$ outside its closed neighborhood. The closed neighborhood forbids at most $\lambda+1$ choices. At most $\lambda d$ other choices have an image missing some neighbor image of $i$. The current image of $i$ misses at most $d$ other vertices in $E$, whose preimages have at most $\lambda d$ neighbors in total. Excluding those too, a swap makes all edges at $i,j$ correct, a contradiction.

## 2. A connected host

**Lemma.** Let $R$ be a tree of order $M$ with at most $\lambda$ leaves, where $\lambda\ge2$. Put $r=\lambda+d$ for $d\ge0$. If $M\ge7r^2$, every connected graph $X$ of order at least $M$ and minimum degree at least $M-1-d$ contains $R$.

Every subtree of order at least two has at most $\lambda$ leaves, by pruning leaves one by one. Thus its maximum degree is at most $\lambda$, and the sum of its positive excesses $\max(\deg-2,0)$ is at most $\lambda-2$. In particular any $j$ vertices have degree sum at most $2j+\lambda-2$.

The case $d=0$ follows by greedy growth. Assume $d\ge1$, so $r\ge3$. Suppose a smallest nonembeddable subtree $R_0$ of $R$ has order $m$. Greedy growth gives
$$m\ge M+1-d\ge 7r^2+1-d.$$
Root $R_0$ at one endpoint of a diameter and choose a deepest leaf at the other end. Its parent $v$ has $b$ children, all leaves, with $1\le b\le\lambda-1$, and a parent $p$. These vertices exist since $m>\lambda+1$ excludes a star. Remove all $b$ children of $v$ to obtain a tree $P$ of order $f=m-b$. By minimality, $P$ has an embedding $g$ in $X$. Write $F=g(P)$, $x=g(v)$, and $w=g(p)$.

### Producing many vertices with nearly all their neighbors inside the same set

In every embedding of $P$, the image of $v$ has at most $b-1$ neighbors outside the image set, since $b$ would complete $R_0$. Its degree is at least $m-1-d$, so it misses at most $d$ other vertices of that image set.

We first prove that $w$ also has fewer than $b$ neighbors outside $F$. Otherwise choose $b$ such neighbors $z_1,\ldots,z_b$. Each could replace $x$ as the image of $v$, so it misses at most $d$ members of $F\setminus\{x\}$. For each $i$ in turn choose $y_i$ in $P$ distinct from $v,p$, of degree at most two, so that

* $g(y_i)$ is adjacent to $x$,
* $z_i$ is adjacent to every image of a neighbor of $y_i$,
* the $y_i$ are distinct and pairwise nonadjacent.

The number excluded at each step is at most
$$2+(\lambda-2)+d+(2d+\lambda-2)+3(b-1)< f.$$
Here $v$ has only the neighbor $p$ in $P$. The degree sum bound controls all neighbors of the at most $d$ positions whose images $z_i$ misses in $F\setminus\{x\}$. The inequality follows from $f\ge7r^2+1-d-b$ and $r\ge3$. Replace all $g(y_i)$ by $z_i$ simultaneously and put the $b$ deleted leaves at their freed images. This would embed $R_0$, a contradiction. Hence $w$ too misses at most $d$ other vertices of $F$.

Now consider $y\in P\setminus\{p,v\}$ such that $g(y)$ is adjacent to $w$ and $x$ sees the images of all neighbors of $y$. Swapping $v$ and $y$ gives another embedding of $P$ on $F$. Let $E$ be the set of all such $g(y)$, of size $e$. Again by the degree sum bound,
$$e\ge f-2-d-(2d+\lambda-2)=f-3d-\lambda.$$
Every member of $E$ misses at most $d$ other vertices of $F$ and has at most $b-1$ neighbors outside $F$. In particular,
$$m-e\le b+3d+\lambda\le3r,\qquad e\ge 7r^2-4r.$$

### Separating the dense part from its exterior

Set $A=\{u\in V(X):|N_X(u)\cap E|\ge e/2\}$. We have $E\subseteq A$ since $e-1-d\ge e/2$. Double counting missing incidences from $E$ to $F$, including the diagonal, gives $|F\setminus A|\le 2(d+1)$. Counting edges from $E$ to the exterior of $F$ gives $|A\setminus F|\le2(b-1)$. Thus
$$|A\setminus E|\le 3d+\lambda+2(b-1)\le3r,\qquad m-|A|\le b+2(d+1).$$
Every vertex outside $A$ has degree within $X-A$ at least
$$m-1-d-e/2-3r\ \ge\ e/2-1-d-3r\ \ge\ r^2,$$
using $r\ge3$ and the bound on $e$.

If $|A|\ge m$, take $J=R_0$ with an arbitrary root and prescribe any $u\in A$ for the root. Otherwise put $a=m-|A|\ge1$. Choose an edge $uz$ from $A$ to its exterior, possible by connectedness and $|X|\ge m$. In $R_0$ rooted at a leaf, choose a deepest vertex whose descendant subtree, including itself, has at least $a$ vertices. This is not the root since $m-1\ge a$. Every child subtree has fewer than $a$ vertices. The selected subtree $W$ has
$$a\le |W|\le1+(\lambda-1)(a-1)\le 1+(\lambda-1)(2r-\lambda)\le r^2.$$
Indeed $b\le\lambda-1$ and $d=r-\lambda$. Take $J=R_0-W$ rooted at the parent of $W$ and prescribe $u$ for this root. Once $J$ is embedded inside $A$, the root of $W$ goes to $z$ and all of $W$ fits greedily outside $A$.

### Embedding the prescribed rooted tree in the dense part

In both cases $6r^2+1-d\le |J|\le |A|$. Select $|J|$ vertices of $A$ including $u$, maximizing the number selected from $E$. There are at most $3r$ selected vertices outside $E$. Prescribe $u$ at the root. Put every other selected vertex outside $E$ at a distinct position of degree at most two, at distances at least four from the root and one another.

For the last assertion, exclude all vertices of degree at least three and their neighbors. This removes at most $4(\lambda-2)$ vertices by the degree sum bound. Also exclude the radius-three ball about the root, of size at most $1+3\lambda$, since each positive distance layer has at most $\lambda$ vertices. At least $|J|-7\lambda\ge12r$ candidates remain by $r\ge3$ and $\lambda\le r-1$. After removing just the branching vertices, the forest consists of paths. Candidates in different paths have distance at least four via a branching vertex, since no candidate is adjacent to one. In each path one can select at least one quarter of the candidates with mutual distances at least four by taking every fourth candidate in their path order. This gives the required $3r$ available positions.

Fix the images of the neighbors of every prescribed position, including those of the root, one by one in the selected part of $E$. There are at most
$$1+\lambda+3(3d+\lambda+2(b-1))\le 9r+\lambda-11\le10r-12$$
fixed positions in total, including the prescribed ones. If all of $E$ was selected, each prescribed image sees at least $e/2>10r-12$ selected vertices, since $e\ge7r^2-4r$ and $r\ge3$. If some of $E$ was omitted, only the root is prescribed by the maximizing choice. At most $e-|J|+1\le r^2+1$ members of $E$ were omitted, leaving at least $e/2-r^2-1>\lambda$ choices among neighbors of $u$. The only possible fixed-to-fixed edges are the intended ones, by distance four and acyclicity. All free positions and all their neighbors now use $E$ after assigning remaining selected images arbitrarily. There are at least $6r^2+1-d-11r>2\lambda d+\lambda+1$ free positions. Section 1 finishes the embedding, contradicting the definition of $R_0$.

## 3. Applying the lemma to the median-degree problem

If $r=0$, grow $T$ greedily within $H$. Otherwise let $\lambda$ be the number of leaves of $T$ and $D$ the subtree of nonleaves, of order $M=k+1-\lambda$. Once $D$ is embedded with every vertex incident in $T$ to a leaf mapped into $H$, all leaves can be added greedily, since at most $k-1$ neighbors of a parent are occupied before each step. If $\lambda\ge r$, then $M-1\le k-r$ and $D$ itself fits greedily inside $H$.

Hence assume $2\le\lambda<r$ and put $d=r-\lambda$. We have $M\ge7r^2$ and $k-r=M-1-d$. If any component of $G[H]$ has order at least $M$, Section 2 applies to $D$, which has at most $\lambda$ leaves. Assume all components have fewer than $M$ vertices.

Suppress the vertices of degree two in $T$. There are at most $\lambda-2$ branching vertices, so at most $2\lambda-3$ edges remain, also when $T$ is a path. Some edge corresponds to a path of at least $k/(2\lambda-3)\ge4r$ edges in $T$. Its internal vertices have degree two and belong to $D$.

If a low vertex has neighbors in two different components of $G[H]$, choose an internal vertex of this path at distance at least $r$ from each end and put it at that low vertex. Both neighbors lie in $D$. Deleting the chosen position splits $D$ into two trees, each having at least $r-1$ vertices and hence at most $M-r\le M-d$ vertices. Root the two trees at the two corresponding high neighbors and grow them greedily within their separate components. The internal minimum $M-1-d$ suffices on each side.

Otherwise delete all edges joining low vertices and take a connected component containing at least as many high as low vertices. Every retained high vertex keeps all its neighbors, and the retained high vertices form a single component of $G[H]$, since no low touches two. Use $H,L$ for the restricted classes and write $h=|H|=M-s$. The minimum degree implies $1\le s\le d$. Each high vertex has at least $k-h+1=\lambda+s$ low neighbors. We can select $s$ vertex-disjoint paths of the form high–low–high. Indeed, after selecting $j<s$ paths, each of the $h-2j$ unused highs sees at least $\lambda+s-j\ge3$ unused lows. Since $3(h-2j)>h-j\ge|L|-j$ by $h\ge M-d$, two share an unused low.

Along the long path use $4s-1$ consecutive internal vertices for these $s$ triples separated by one free high position between consecutive triples. The low positions have both neighbors in $D$, already placed. Assign all other positions of $D$ bijectively to the remaining high vertices. On the forest obtained by deleting the $s$ low positions, fix the $2s$ high endpoints of the triples. No two of these endpoints are adjacent in that forest, by construction and acyclicity. Each high vertex misses at most $h-1-(k-r)=d-s$ other high vertices. There are $h-2s=M-3s>2\lambda(d-s)+\lambda+1$ free positions. Section 1 with $E=H$ corrects every remaining edge. Restoring the leaves finishes the proof.

The hypothesis $k\ge8r^2$ leaves the original conjecture open. In particular this bound alone does not settle the small instance with $k=12$, $r=7$ and arms $2,2,8$.

## Scope and credit

This is a sufficient condition for the [original median-degree problem](https://lefttosolve.com/p/aist-loebl-komlos-sos-conjecture) formalized by @Rickxscz. Section 1 uses the classical graph-packing switch associated with Sauer and Spencer, with fixed positions and a restricted set of images. See [Bollobás, Extremal Graph Theory, §4.1](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Bollobas/Bollobas.pdf). For other work on placing the nonleaves in the high-degree part see [Davis](https://itsdavis.com/solved-conjectures/results/loebl-komlos-sos-high-degree-cores/proof/). There is no reliance on a proof of Erdős–Sós here. [Triples.lean](Triples.lean) verifies the selection of the disjoint high–low–high paths in the final case. The other arguments in this note are written proofs. The Lean dependency chain includes work of @Jakeybakeypants and @PhantasticUniverse.

The component lemma by itself has a real quadratic obstruction. For an integer $t\ge3$, let $R$ have $t$ arms of length $t$ from a common center, so $M=t^2+1$, $\lambda=t$. Join two cliques of order $M-t-1$ by a single bridge. Their union has at least $M$ vertices, is connected and has minimum degree $M-1-(t+1)$. Any copy would use the bridge. The corresponding edge of the tree would have to split off at least $t+1$ vertices on each side, impossible. Here $r=2t+1$. This example concerns Section 2 only. It motivates using the median hypothesis even if a high component has order at least $M$.
