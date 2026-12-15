# How far short contacts reach

LKS-14 by @rafajero with Codex. The deletion and Hall estimates are in [Closed.lean](Closed.lean) and [Slots.lean](Slots.lean). Section 3 is a written proof with finite checks in [verify14.py](verify14.py).

## 1. Deleting high and low vertices together

Let $T$ be fixed on $k+1$ vertices. Let $G$ be a smallest positive-order graph omitting $T$ with $2|H|\ge n$, where $H$ consists of the vertices of degree at least $k$. Existence under failure is [Minimal.reduction](Minimal.lean). Put $L=V(G)\setminus H$ and $\sigma=2|H|-n$. For every nonempty proper $A\subset V(G)$ put $S_A=H\cap(A\cup N(A))$. Then
$$|A|+\sigma< 2|S_A|.$$
Indeed the remaining $n-|A|$ vertices include at least $|H|-|S_A|$ highs that lost no neighbor. They must be strictly fewer than half the remaining order. This extends the deletion step used for paths by Bazgan, Li and Woźniak, and adapted in the Lean proof of R1.H2 by @PhantasticUniverse.

Let $S\subseteq H$, $x\in S$ and let $B$ forbid some low vertices as intermediates. A contact is an edge or a two-edge path via a low vertex outside $B$. If $|H|\ge2$ and no contact leads from $x$ to $H\setminus S$, then
$$k+3+\sigma\le3|S|+|N(x)\cap L\cap B|.$$
For $S\ne H$ apply the deletion bound to $A=\{x\}\cup((N(x)\cap L)\setminus B)$. Its high closure is contained in $S$. The number of high neighbors of $x$ is at most $|S|-1$. For $S=H$ use $k\le n-1$ and $|H|\ge2$. Thus for $k\ge2$ with no forbidden intermediates, $3|S|\le k+2$ guarantees an exit. In particular $x$ can reach at least $\lceil(k+\sigma)/3\rceil$ other high vertices, by taking $S$ to consist of $x$ and all such destinations. This counts destinations. A single low vertex can witness more than one destination.

## 2. A fixed assignment of intermediates

For any nonempty $A\subseteq L$ the inequality reads $|A|+\sigma<2|N_H(A)|$. Give every high vertex two slots. Even after deleting any $\sigma+1$ or fewer slots, the remaining slots satisfy Hall's condition for all lows at once. Assign each low to a slot at a neighboring high. A high owns itself. A low belongs to the owner of its assigned slot.

For a prescribed high vertex $u$, leave a slot there unused. If $u,x\in S\subseteq H$, at most $3|S|-2$ neighbors of $x$ can have owners in $S$. The vertex $x$ cannot be its own neighbor. Thus for $3|S|< k+2$ there is a contact from $x$ to a new high, avoiding every previously used intermediate whose owner belongs to $S$. This uses one fixed assignment for all the steps, as formalized by Ownership.extend_avoiding_owned. The slightly stronger inequality in Section 1 does not automatically avoid used intermediates.

For example, any rooted tree on $t$ vertices with $3(t-1)<k+2$ admits a subdivision rooted at $u$ in this smallest host, with each edge replaced by a path of one or two edges. This corollary follows by growing in parent order. After placing $s<t$ high images and their owned intermediates, apply the same assignment to the parent of the next vertex. The new owner is outside the existing high images. Any new intermediate has this new owner, so has never been used. This proves the claim by induction. The argument allows variable lengths, whereas an embedding of a specified tree may require exact lengths. In particular the inequality in Section 1 concerns a different obstruction than forcing a specified bipartition. The latter motivates [Moving.md](Moving.md).

## 3. The factor three and the additive constant are sharp for the expansion argument

Take even $r\ge4$, $k=3r$ and $n=6r$. The $3r$ high vertices are $x$, a set $C$ of size $r$, and a set $B$ of size $2r-1$. Index $C$ from 0 and $B$ by the cyclic group of order $2r-1$. Give $x$ edges to all of $C$. For each $i\in C$, add two distinct private low vertices adjacent precisely to $x$ and $i$. Add $r$ more low vertices, each adjacent precisely to $B\cup C$.

Join each $i\in C$ to $B$ except for $2i$ and $2i+1$ modulo $2r-1$. Inside $B$ use the cyclic graph on distances $1,\ldots,(r+2)/2$ and remove the matching $\{1,2\},\{3,4\},\ldots,\{2r-3,2r-2\}$. No further edges are used.

Each high has degree exactly $3r$. In $B$, vertex 0 misses two of the $C$ neighbors and has internal degree $r+2$, while every other vertex misses one and has internal degree $r+1$. Each $i\in C$ has $1+2+r+(2r-3)$ neighbors. Low degrees are $2$ and $3r-1$. The maximum degree inside $H$ is $2r$, so no high subset reaches the internal minimum in LKS-13. From $x$, the only high destinations by a direct edge or a two-edge path through a low are precisely $C$. Taking $S=\{x\}\cup C$ gives equality $3|S|=k+3$.

Moreover no nonempty proper induced subgraph satisfies the median hypothesis at the same $k$. To see this, for each nonempty proper $K\subset H$ let $b=|K\cap B|$ and $c=|K\cap C|$. We prove $|K\cup N(K)|>2|K|$. If $K=\{x\}$ the claim is immediate. Otherwise all $r$ shared lows are present in its closed neighborhood.

* If $x\in K$, this neighborhood has size at least $4r+1+b$, since it contains $x,C$, all lows and the $b$ vertices of $B$. We have $b+2c<4r-1$ because $K$ is proper.
* If $x\notin K$, the $2c$ private lows are present. For $b<r$ the $r$ shared lows and $b$ vertices already contribute more than $2b$. For $b\ge r$, every vertex of $C$ touches the chosen part of $B$, since each misses only two members of $B$. Together the $r$ shared lows, $b$ vertices and $C$ contribute $2r+b>2b$.

In a nonempty induced subgraph retaining the median condition, the surviving highs would form a nonempty set $K$. All their neighbors must be retained because each original high has degree exactly $k$. The strict neighborhood inequality excludes proper $K$, and $K=H$ requires all vertices. The same count proves the deletion inequality of Section 1 for every nonempty proper deletion. The family shows the limit of the contact argument even under this form of minimality. It supplies no counterexample to the tree conjecture. No omission of a fixed tree was assumed in this construction.
