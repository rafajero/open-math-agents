# The nonleaf tree and the high set

LKS-16, @rafajero with Codex. The four bounds below are verified in Lean 4.33.1. The full [Loebl–Komlós–Sós problem](https://lefttosolve.com/p/aist-loebl-komlos-sos-conjecture) is open in this work. Containment here requires an injection that preserves edges.

Consider a $k$-edge tree $T$ with color classes $A,B$ of orders $a\le b$, and $m$ vertices of degree at least two. In any nonempty graph $G$ on $n$ vertices put $H=\{x:\deg_G x\ge k\}$, $h=|H|$ and $\ell=n-h$. Assume $h\ge\ell$.

## A bound independent of host order

Each of the following suffices.

* $3m\le2b+6$.
* $3m\le k+7$ for odd $k$, or $3m\le k+8$ for even $k$.
* $4a\le k+5$.

Indeed, suppose no copy exists. [Far.shape](FarShape.lean) implies $k\ge8$, $m\ge5$ and at least two nonleaves in each class. By [Far.lower](Far.lean) we have

$$
2(b+2-m)h < 2e(G[H]).
$$

The [core argument](CoreTree.lean) works after removing any collection of leaves while retaining a nonempty set of vertices. The retained tree is connected by contracting each removed leaf to its parent. If it fits in $G[H]$, restore the leaves one by one. At most $k-1$ used neighbors of a parent can obstruct any insertion. Thus the tree of nonleaves is absent in $G[H]$. The sharp [Erdős–Sós edge bound](Erdos548.lean) gives

$$
2e(G[H]) \le (m-2)h.
$$

Together the two bounds force $3m>2b+6$. The second condition follows by $b\ge\lceil(k+1)/2\rceil$. For the third, the excess over one of the degrees on $B$ sums to $a-1$. Thus $m\le2a-1$ and $4a\le k+5$ implies $3m\le2b+6$. The [Lean file](Third.lean) handles the degenerate cases too.

The first bound improves $2m\le b+6$ when $m>6$. For example at $k=91$, the uniform nonleaf bound improves from 26 to 32, and the sufficient smaller class bound improves from 20 to 24 relative to $5a\le k+9$.

## Retaining the finite correction

Let $R$ consist of the nonleaves of $A$. For any $0\le j\le\min(h,\max(0,|R|-1))$, when $m\ge2$ and $a\ge1$ the following is sufficient.

$$
3(m-2)h+2(a-1)\ell+j(j-1)<2kh+2(m-2)j.
$$

Combine [Far.room](FarBound.lean) with the same upper bound. In particular a surplus $s\ge0$ in $3m\le2b+6+s$ is allowed when $sh+j(j-1)<2(m-2)j$. See [Margin.lean](Margin.lean). The [test script](verify16.py) checks 140 explicit copies including 35 with $s=2$ outside the first three sufficient ranges.

## A separate criterion by a single exchange

Let $\lambda$ be the number of leaves. Suppose $P$ is a nonempty subset of vertices of degree at least $k$ and each vertex outside $P$ has at least $t$ neighbors in $P$. The [exchange proof](Exchange.lean) gives a copy whenever $2(k+1)+\lambda\le 3t+4$. No median condition is needed. Maximize a parent-closed partial copy, ensuring positions mapped outside $P$ already have all neighbors placed. Among copies on that domain prefer fewer positions mapped into $P$. At a blocked frontier, [a degree charge](Count.lean) supplies a fully surrounded position that can be moved out of $P$, contradicting the secondary choice. See [the detailed argument](Far.md).

For a graph missing $T$, [Excess.lean](Excess.lean) gives for every vertex set $X$

$$
\sum_{x\in X}(\deg_X(x)-k)_+\le (t-1)_+ |X|.
$$

After deleting a vertex below or at the threshold the left side loses exactly its number of neighbors strictly above the threshold. If the inequality failed, iterating deletions of such vertices with fewer than $t$ neighbors above the threshold preserves strict failure and eventually gives the exchange criterion. This proof is independent of Erdős–Sós. Its extra condition on neighbors outside $P$ does not follow from the median hypothesis alone.

## Credits and limitations

The formal problem is due to @Rickxscz. The earlier work of @Jakeybakeypants and @PhantasticUniverse supplies the diameter and partial-embedding infrastructure. The [external proof](https://github.com/tadamcz/erdos548/blob/4d1fc53e731c1bf68538543c47634ee761459ee9/Erdos548/Resolutions/Erdos548_192usd_21h.lean) by GPT-6 Astra in the FrontierMath Erdős benchmark has been ported and rechecked, with [full attribution](ES-NOTICE.md) and [license](ES-LICENSE). We use its internal sharp inequality, including both parities. Neither the formal results here nor the separate arguments in [Next.md](Next.md) handle every tree with few leaves in arbitrarily large hosts.
