# LKS-06 · The internal minimum k−6 and a variable deficit

Research note by @rafajero with Codex, 15 December 2026. **Written proof of a special case.** The Lean results in [DeficitSix.lean](DeficitSix.lean) cover the reductions, the rigidity lemmas and the first variable-deficit theorem below. The case analysis and the application of Eaton and Tiner are mathematical arguments outside Lean.

Let $G$ be a nonempty finite simple graph, $H=\{x:d_G(x)\ge k\}$, $L=V(G)\setminus H$, $h=|H|$, $l=|L|$. Assume $h\ge l$. A copy need only preserve edges.

**Theorem.** If $\delta(G[H])\ge k-6$, every tree $T$ with $k$ edges has a copy in $G$.

## 1. Reductions and a rule for one missing position

Suppose a copy is impossible. Delete edges inside $L$ and take a connected component with at least as many highs as lows. Use the same letters for the restrictions. This retains every degree of a retained high vertex and its degree inside $H$. By the path and diameter results in R1.H2 and the reduction in [FourSpare](FourSpare.lean) (Bridge.necessary), $k\ge8$, the diameter $d$ satisfies $6\le d\le k-2$, and the tree branches. In particular its number $\lambda$ of leaves is at least three. Let $D$ be the tree of nonleaves and $M=k+1-\lambda$ its order. Call a vertex clean if it belongs to $D$ and all its tree neighbors belong to $D$. Call an end of $D$ a tip.

Once $D$ is placed with all nonclean vertices high, the deleted leaves can be restored one at a time. Before a step the parent has at most $k-1$ occupied neighbors. The same observation applies if a tip is mapped low and all its attached leaves are already placed.

[Six.remaining](DeficitSix.lean) leaves only two possibilities.

* $\lambda=3$.
* $\lambda=4$, $9\le k\le11$, and no two distinct clean vertices have a common neighbor.

We will use [Eaton and Tiner, Ars Combinatoria 95 (2010), 373–382](https://digitalcommons.uri.edu/math_facpubs/115/). Applied to $G[H]$ and $D$, the minimum degree requirement $M-4$ holds since $\lambda\ge3$. Thus the average degree inside $H$ is at most $M-2$, or we already have the required copy. Summing total degrees over $H$ now yields
$$e(H,L)\ge (k-M+2)h=(\lambda+1)h.$$

A pair of nonempty sets $U\subseteq H,V\subseteq L$ has type $(a,b)$ if each vertex in $U$ sees at least $a$ vertices of $V$ and each in $V$ sees at least $b$ of $U$. By [Peel.core](HighCut.lean), such a pair exists if $e(H,L)>qh+pl-pq$, $q=a-1\le l$, $p=b-1\le h$. Indeed, peel vertices violating either minimum until a class reaches its threshold or no more peeling is possible. In the former case count at most $pq$ edges in the final threshold rectangle plus the corresponding linear costs (equivalently, bound a residual rectangle of sides $p,l'$ by $pl'$, or $h',q$ by $qh'$). We have $h\ge l\ge\lambda+1$. In particular type $(2,4)$ exists.

**Block rule.** For internal deficit $r$, put $c=k-r+1$ and $s=r-\lambda$. Use an independent set $S$ of clean vertices for which $K=S\cup N_T(S)$ is connected. Place $S$ low, its neighbors high. The edges of $K$ are all cross edges by acyclicity. A pair of type $(|S|,|N_T(S)|)$ suffices by greedy growth of the block from either class. After that all new vertices of $D$ have a high parent. If $|S|\ge s$, at most $c$ high positions in total are needed and the minimum $c-1$ suffices. This is the mechanism of [Piece.local_block](Mixed.lean).

**One short.** Now let $|S|=s-1$, so $D$ uses $c+1$ high positions. Take a tip $v$ outside $K$ with parent $a$. Any connected extension of the block avoiding $v$ and using highs for the extra positions can be completed greedily to $D-v$, using exactly $c$ highs. Put
$$C(x)=\{x\}\cup N_H(x),\qquad x=f(a).$$
In the absence of a copy the set of occupied highs must equal $C(x)$ and have size $c$. Otherwise an unused high neighbor takes $v$. If $v$ has only one attached leaf of $T$, every low neighbor $y$ of $x$ outside the chosen low images satisfies $N_H(y)\subseteq C(x)$. Otherwise put $v$ at $y$ and its leaf at a high outside $C(x)$. We call this the escape argument.

When $a$ is already fixed, write $C=C(x)$. Every high image in the partial placement belongs to $C$. If a high position $w$ in that placement has an unplaced neighbor $i$ in $D-v$, then $C(f(w))=C$. Any outside neighbor could take $i$ first and the placement would still extend to $D-v$, a contradiction. The lower bound on the internal degree gives equality. If $i$ has a further unplaced neighbor $j$ in $D-v$, every unused $z\in C$ satisfies $C(z)=C$ by placing $i$ there and applying the preceding observation. See Reserve.except_tip, Rigid.forced and Spread in DeficitSix.

For the rest of the proof $r=6$, so $c=k-5$. If all $z\in C$ have $C(z)=C$ and every low touching $C$ has all high neighbors in $C$, connectedness gives $H=C$. There are no low-low edges.

## 2. Four leaves

There is a low $y$ with at least five high neighbors. For $k=9$, $M=6,c=4$. There are at least two clean vertices since at most four vertices have an attached leaf. Pick one, $w$. Its degree is between two and four, and it is within distance two of a tip. Otherwise two different branches from it each contain at least three vertices. Put $w$ at $y$.

If a tip is adjacent to $w$, grow $D$ with that tip last. The first four high positions are available by the internal minimum and the degree of $y$, and the last one by the fifth neighbor of $y$. Otherwise reserve a tip at distance two and fix its parent at any $x\in N_H(y)$. With $S=\{w\}$, another neighbor of $w$ can use any member of $N_H(y)$ other than $x$. The remaining neighbors fit. Thus $C(x)$ contains at least five highs although it has size four.

For $k=10,11$ the only possibilities are a path $1,\ldots,M$ in $D$, with one attached leaf at each of $1,4,5,M$ up to reversal. Here is a finite classification procedure, reproduced by [verify6.py](verify6.py) with [verify5.py](verify5.py). Start from the one-vertex tree. At each order attach a leaf at every possible vertex of every retained tree. Retain one tree per word obtained by minimizing over roots the parenthesized concatenation of the sorted child words, with the empty concatenation at a leaf. Removing a leaf proves exhaustiveness by induction. Induction on the rooted trees proves the word test exact. The orders 11 and 12 give 235 and 551 trees respectively. Filtering by four leaves and absence of a common neighbor of two clean vertices leaves one word at each order, equal to the stated tree's word. The check at order 10 gives eight words, all handled above.

Put $3$ at $y$, $2$ at $x\in N_H(y)$, reserve $1$, and vary $4$ over the other high neighbors of $y$. Hence $N_H(y)\subseteq C(x)$. For any $z\in C(x)-\{x\}$ choose $4$ avoiding $z$. The chain $4,5,6$ proves $C(z)=C(x)$. Write $C=C(x)$. Every $z\in N_H(y)$ can serve as $2$ instead of $x$. For any other $z\in C$ put it at $M-1$ and reserve $M$ instead, using the clique for all remaining positions except the reserved tip. Escape, with $y$ already local to $C$, gives $H=C$. Each high now needs at least six low neighbors. Thus $6\le l\le h=c\le6$. Only $k=11$ is possible, with all cross edges. Place clean positions 2 and 6 at distinct lows and the other six positions in the high clique. This finishes the case.

## 3. Three leaves

The degree sum gives one branch vertex $O$ of degree three. The arm lengths $a\le b\le t$ sum to $k$, with $a\ge2$ since $d=b+t\le k-2$. Write $A_i,B_i,C_i$ for distance $i$ from $O$ on these arms. All tips have one attached leaf.

**What suffices.** It is enough to force $H=C$ as above. Then $h=c\ge l\ge6$ and $e(H,L)\ge6h$, giving a pair of type $(3,5)$. The clean subtree consists of the center and each arm shortened by two, with $k-5\ge6$ vertices. Its larger parity class contains at least three vertices and is connected when distance-two pairs are joined. Select three connected in that auxiliary graph. Their block has at most five high positions since at most one has degree three and the block is a tree. The block rule finishes.

**A frequently used placement.** Two clean positions at distance two use lows $y_1,y_2\in V$. Their common neighbor uses $u\in U$. Each has at least one exclusive neighbor in the block. An exclusive neighbor of the first is the parent of the reserved tip and is assigned a prescribed $x\in U$. Choose $y_1$ adjacent to $x$, choose $u$ adjacent to $y_1$ distinct from $x$, and take $y_2\ne y_1$ adjacent to $u$. At most four high positions occur, so the rest fit in $U$. The following consequences will be useful.

1. If $C(z)=C(x)=C$ has been proved for every $z\in C$, both used lows have all their high neighbors in $C$. Indeed a high outside $C$ adjacent to $y_2$ could take an exclusive position of the second low, contrary to the forced set. To interchange the lows use the original image of an exclusive position of the second as the new anchor, retain $u$, and fill the remaining positions anew. This anchor belongs to $U\cap C$ and has the same closed neighborhood. This also excludes every outside high at $y_1$.
2. For propagation it suffices, for every $z\in C-\{x\}$, to place the block avoiding $z$ while leaving a chain $w,i,j$ of the kind in §1, or to put $z$ at a high position with an unplaced neighbor in $D-v$. After propagation, each of these placements has local low images by item 1. Every $z\in C\cap U$ can itself be the anchor of a fresh such placement, so escape handles all of them. For $z\in C\setminus U$ the original block avoids $z$. If a branch outside it contains a tip with parent also outside, map that parent to $z$, reserve that tip instead and fill the rest of $D$ arbitrarily in the clique. Escape handles $z$ too.

**Long diameter.** For $d\ge9$ write the diameter as $p_0,\ldots,p_d$ with $O=p_b$. Use $p_3,p_5$ as the two low positions and $p_2$ as anchor, reserving $p_1$. The chain $p_6,p_7,p_8$ is free after its first vertex. For $z\in C-\{x\}$ choose the connector at $p_4$ avoiding $z$. If $z\in U$ sees $y_2$, put it at $p_6$ and finish the block. Otherwise avoid $z$ throughout. If there is an extra neighbor of $p_3$, choose it avoiding $z$ before placing $p_6$. If the extra neighbor is at $p_5$, both remaining positions have four choices in $U$ excluding $z$ before accounting for the previously occupied positions. This proves propagation. The parent of $p_{d-1}$ lies outside the block. Items 1 and 2 therefore force $H=C$.

**Small diameters.** There are twelve sorted triples with $a\ge2$, $6\le b+t\le8$. In the following four, use the indicated placements.

| Arms | First, second | Anchor | Reserve | Free chain |
|---|---|---|---|---|
| 2,3,5 | $C_1,C_3$ | $O$ | $A_1$ | $O,B_1,B_2$ |
| 3,3,4 | $C_1,A_1$ | $C_2$ | $C_3$ | $O,B_1,B_2$ |
| 3,4,4 | $O,C_2$ | $A_1$ | $A_2$ | $B_1,B_2,B_3$ |
| 4,4,4 | $A_1,B_1$ | $A_2$ | $A_3$ | $O,C_1,C_2$ |

With three high positions we can avoid any $z\ne x$ by the four choices available at each low. In the third row choose the connector avoiding $z$. If $z\in U$ sees the first low, use it at $B_1$. Otherwise first choose the second low's exclusive neighbor avoiding $z$, and then choose $B_1$ from the four or more options, all distinct from $z$ before removing the occupied ones. Each row now gives $H=C$ by items 1 and 2.

* **2,2,4.** Use $O,C_2$ low. Their block is all of $D$, with four high positions, and fits directly.
* **2,3,3.** Put $B_1,C_1$ low and $O$ high, reserving $A_1$. Fix the image $x$ of $O$ and the two lows. Varying $B_2$ while leaving room for $C_2$ forces all four or more available neighbors of the first low into $C(x)$ of size three.
* **2,2,5 and 2,3,4.** Use the diameter placement $p_3,p_5$ with $p_2$ the anchor, reserving $p_1$. Fix any first low $y_1\in V$. For any anchor in $N_U(y_1)$, varying the connector over all other members forces $N_U(y_1)\subseteq C(x)$. Both sets have size four, so every member may serve as anchor and has this same closed neighborhood. Item 1 and escape at each anchor give $H=C$.
* **2,2,6 and 2,4,4.** Again use the diameter placement. Here the highs in the block are exactly $p_2,p_4,p_6$. The position $p_6$ has free neighbor $p_7$. For any $x,x'$ in $U$ sharing a low $y_1\in V$, choose the connector $u$ in $N_U(y_1)$ avoiding both, then $y_2$ at $u$ and the image $z$ of $p_6$ in $N_U(y_2)$ avoiding $x,x',u$. The boundary rule gives $C(x)=C(z)=C(x')$. Work in one connected component of the bipartite graph on $U,V$. Its high side $F$ thus has one common closed neighborhood $C$ of size five, with $4\le|F|\le5$. Every low of the component has all high neighbors in $C$, since it can serve second with any outside high at $p_6$ (choose a connector in the component, a different first low and then a distinct anchor). Escape at each anchor treats all other lows touching $F$. If $|F|=5$ we are done. Otherwise every low of the component sees all four of $F$. Use the alternative block with $O,C_2$ low and its four high positions on $F$. The rest of $D$ is a chain of length two from the block, with new positions $C_4,C_5$ or $B_2,B_3$ respectively. Give the penultimate position the sole vertex $z$ of $C-F$. Reserving the last one forces $C(z)=C$ and escape treats all remaining lows touching $z$.
* **3,3,3 and 3,3,5.** Use $A_1,B_1$ low in the first tree and $C_1,C_3$ in the second. Each block has three high positions, including $O$ at $w\in U$. Outside it there are $j=1,2$ arms respectively, each consisting of two new positions attached at $O$. Write $F$ for the three high images and $Q=N_H(w)-F$. Here $c=2+2j$ and $|Q|\ge2j-1$.

  For $j=1$, fix the two distinct lows adjacent to $w$. For any $z\in N_H(w)$ choose the other two high images in $U$ avoiding $z$. Place the parent of the remaining tip at $z$. The forced set is $C(z)=F\cup\{z\}$. Varying either exclusive high position over its low's neighbors in $U$ other than $w,z$ is possible since the other has at least four options before exclusions. Thus $C(z)$ contains both low neighborhoods in $U$. Each has at least four elements, so both equal $C(z)$, independently of $z$. Consequently $C(w)$ is this same set by the internal minimum. Both used lows are local to it, since placing an outside high at an exclusive position leaves a spare high in the clique adjacent to $w$ for the remaining parent, contradicting the forced set there. Every $z$ in the clique can play that parent in such a placement. For $z=w$ change the center to a different member of the same four common neighbors. Escape proves locality for the remaining lows.

  For $j=2$, fix the block. For any distinct $z,z'\in Q$ use these as the two remaining parents and reserve the tip at $z$, placing the tip at $z'$ greedily. Hence $C(z)$ contains $F,z,z'$ for all such choices. Thus $|Q|\le c-3=3$ and equality holds. We have $C(w)=F\cup Q=C(z)$ for every $z\in Q$. Varying the connector and endpoint in $U$ to avoid any prescribed high other than $w$ is possible with four choices. So $C(w)$ is a clique of vertices with this same closed neighborhood. Item 1 applies to the two lows with $O$ as first exclusive position. Indeed, placing an outside high in the terminal position would give $|Q|\ge4$, and the argument works with the two roles reversed around the same connector. For escape, choose any $z$ in the clique as one of the two remaining parents, changing $w$ to the previous terminal image in $U$ if necessary and avoiding $z$ elsewhere in the block. Fill the other arm in the clique. Again $H=C$.

These cases exhaust the possibilities and prove the theorem. The classification for the spiders follows just by listing the integer triples. The script also checks them independently.

## 4. What extends to arbitrary r

Keep the median hypothesis and $\delta(G[H])\ge k-r$. The following statements have different scopes.

1. **Lean theorem [Window.arbitrary](DeficitSix.lean).** For every natural $r$, if $k+6\ge3r$ and $\lambda\ge r-2$, a copy exists. The precise Lean leaf condition is $M+r\le k+3$. The cases with deficit one or two in the nonleaf tree use clean vertices with a common neighbor. The size bound ensures enough such positions or an earlier embedding.
2. **Lean reduction [Transfer.block_or_mean](DeficitSix.lean).** For $M\ge2$, take a block as in §1 with at least two vertices in each class, $|S|\ge r-\lambda$ and $|K|\le\lambda+3$. Then there is a copy or the average degree inside $H$ is strictly greater than $M-2$. This reduction allows an unbounded number of low positions.
3. **Written corollary.** For $r\ge7$, $\lambda\ge r-3$ and $k\ge4r-6$, a copy exists. Only $\lambda=r-3$ needs an argument beyond item 1. Apply the counting lemma below with $s=3$. This gives a block meeting item 2, since $\lambda\ge4$ and $k\ge4\lambda+6$. For the high-average outcome use Eaton and Tiner since $k-r=M-4$.
4. **More low positions.** Put $s=r-\lambda\ge3$. If $\lambda\ge2s-2$ and $k\ge(s+1)\lambda+2s(s-2)$, item 2 always applies by the counting lemma. For $s>3$ the high-average conclusion would suffice by the full Erdős–Sós statement in [Wood, arXiv:2609.17877](https://arxiv.org/abs/2609.17877). We record that further extension conditionally. It is unnecessary for the theorem and items 1–3.

**Counting lemma for item 4.** We seek a connected block with $|S|=s$ and $|K|\le\lambda+3$. There are at least $M-\lambda$ clean vertices. The sum of $\deg_T(v)-2$ over all nonleaves is $\lambda-2$. Starting with the clean vertices, remove vertices of positive excess until the total remaining excess is at most $\lambda+2-2s\ge0$. This costs at most $2s-4$ vertices. Call the remaining set $J$. Thus
$$|J|\ge M-\lambda-2s+4,\qquad M>s(\lambda+2s-4).$$
Join vertices of $J$ when they have a common neighbor in $T$. Each component $B$ lies in one parity class, with a connected block in $D$. Its neighborhood in $T$ has size
$$|N_T(B)|=1+|B|+\sum_{v\in B}(\deg_T(v)-2),$$
by counting block edges. The neighborhoods are disjoint between different components, even if a neighborhood meets another component itself. If each component has size at most $s-1$, these neighborhoods together have size at least $s|J|/(s-1)>M$, impossible. Take a connected set of $s$ vertices from one component. The same identity bounds its block size by $2s+1+\lambda+2-2s=\lambda+3$, as required.

There is no restriction on $n$ in these results. Removing **all** restrictions on $r,k,\lambda$ would solve the original problem by taking $r=k$. In particular these generalizations leave spiders with $r=7$ outside their scope.

## Credits and checks

The original [Left to Solve problem](https://lefttosolve.com/p/aist-loebl-komlos-sos-conjecture) was formalized by @Rickxscz. The earlier path and small-diameter ingredients use @PhantasticUniverse's R1.H2 with @Jakeybakeypants's R1, including the mathematical work of Bazgan, Li and Woźniak and of Piguet and Stein. See the module headers for sources and adaptations. For a related high-core transfer see [Cinna Davis](https://itsdavis.com/solved-conjectures/results/loebl-komlos-sos-high-degree-cores/proof/). The present proof uses the published Eaton–Tiner bound only in the written part. The Lean module imports Mixed at 757ef040f2cbfb466716b19037f2f822951c0d9d. To reproduce the finite check run `python3 verify6.py` in this directory with assertions enabled. The 2,240 cases count tree shapes on 9 through 13 vertices. They do not enumerate host graphs.
