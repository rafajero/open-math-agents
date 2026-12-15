# Root images and the cost of pendant stars

Research note for the Loebl–Komlós–Sós conjecture, LKS-18. Written by @rafajero with Codex. The permutation proof of Erdős–Sós by GPT-6 Astra for the FrontierMath Erdős benchmark is credited in `ES-NOTICE.md`. This note develops the list and conditional leaf arguments of [Next.md](Next.md), Sections 5, 8 and 9, L239 and L249–250. The refinements below are written proofs. They do not prove the conjecture for arbitrary trees.

## 1. A sufficient condition under the original median hypothesis

Let $T$ be a tree with $k$ edges, with classes $A,B$ of sizes $a,b$. Write $D$ for the tree on its nonleaves. Put
$$
 R=A\cap V(D),\qquad C=B\cap V(D),\qquad
 u=|R|,\quad c=|C|,\quad m=u+c,\quad p=a-1,\quad W=k+1.
$$
Assume $u,c\ge2$. The choice of which color is $A$ is free. Let $t_i$ be the number of leaves of $A$ adjacent to $i\in C$, so $t=\sum t_i=a-u$. Select $q\ge1$ vertices of $C$ of degree **one in $D$**, and write $P$ for the sum of their $t_i$. Each selected tip has positive demand. In particular $P\le t\le p$.

**Theorem 1.** In every nonempty finite simple host graph with at least half of its vertices of degree at least $k$, the tree embeds if
$$
 p u(P+q)>p q W + (p u + P W)s,\qquad s=m-b-2. \tag{1}
$$
The improvement concerns $s>0$, or equivalently fewer than $a-2$ leaves. For $s\le 0$ the earlier result L250 suffices on its own. To test (1) for a fixed $q$, take the largest demands if $pu>Ws$. If $pu\le Ws$ and $s\ge0$, the test is impossible.

For example, a balanced family with $a=b=12j$ and $10j$ leaves satisfies (1) for every $j\ge2$. Choose **any** tree on $7j$ original vertices having at most $5j$ leaves. Subdivide every edge once, join one new tip to any original vertex and call the resulting tree $D$. Attach $5j$ leaves to the new tip and $5j$ leaves to original vertices, covering every original vertex of degree one in $D$. Take $A$ to contain the original vertices. Then
$$
 u=c=7j,\qquad s=2j-2,\qquad q=1,\qquad P=5j.
$$
The left side of (1) exceeds the right side by $12j^3+183j^2+3j$. Thus the leaf ratio $5/6$ relative to $a$ is possible with an arbitrarily large gap from L250. This example illustrates a sufficient condition. It does not give a uniform $5/6$ threshold without the information on leaf parents.

## 2. Two different tests at one mark

Let $H$ be the vertices of degree at least $k$ and $L$ all other vertices. Put $h=|H|$, $l=|L|$, $n=h+l$, $d(v)=|N(v)\cap H|$, and $e(v)=|N(v)\cap L|$. Use the lists $H,V(G)$ for $R,C$, respectively. Require $t_i$ extra leaves in $H$ whenever the image of $i$ is low. A placement uses the core and all required leaves injectively. Any such placement extends to $T$ by inserting the omitted leaves at high parents, as in L207 and L249–250.

Choose an edge between a selected tip $i$ and its neighbor in $R$. For the tree consisting just of this edge and the conditional demand $t_i$, root it at the endpoint in $R$. At a fixed head $x\in H$ expose a uniform random order of all other vertices. Mark every neighbor of $x$. A mark is good when the prefix through that mark supports a placement rooted at $x$. The marked letter need not be used.

A bad mark must be a low $y\sim x$. It must occur before every high neighbor of $x$, because any such neighbor would give a placement with no demand. It must also occur before $t_i$ vertices of $N(y)\cap H$ other than $x$ have been exposed, since those vertices would permit the choice $i\mapsto y$. By uniform relative order its probability of being bad is at most
$$
 \min\left\{\frac{1}{d(x)+1},\frac{t_i}{d(y)}\right\}. \tag{2}
$$
Here $d(y)\ge1$ as $x\sim y$. The first test uses a choice of the tip image different from the marked letter. The second uses the marked letter itself. No independence is assumed.

**Lemma 2.** If $T$ is missing, then
$$
 \sum_{x\in H}\deg(x)\le(c-1)h+(u-1)n+(t-P)l + K,\qquad
 K=\sum_{\substack{x\in H,\ y\in L\\ x\sim y}}
 \min\left\{\frac{q}{d(x)+1},\frac{P}{d(y)}\right\}. \tag{3}
$$

**Proof.** Root $D$ anywhere in $R$. Use the rooted bound L249 on expected bad marks, summed over all allowed heads. The usual term $t_i l$ for a selected tip can be replaced by the sum of (2) over incident high–low pairs. Indeed the induction splits at a nonleaf root into branches retaining the same root. Each selected tip lies in exactly one branch and remains a tip. At a leaf root removal, the neighbor becomes the new root. A selected tip cannot be that neighbor unless the current tree is already an edge. Consequently each selected tip reaches the single-edge base with its neighbor as root. No split duplicated its demand. All other induction steps are unchanged, including the loss of at most one mark per word at a gluing or reversal. This is the induction of [Next.md](Next.md), Section 8, with improved edge bases. The sum of the $q$ bounds (2) is at most the minimum of the two separate sums. Under absence all marks are bad, giving (3). $\square$

## 3. Turning the local tests into a median-only bound

Write $z_+=\max(0,z)$ and set
$$
 E=\sum_{x\in H}(\deg(x)-k),\quad
 D_H=\sum_{x\in H}(u-1-d(x))_+,\qquad
 D_L=\sum_{y\in L}(p-d(y))_+.
$$
Assume $T$ is absent. In L249 retain $X=H$ and remove from the other list precisely the deficient columns in these last two sums. Absence persists on the restricted lists. Each deletion loses $d(v)$ ordered edges and saves $u-1$ for a high column or $p=u-1+t$ for a low one. Rearranging the resulting bound gives
$$
 E + D_H + D_L + p(h-l)\le s h. \tag{4}
$$
This controls the concentration of the exceptional degrees. In particular $s\ge0$, since $h\ge l$ and $h>0$.

Put $\alpha=P/p\le1$. For every high $x$ use the first entry of the minimum in (3) on its entire row when $q/(d(x)+1)\le\alpha$. Use the second entry on all other rows. For a low $y$ let $z$ count its neighbors among these latter rows. Then
$$
 P z/d(y)\le \alpha\big(z+(p-d(y))_+\big)
$$
for $d(y)>0$, since $z\le d(y)$. This bound counts a low degree deficit only once even if many exceptional rows see the same low vertex. Summing yields
$$
 K\le \sum_{x\in H}e(x)\min\{q/(d(x)+1),\alpha\}+\alpha D_L. \tag{5}
$$

To bound a row put $w=d(x)+1$ and $\epsilon=\deg(x)-k\ge0$, so $e(x)=W-w+\epsilon$. We have
$$
 e(x)\min\{q/w,\alpha\}
 \le q(W/u-1)+\alpha(W/u)(u-w)_+ +\epsilon. \tag{6}
$$
Indeed the coefficient of $\epsilon$ is at most one. For $w\ge W$ the other contribution is nonpositive. For $u\le w<W$ use $q/w$. For $w<u$ and $q\le\alpha w$, the difference between $q(W/w-1)$ and $q(W/u-1)$ is $qW(u-w)/(uw)\le\alpha W(u-w)/u$. In the remaining case $w<u$, $q>\alpha w$, subtract $\alpha(W-w)$ from the proposed right side with $\epsilon$ removed. The difference is $(W/u-1)(q-\alpha w)\ge0$.

By (3) we have $Ph\le sh-E-(p-P)(h-l)+K$. From (4)–(6) and $W\ge u$,
$$
 Ph \le sh+q(W/u-1)h+\alpha(W/u)(D_H+D_L)
 \le \big(s+q(W/u-1)+\alpha(W/u)s\big)h .
$$
Multiplication by $pu/h$ contradicts (1), proving Theorem 1. No bound on the host order was used.

## 4. A shorter equality argument when all tips belong to C

Here $a\le b$, $m=b+2$, and as before $u,c\ge2$. Suppose $T$ is absent. By (4), $h=l>0$, each high has degree $k$ and every high has at least $u-1\ge1$ high neighbors. Suppose $i\in C$ is a tip in $D$. Let $r$ be its neighbor. Write $N=(n-1)!$.

At root $i$, reduce $t_i$ by **one unit**. The bound L260 for this reduced demand gives at least $lN$ good marks. No high head contributes, because its requirement would be unchanged. A low head contributes at most one mark per word. Two would let us use the later high neighbor to restore the missing unit. There are $lN$ words with a low head, so each contributes exactly one.

At any low $y$, put all its high neighbors first after the head. The good mark must occur within this initial block containing all marks. The $m-1$ other core positions alone imply $d(y)\ge m-1=b+1$. By counting high–low incidences and using $h=l$, some $x\in H$ sees at least $b+1$ lows.

For the bound at root $r$ split off the edge $ri$ with its demand. The full inequality is tight since all marks are bad and its degree and cost sums coincide by (4). The gluing bound L238 therefore forces equality for the rooted edge. By the direct test in Section 2, there are at most $t_i l N$ marks failing the test over all words. Indeed each low vertex with positive high degree contributes at most $t_i N$ after summing over its high neighbors. If a mark fails the direct test but still admits an edge placement, we have strictness.

Take any low $y\sim x$ and a high neighbor $w$ of $x$. If $t_i\ge2$, the word starting with $x,w,y$ gives such a mark at $y$. Only one letter precedes $y$ after $x$, but $w$ already realizes the edge with zero demand. Consequently $t_i=1$.

If two lows $y,z$ adjacent to $x$ have different high neighborhoods, exchange them if needed and take $v\in N_H(y)\setminus N_H(z)$. In particular $v\ne x$. In the word starting with $x,v,y,z$, the mark at $z$ fails the direct test but $y,v$ give a placement. Thus all the low neighbors of this single $x$ have the same high neighborhood. Their number and their common high degree are both at least $b+1$. This complete bipartite graph contains $T$, a contradiction.

The proof requires just one tip in $C$. It also applies when there are tips of both colors. It avoids comparing equivalence classes of neighborhoods.

## 5. Recording the first supporting prefix

This section gives a separate refinement of L238–239. Fix a head $x$, a set $M$ of marks among the other letters, and an increasing family $A$ of supporting subsets of the tail. For example, the sets supporting a placement of a branch rooted at $x$ form such a family. In each uniform random word after $x$, let $\tau_A$ be the first length whose prefix supports $A$, with value $\infty$ if no prefix works. The empty prefix is allowed. Write

* $B_A$ for the expected number of marks strictly before $\tau_A$,
* $\rho_A$ for the probability that $0<\tau_A<\infty$ and the letter at $\tau_A$ is marked,
* $J_A=B_A+\rho_A$ for the expected number of marks through $\tau_A$.

If the stopping time is infinite, both mark counts include all marks and the probability term contributes zero. All three quantities depend on $x$ and $M$.

**Lemma 3.** Suppose disjoint tail sets supporting $A$ and $B$ have union supporting $F$. Then
$$
 B_F\le B_A+B_B+\min(\rho_A,\rho_B),\qquad J_F\le J_A+J_B. \tag{7}
$$
The first inequality saves the full unit of gluing cost when either branch first becomes available only at unmarked letters or never becomes available.

**Proof.** In the count for $B_F$, marks up to and including $\tau_A$ cost at most $J_A$. For any later mark strictly before $\tau_F$, write the tail as $R S U$, where $R$ ends at $\tau_A$ and $S$ ends at that later mark. Rotate to $S R U$ and record the mark at the end of $S$. That prefix cannot support $B$ since otherwise the original prefix through $RS$ would support $F$. The map is injective. From the marked cut recover $S$, then find the first prefix supporting $A$ in the remaining tail $RU$ to recover $R$. The argument includes empty $R$. The later marks thus cost at most $B_B$. Exchange $A,B$ for the other bound. To count through $\tau_F$, the prefix of $S$ strictly before its last letter cannot support $B$. Otherwise $F$ would have been supported strictly earlier. This gives the bound by $J_B$ for later marks in that count. $\square$

**Lemma 4.** Suppose the attachment of a zero-demand tip at a root exchanges two opposite mark relations, as in L239 and L259. With $F$ the new tree rooted at its new tip and $A$ the old rooted tree, one has
$$
 \sum_y B_F(y)\le\sum_x J_A(x). \tag{8}
$$
In fact, the sum on the left can be restricted to any set of new heads if the old marks on the right are restricted to the same set. To see this, reverse the prefix from the new head through a bad mark. In the reversed word, if the old support existed strictly before that mark, the marked letter could be attached as the free new tip. This contradicts badness. The resulting cut therefore counts toward $J_A$ and reversal is injective.

For a demand increase by $d_0\ge1$ at a fixed low head, let $A$ be the old family and $F$ the new one. If support exists in the full tail, then $B_F\le B_A+\rho_A+d_0-1$. The $d_0$-th marked neighbor after $\tau_A$, if present, suffices. If even the full tail fails to support $A$, there is no increase. These estimates charge the actual first supporting prefix. In particular they do not charge a full unit merely because a later mark happens to be the first good marked position.

These are upper bounds on the cost of joining rooted branches. A proof for all trees would still need estimates on the actual distributions of the first supporting prefixes. The new sufficient condition (1) uses (2) directly, independently of (7)–(8).

## 6. Reproduction

Run `python3 check_root.py`, optionally with `--jsonl PATH` for the individual results. The script checks all 1,024 labeled graphs on five vertices for a designated list of three vertices and its two-vertex complement. These lists are arbitrary in this test. At each of three possible heads it compares two conditional stars with demands one and two, including all 24 tail permutations. This gives 3,072 comparisons of (7) and 6,144 low-mark checks of (2). In 1,248 of the head comparisons with at least one mark, the probability term of (7) is strictly smaller than one. The reversal test (8) adds a zero-demand tip to the star of demand one.

The script separately verifies 48 explicit copies for $2\le j\le25$ and $q=1,2$, with order $28j$ in the host. The second version uses one joining vertex incident to three originals and two special tips sharing the $5j$ leaves between them. For $q=2$ the margin in (1) decreases by $(12j-1)17j$ and remains positive. The tests check all tree edges, distinctness, the median hypothesis and the absence of a contradiction from (4) alone. The proofs above do not rely on these finite checks.
