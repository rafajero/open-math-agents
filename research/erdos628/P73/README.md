# Erdős 628 · P73 · 17 December 2026

Rafael Jerônimo (@rafajero) with Codex. Partial research on the (6,3) branch of R2.H2 (R2 by @aptimass). See RotationGain.lean, namespace E628.Saturate. No claim of a solution or official verification. The ambient set W has chromatic rank 8, clique number at most 4, and no (6,3) split. No inheritance of minimality or criticality. Floor is only used on the original minimum active base.

## A uniform saving on each side

Fix an active base K={a,b}, R its common neighbourhood, r=|R| and u in R. For each x in R minus u count contacts {a,x,y} where y is outside K and R and sees a,x, or the symmetric contacts through b. Each triangle determines the row x and its unique side. Write C for this count and N for those not extended by u.

For ux an edge put Z=Γ({a,x}). The adjacent vertices b,u lie in Z. The b-neighbours in Z are precisely the x-neighbours in R. The union of their two open neighbourhoods in Z includes both endpoints. Its complement O therefore gives exterior y seeing a and missing b,u. E628-208 gives |O| ≥ 8−d_R(x). The two sides are disjoint because a point seeing both a,b would be in R.

In fact |O| ≥ 2. Pick w adjacent to u in Z other than b. By incomparability w sees a point p missing b, which also misses u by triangle-freeness. Take a second neighbour v of w distinct from u,p. If v misses b we are done. Otherwise v has a neighbour q missing u, and q misses b by triangle-freeness. Equality q=p would give a triangle wvp. This uses only minimum degree at least five, thinness and incomparability of the link. The argument holds for arbitrary link size.

Thus, for d=d_R(u), N ≥ 14(r−1−d) + 2 Σ_{x∈N_R(u)} max(2,8−d_R(x)). In particular N ≥ 14(r−1)−10d, d≤r−8. When r=14 there are at least six degree-five vertices by P63. Let l count them after deleting u. Then l≥5 and l≥d. Each such row gives two extra contacts both in C and in the estimate for N. Consequently C≥182+2l, N≥182−10d+2l and 4C+N≥910. For r=15 the bounds are 196,126,910. For r≥16 they are 210,130,970. These are lower bounds without claims of attainability.

## From flags to colours

Fix a single system of five representatives and a proper deletion colouring per triangle. Contacts yield at least 4C+N flags avoiding the tip. A projected triangle fixes the side and has at most two crossing pairs, hence at most two preimages. There are at least 455 distinct rotations avoiding u. For any one proper five-colouring of W minus K and u, the ten three-colour windows give one with at least 46, then one side with at least 23. jointSide keeps the very same base and f in the filtered 504 bound. For k distinct certified boosted rows among n rows, the three strict tests compare capacities to 4n+3k, 3n+2k, 2n+k. For n=23 the sufficient upper bounds are 91+3k,68+2k,45+k. blocked works at any n, scaled includes the previous slack conclusion under n≥22 and Floor. The reversed one-sided reserve follows by the existing pivot. These are sufficient tests only. No positive credit is assumed.

## Counting returns

Without deleting u, all rows give ≥208 contacts (196 plus at least 12 if r=14, ≥210 otherwise). Use a vertex in K as the dummy excluded vertex. Off-base representatives give 1040 flags, hence 520 distinct projections. This larger family need not lie in the coloured domain. Every switched conflict edge with a common tip satisfies both bounds inside W. saturated applies to all triangles, including the four faces of every resulting K4. It uses the very same representative and colouring functions for all comparisons. For every ordered pair of different representatives it imposes a P72 link between their colour fibres. For any independent alternative colouring use P72 pairLink with that colouring. External sets of distinct faces are disjoint within one K4.

For a set M of distinct active bases charge each (K,Q) once. The image on Q determines a unique common endpoint a and the other endpoint b distinguishes two vertices x,y of Q. The remaining vertex z belongs to F({x,y,a}). The ordered pair (a,b) determines the entire base, even if there are two flag choices. The theorem capacity gives

    520 |M| ≤ Σ_Q |{(a,b) in outlets(Q,F) with {a,b} in M}|.

A strict reverse inequality suffices for a contradiction. The sum may include old triangles, and no growth in the number of vertices follows by iteration. A next pruning test is to group returns by a,Q and the three possible z. For a mixed b, exactly one vertex of Q has the minority adjacency to b. Deleting z leaves a crossing pair exactly when z is not that vertex. If only one z is enabled, discard the corresponding minority class. With two enabled, every mixed b adjacent to a passes this local test. This last classification is an informal observation. A global upper bound with colour costs remains open.

## Control and validation

Run python3 saturation.py with the P68 data directory as its argument (default ../P68). P72's three order-58159 controls give the same ranges. Per control, all 220 selected switches, 9240 tips, 207–209 contacts against ≥574 required, exactly 205 with no common extension, none with five, 0–4 unrestricted flags and 0–2 projections. The 17600 secondary links at new plane points have size 8 or 9 instead of ≥14. Independent of order, a private degree-two contact vertex prevents even one common extension. Adding remote vertices while preserving its degree cannot repair this. The example has chromatic number five and is only a control. No enumeration is used as an axiom.

25 auxiliary theorems, Lean 4.33.1 with the project's Mathlib and cached dependencies, two local strict builds and two leanchecker replays. Only propext, Classical.choice and Quot.sound. The new file adapts P63 flag and side counting and P65–72 capacity arguments. Consulted P63–72, shared library, proof graph, obstruction database, Varredura_Hs and Mathlib finite sums, finite sets and simple graphs. No assertion of novelty beyond this work.
