# Erdős 628 · P68 · Two bases and a fixed side

Rafael Jerônimo (@rafajero) with Codex, 16 December 2026. Partial results on the (6,3) branch, continuing [P67](https://github.com/rafajero/open-math-agents/tree/c4efaa1c434e7514c5298e1f15052cd881228397/research/erdos628/P67). The universal shortfall, R2.H2 and the conjecture are open here. The base reduction is [R2 by @aptimass](https://github.com/lefttosolve2/open-math-agents/pull/159874). See also [our reduction](https://github.com/lefttosolve2/open-math-agents/pull/299239), [R3 by @yuka30240](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos628.erdos_628.R3.lean) and [the proposed colouring arguments of @rautej1](https://github.com/lefttosolve2/open-math-agents/pull/255536). Local auxiliary proofs are in ../MixedDomains.lean, namespace E628.Mixed, over finite vertex types.

## Contacts

Use the base edge hb, its common neighbour u and a proper colouring f of W minus h,b,u with five labels. Assume clique number at most four. The triangles Q in L lie in the three colours S and have h as their only common neighbour on the edge. Put U equal to the union of Γ(Q) minus h. An exact choice at Q is a five-set of common neighbours with distinct labels in a proper five-colouring of W minus Q. Its colouring may depend on Q. For A a triple in U, c(A) counts Q admitting a choice containing A and h.

For i in S and j outside S use the P67 charge on the overlap Z(i,j). A contact of A means some charged T has A inside Γ(T). This tests the entire neighbourhood. It includes any actual coincidence of selected representatives. It does not assert that T can select all of A at once. The two orders give the same domain. Twelve ordered pairs give six domains.

A nonempty contact must use T={b,y,z} with f(y)=i, f(z)=j. Indeed T needs a base endpoint because f is proper on two available classes, and U misses h. The contacting vertices all see b and lie in the single colour outside S other than j. Contacts sharing even one vertex have the same outside column.

If c(A)>0 and b sees A then every supporting Q satisfies
    Γ({h,b}) ∩ Γ(A) = Q ∩ Γ({h,b}).
For any realizing colouring g the only labels left after A are those of h,b. A vertex outside Q seeing A and b has the label of h. It cannot see h. This proves the identity, and its right side has size at most two because b misses a vertex of Q. In a mixed contact z is outside Q, so it has h's label. Then y must lie in Q. This holds simultaneously for every supporting Q. Three different inside rows give capacity zero. Under a Kempe switch of g there is always a new exact choice retaining h at ambient rank eight. If the switch separates z from h, it cannot retain the triple.

## Rotations and numerical tests

The face {b,y,x} for x in A belongs to the opposite mixed column under the ambient system. It is charged, contains z in its common neighbourhood, and has no common neighbour in Γ(Q). On the other face {x,y,z} prescribe b. The remaining four representatives lie in S minus i, see y,z and miss b. Distinct x give distinct choices, by recovery. This pool therefore needs at least five vertices. These arguments require available deletion colourings for the new triangles.

The exchange hb to hu preserves f, L and U because u sees h and hence cannot be a common neighbour of Q. Both b and u cannot see all of a supported triple. There are at most two unordered contacts across the two bases combined. No floor assumption is transferred.

Every anchored choice supplies four triples. The representative matching the label of b misses b. The three triples containing it have no mixed contact on hb. At least two of the four triples have no contact on either edge. This yields three lower bounds for sums of capacities over the whole family, the triples invisible on one edge, and the triples invisible on both edges. At size 22 they are 88, 66, 44. The computable upper test possible uses both cores, exclusivity, contacts and hitting all triangles inside Γ(A). Theorem shortage converts any corresponding ceiling of 87, 65, 43 into a deletion of rank at least six at ambient rank eight. Theorem simultaneous retains the P67 filtered subtotal of at least 504 on the original minimum edge under nonsplitting. No deficit has been proved in general.

## Finite sharpness of the projected counts

With Python 3 and CaDiCaL, run test68.py, double.py, faces.py, independent.py and depth.py in that order. The first three generate certificates. The fourth rechecks colourings, ambient ranks, charges and capacity bounds without a solver. The last checks the extension construction below. Summary JSON files accompany this note. Full certificates are also in the P68 archive. All tests are outside Lean.

The eight initial graphs have chromatic number and clique number four. The 47-vertex example has an excluded triple touching three rows. In faces22 (2,719 vertices) the same f and 22 triangles give filtered subtotals 504 on each edge, total 88, reserves 66 and 66, and joint reserve 44. The ceilings attain these same numbers. All 728 recorded deletion colourings were checked. All four faces of the 180 four-cliques generated by the contacting triples have witnesses. Many other triangles still have fewer than five common neighbours.

For any fixed number of rounds one can supply a proper witnessing colouring to every triangle from the previous round. Simultaneously give each untreated triangle five new independent vertices with neighbourhood exactly that triangle. Old four-colourings extend greedily, as do old five-colourings after any deletion. The new vertices of a treated triangle are isolated upon its deletion and can be given all five labels. Protected triangles gain no common neighbours. Thus the 22 lists are unchanged and the protected charges persist. In the first extension all 8,631 old triangles have witnesses on 42,234 vertices. The 118,545 new triangles each have only one common neighbour. This construction gives no finite graph satisfying all demands simultaneously. Every graph here fails the ambient rank-eight assumption and has a split. They illustrate why the projected counts and any fixed depth of local extensions alone are insufficient.

Next test the universal palette condition from rank eight. Every admissible ambient deletion colouring must see every label on the common neighbourhood. In a saturated family, use recolouring to break that condition or to force extra exact choices. The examples above only certify existence of selected colourings.
