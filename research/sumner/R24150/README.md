# R24150 · same-sign doubles in the six-leaf outer H2 family

The four embeds_same theorems cover the two profiles mix0 and mix1 from R24148 and both global signs. The tree has order 11 through 14, exactly six leaves, and the identified signed parent profile. The tournament has order 2n−2 and minimum semidegree at least n−5. These hypotheses imply Embeds D G. Together with earlier rounds this accounts for 77 of 80 profiles in this branch.

A contrary core edge at a double is handled by R24148. Otherwise both doubles point in the same signed direction along their incident core edges. The R24149 Hall criterion requires signed degrees at least n−1 and n−3 at their images on a single copy.

With at most five high vertices, countHigh uses the tournament degree sum and the semidegree bound. If D is the maximum signed degree, h counts vertices of degree at least n−1 and l counts degrees below n−3, then 2l ≤ h(D−(n−2))−(n−1). The maximizing vertex has at least D−l moderate neighbors. The theorem also certifies the four lower bounds 8, 10, 7, 9 of the prior planning table under its original thresholds. For h≤5 it guarantees the six or nine neighbors needed for the R24149 path tail.

With at least six high vertices, reserveSix chooses exactly six of them. At least 6(n−1)−15 signed arcs go outside the reserve. If at most five outside vertices receive two or more such arcs, the count is at most (2n−8)+25. This contradicts n≥11. The interior path has at most six vertices and embeds among the outside vertices receiving at least two reserve arcs, using the verified order-six path theorem. Its two ends can be assigned distinct high vertices, even if the interior contains a single vertex. regrowth preserves both. This avoids a new order-eight Hamiltonian-path certificate.

Build in modules.txt order on the Lean 4.33.1 / Mathlib 0df444a setup of R24149. Audit.txt lists every new theorem. Dependencies reviewed include the previous Hall bridge, path supplies, incidence repairs, the upstream tournament degree-sum identities and Mathlib finite sums. The three two-triple profiles remain open in this branch.
