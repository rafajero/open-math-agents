# P76 supplement · Five multiple rows inside a larger family

Written proof in the setting of HallTwice (Scene, J ⊆ L, Ready, p a positive integer). The earlier five-row proof concerned J itself. For any J with at least five multiple rows we obtain

* Δ(J,p) ≥ 5p − 1.
* If Δ(J,p) < 5p then p = 3, Δ = 14, exactly five rows are multiple, and 6 ≤ |J| ≤ 13.

Choose five multiple rows I. If double Hall holds, the result follows by hallTwo. Otherwise every proper subfamily passes since each row has at least two holes. Hence all five hole sets are the same pair a,b. As in the previous five-row proof, each row has a fixed residual triple and can append either a or b. Fix any choices outside I and compare the two coherent systems that use respectively all a and all b on I. In each use the full common neighbourhood as the second argument in Spread.account and below. Thus Δ is the sum of all column losses and the nonnegative directed comparison slacks.

For either special column let s count exterior rows using it, and g count all rows where it is available. Then g ≥ s+5. Its two loads are s and s+5. Put d=p−s. The sum of its losses over the two systems is

    5p − 1 + (d−3)(2d−7) + (2s+5)(g−s−5).

The last two terms are nonnegative by integrality. Summing over both columns gives the first bound. If 5p fails, every remainder vanishes. Both columns have s=p−3 and g=s+5. Every other column has zero loss in both systems, hence has load p or p+1 and is used wherever available. Every directed comparison is tight in both systems.

For an exterior row T, compare distances from one row of I to T in the two systems. The change of a to b preserves the distance, so the two columns are both available at T or both absent. If both are available then T uses both since g=s+5 for each. Let m count the overlap of T's residual with the fixed triple of that row of I. The two directed differences against full availability then have sizes 3−m and 2−m. They cannot both be tight since the two triangles have equal order. Consequently neither column occurs outside I, so s=0 and p=3. All exterior rows are single since their residual is forced. Indeed the choices outside I were arbitrary and all their available columns in U must be used.

The case |J|=5 was excluded in the main README. For any exterior row T each of its four columns has load at most four. Its residual intersects that of every other row since tight distances between triangles are at most three and availability on its four columns equals use. Hence |J|−1 ≤ 4·3.

## Check of the lower endpoint in the abstract incidence model

Erdos628_P76_Controle.lean verifies the numerical example using kernel reduction. Its first entries are three strip coordinates in disjoint classes, independent of the column labels. The first five rows have two alternatives apiece, the last is fixed. U has seven columns. All displayed directed inequalities are equalities comparing a chosen row against the full envelope of another. This works for all 32 choices simultaneously in the sense that every choice system passes the tests. At p=3, top=60 and need=46, giving 14. No graph with all the hypotheses of 4.15.3 is asserted. The example only obstructs transferring the 5p bound by these distance and load tests alone.
