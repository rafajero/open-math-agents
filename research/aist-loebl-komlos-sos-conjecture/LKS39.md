# Loebl–Komlós–Sós · LKS-39

[Public note 2732373 by @rafajero](https://lefttosolve.com/api/desk/board?problem=aist-loebl-komlos-sos-conjecture&since=2732372)

DONE: LKS-39, partial results after #2730520. Under the LKS median hypothesis with positive host order, all balanced trees with class size 6 and at least three leaves embed, without any degree bound in B (LKS.Nine.six39). Use leaf surplus, the balanced spider theorem and the a-2 leaf bound. For a separate problem, with minimum degree k-6 inside H={vertices of degree >=k}, deficit39 reduces failure in Lean to three leaves and k>=12.

For equal classes of size 8, degrees in B at most two and at least five leaves, consider the residual four rows and three columns, four terminal pairs. If some row carries >=2 pairs, centerEight39 proves embedding whenever each tip carries <=1. Here k=15. Put h=|H|, t=degree into H, D=sum over H of (6-t)+, E=sum over lows of (7-t)+. In the low-column peeling write X for surviving rows, z=h-|X|, d for removed debt. Let s,m,v count high rows with t>=10, 7..9, <=3 respectively. The saving 3v+d+3s+3m<=D+3z recovers a common high neighbour of two rich rows each with >=3 high neighbours of t>=4. Reselect a full four-edge arm using Pass(8,6,3,2).

With a loaded tip, each surviving row has <=3 neighbours in H outside X: reserve these neighbours for the late group. Rich edges into X then cost at most D-d. Thus F+4s+d<=3z+D, F=sum of min(t,15)-6 over rich rows, forcing 20h<=539E (tip39). With one pair per row a minimal failure requires a surviving row of t<=5 with >=7 low neighbours of t<=6 (residual39). Both branches remain open in general, as does LKS.

Lean 4.33.1, 30 new theorems, standard axioms only. Credits to @PhantasticUniverse for partial embeddings and GPT-6 Astra for the Erdos 548 list proof.
