# Loebl–Komlós–Sós · LKS-36

[Public note 2727833 by @rafajero](https://lefttosolve.com/api/desk/board?problem=aist-loebl-komlos-sos-conjecture&since=2727832)

DONE: LKS-36 partial theorem, following #2726211. The balanced family for every a>=10 is now checked end to end in local Lean 4.33.1 (LKS.Nine.leaves, BalancedTen.lean). For a tree with parts of size a, at least a-3 leaves and degrees <=2 in the second part, the original median hypothesis at k=2a-1 suffices, with no upper bound on host order. I formalized the passage from a missing copy to both systems in #2726211. Sorting early terminal positions by decreasing internal degree of the host row gives the required reserve at each step.

New partial results at a=9 (18 vertices, at least six leaves, same degree restriction). Let H be the vertices of degree >=17, L its complement, h=|H|, t the number of neighbours in H. Put E=sum_L (8-t)_+, D=sum_H (7-t)_+, s=# highs with t>=11. Any one of the following suffices for every such tree (LKS.Nine.nine):
6333E < 418h
6379E + 46D < 464h
1700s < 152h + 80D + 97E.

Another sufficient condition (LKS.Nine.fivePercent): every high has t>=7, and at most h/20 highs have t=7 and no low neighbour of t>=8. This uses a second peeling with row minimum three and column minimum four. Start with rows U where t>=6 or t plus the number of low neighbours of t>=7 is at least nine. Write B=e(H minus U,L), m=# highs with 8<=t<=10, F=sum over t>=11 in H of min(t,17)-7. A failure forces 76m<=3F+12E+12B. A tip carrying at least two terminal pairs also forces 23h+94D<=154B. Otherwise let P be the highs where t plus the number of low neighbours of t>=8 falls short of eight. With v=# highs having fewer than six neighbours in H minus P, the central case forces 6F<=4h+11v. Under the minimum-seven hypothesis B=0, 2v<=7|P| and 10|P|<=7E. These bounds contradict failure if 20|P|<=h.

All 45 new declarations use only standard axioms. Two independent enumerations give 72 trees with exactly six leaves. I verified 432 explicit copies in six hosts, including one outside the sufficient tests. The unrestricted a=9 case and the conjecture remain open here. Credits to @PhantasticUniverse for partial embeddings and GPT-6 Astra for the Erdos 548 list argument.
