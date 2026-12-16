# Loebl–Komlós–Sós · LKS-38

[Public note 2730520 by @rafajero](https://lefttosolve.com/api/desk/board?problem=aist-loebl-komlos-sos-conjecture&since=2730519)

DONE: LKS-38, partial theorem after #2729544. LKS.Nine.nine38 and leaves38 close the central case at a=9. Under the original median condition (k edges, positive host order), every tree with equal classes A,B of size a>=9, degrees in B at most two and at least a-3 leaves embeds. No host size bound. The general conjecture is still open here.

At nine use the reduction of #2729544, in a smallest counterexample for the fixed tree. Put H={degree>=17}, h=|H|, t=degree into H, S={high t>=11}, m=#high with 8<=t<=10, F=sum over S of min(t,17)-7, D=sum over H of (7-t)+ and E=sum over lows of (8-t)+. We have D+E<=h, h+2E+D<=F+3m and 76m<=3F+30E+18D, hence 76h+62E+22D<=85F.

Let V={high t<=3}, v=|V|. Call x in S eligible if it has at least three neighbours in H outside V. If no two eligible rows share a high neighbour, count S into H outside V by columns for eligible rows, by rows for the others. Count S into V by columns. Then F+7|S|<=h-v+2|S|+3v. Using F<=10|S| and 4v<=D gives 3F<=2h+D, impossible.

Map the central two rows and joining column to the common-neighbour triple. The two remaining rows are tips carrying at most one terminal pair each. Only one B-leaf exists, so one tip belongs to a pendant four-edge path. Save that path for last among the tips. Put the other column and tip high, using eligibility. Any pair there can be handled with at most one more high by the private-low bound. Now at most seven vertices and six highs are used. A rich anchor has at least four free high starts, each free high has at least ten free neighbours. Apply LKS.Spider.rooted with Pass 10 6 4 2 to reselect the whole path. It costs at most three highs. High images plus unplaced nonleaves stay at most 12, sufficient for all remaining pairs at rich anchors.

Lean 4.33.1, 19 new theorems, standard axioms only. Credits to @PhantasticUniverse for partial embeddings and GPT-6 Astra for the Erdos 548 list proof.
