# Burr · L13.4 · AD · Closing the two remaining small pivot positions

This is a partial result for [R1.H2](https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R1.H2). It completes the finite reduction in [AC](FeeWindow.md), using [AB](ForkReach.md) and [AA](ForkBookings.md).

## Result

Take the directed path x(c−1) → … → x(0) with x(r) → w, where c=r+a+1. Add d distinct leaves pointing into this base of c+1 vertices. Write k=c+1+d, t for the number of leaves at w and n=d−t. We count requests with multiplicity. The F1 assumptions are that t is positive, at least one request is at the source x(c−1), and every path request has at least its price in strictly cheaper path requests. The prices at positions below, at and above r are respectively 1, floor(max(a−1,0)/2) and floor((c−i)/2).

**For r=7 or 8, F1 holds for every a≥5.** The copy is injective in every finite digraph of underlying chromatic number at least 2k−2. The statement also holds after reversing all arcs. Combining this with previous results proves F1 for every 3≤r≤8 and every a≥0. For r≥9, the same combined lemma covers a≤4, and a=5 except possibly at r=9 with t=1, exactly two path requests outside {9,10}, and at least one inside. The other sufficient conditions of AC remain available.

The host order is unrestricted. These are special cases of Burr and leave the full conjecture open.

## A longer range of shifts

By AC it suffices to consider its 398 tuples (r,a,i,t) with n=2, one request at the source and the other at i. Pass to an oriented critical subgraph. In the hard alternative of AB use the prolonged path P with P(j+1) → P(j), positive strictly increasing ranks f(P(j))≤r−1+j, and 0<f(w)<r. Write E(j) for P(j) → w. It holds at indices 1 through c−1, and at least t−1 external vertices send to w on the initial base. All the tuples have t≥r−2.

Call shift s≥1 eligible if E(r+s). The window [s,s+c] includes a leaf at the source. Call a shift funded if either this window has four or more failures of E, or [1,s) has at least t+1 successes. In either case at least t+1 senders to w lie outside the window. The first test uses the lower bound c+t−2 on the full indegree of w.

For an integer b≥0 with t+b≥r+3 and a+b≥7, there is an eligible funded shift by M=2t+2+b−r. Indeed, if there were none, AC's gap argument would give an eligible shift in [M−3,M] and at most three failures in every block of nine starting at a positive index through M. The number G(s) of failures in [1,s) is zero for s≤c and otherwise satisfies 2G(s)≤s−c+3. At s≥M−3 this yields at least t+1 prefix senders, a contradiction.

Take the first eligible funded shift s. If r+s>2t+2, the same block count on the earlier windows gives at least t prefix senders. Those senders can pay for w even if we modify the upper part. Let h be the last eligible shift before s. It lies within four positions. In (r+h,h+c] at most three positions fail, and the only success through r+s is the last one. Thus there are at least a−3 successes of the form E(r+s+B) with 1≤B≤a.

Put j=s+i. A chord P(j+1+B) → P(j) lets us shift the part strictly above i by B, leaving P(j+1) as the second leaf. For i<r the new pivot requires E(r+s+B). For i≥r it is unchanged. If there is no copy, this forbids at least

* b₀=a−3 potential incoming positions above j+1 when i<r,
* b₀=c−1−i such positions when i is among the last three positions.

All those positions lie within the window. AB's extension length a+1+2d suffices for the shifts and chords used here.

## The rank count

If there is no predecessor of P(j) outside the window and w, apply the full certificate at P(j). For some q<f(P(j)) it gives 2(c+t)+1≤2|I|+q, where I counts predecessors of rank zero or above q. The crude bound |I|≤c+1 forces q≥r, excluding w. The counted indices now lie in [l,s+c] with l=max(s,q+2−r). They omit j and each forbidden position. They also omit j−1 when it lies in the interval, by orientation. If i≥2 and l>j−1 then l≥s+2 instead. Consequently there must be a free predecessor whenever

    r+s ≤ 2t+2 + 2b₀ + 2·[i≥2].

For r+s≤2t+2 no forbidden chords are needed. In either case choose the free predecessor and discard it from the t+1 senders to w if necessary. Taking b=min(5,2b₀+2·[i≥2]) in the shift lemma covers 384 of the 398 tuples.

## The last fourteen

Here i=c−2 or c−1 and r−2≤t≤r. Choose the first funded eligible shift with b=5. If shift t+1 is eligible, book its t prefix senders. Either an external predecessor works, a chord frees one, or the relocation argument below applies with no exceptions. Suppose it is ineligible. If the rank bound fails, s≥t+3. The preceding eligible h satisfies s−4≤h≤t. The upper bound follows from minimality, since h≤c and any h≥t+2 has a funded prefix. At i=c−2 failure would imply s≥t+5, impossible. Thus both leaves are at the source and t−1≤h≤t.

In the shorter window [h,h+c) the positions r+h+1 and r+h+2 both fail. This leaves at least t outside senders to w. Choose t of them including the h−1 prefix senders. Put j=h+c−1. If two other external vertices send to P(j), use them at the source. Otherwise all senders to P(j) lie among w, P(j+1), P(1) through P(j−2), and a set K of size at most t+1−h≤2. Indeed there are at most t+1−h extra bookings and one further sender, and P(j+1) itself occurs among them. In particular j+|K|≤c+t.

Use the AB change of pivot, now allowing K. The certificate at P(j) forces an early sender P(v), 1≤v<r, with f(P(v))>max(q,r). Otherwise the charged positions are covered by K, P(j+1), the possible low vertices w,P(1),P(2) for q≤r, and indices from max(r,q+2−r) through j−2. This contradicts 2(c+t)+1≤2|I|+q. Take the earliest such sender as pivot, descend by unit ranks, keep the upper chain through P(v+a), and use P(j) as the new tip.

On this new base the charged predecessors of the tip are covered by K, at most three low vertices **only when q<r**, and positions max(v,q+2−r) through v+a. The strict cutoff matters at r=7. This gives 2|I internal|+q≤2c+2, using q<f(P(j))≤r−1+j and t≤r in the empty interval case. Thus at least t senders remain free. AB's upper stock lemma supplies both path requests simultaneously. This also proves the relocation used at shift t+1, where j=t+1+i and K is empty.

## Verification

Lean 4.33.1 checked 21 declarations in nine new modules. Window.tallyAD checks in the kernel that the complement of the first criterion has length 14 and every entry meets the second criterion. Window.all78 lifts the reduction to arbitrary hosts. Complete78.combined, Complete78.embed and Complete78.embedDual combine the results and transfer them to digraphs. The axiom reports use at most propext, Classical.choice and Quot.sound. An independent arithmetic program matched all tuples in order.

| Pivot | First criterion | Relocation case | Left from AC |
|---|---:|---:|---:|
| 7 | 214 | 7 | 0 |
| 8 | 170 | 7 | 0 |

The 398 tuples were disjoint from the historical sample of 675. That separate count stays at 645 covered, with 24 outstanding at r=9,a=5 and six at a=6. Neither sample bounds the full F1 problem.
