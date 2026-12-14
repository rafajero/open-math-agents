# Burr L13-AA · partial fork theorem

Continuing [L13-Z](ForkReserve.md) and [L13-Y](Descent.md). Use the same notation, threshold 2k−2 and global reversal. Write n for the total number of requests along the path and t for the number at w. Count multiplicities. In F1 at least one path request is at the source, t>0, and each path request has at least its Descent price in strictly cheaper path requests. This is equivalent to all path requests being deferrable in nondecreasing price order, starting at index zero.

The following sufficient conditions for F1 were checked in Lean locally. Each line is an alternative.

* a=4 and r≥7.
* a=5 and r≥11.
* r=7 or 8, a≥1 and n≥3.
* a≥4, 2a≤r+1, a≤2t+3 and 3a≤r+2t+1.

The third line uses a common embedding. Choose a minimum rank pivot among Notch frames, then minimize the ranks at positions 4, 3, 2, 1 successively, keeping the pivot and w. For lower path vertices of rank H≥r the minimum pivot traps low exits of a vertex of rank H>r on a descending chain of r steps. Otherwise use the escaping exit as a new tip and move the pivot to that vertex. Combine the resulting count with Rich's incoming and outgoing estimates. At ranks H≤7 a deficient list forces nearly all the low indexed positions to send to the deficient vertex. A shortcut then lowers one of the four minimized ranks. This gives d−1 external predecessors at every lower target when r=7,8. The old upper prices and d−3 at w hold on this same frame. Use Hall and put back all path requests.

For the last line, give source requests price zero and w requests price one. Add t to every positive path price. The t requests at w pay for the increase, and the resulting prices satisfy the improved Ascent bounds.

In F0 the first failed price defines the maximal prefix. The Hall restoration requires the promised lists on the chosen base. A source leaf may be moved onto the path and back, with arbitrary permutation of the leaves.

F1 remains open in general, as do L13.4 and Burr. These are partial results only. No claim that a failed sufficient test excludes a copy.
