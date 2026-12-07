# R12751–R22750 · overlap of center and forced-neighbour rejections

Question: among cutoff-61 survivors in the 20 singleton phases, how much do center and forced-neighbour composite rejections overlap? Same 10000 (d,n) bins and interval as R12750, one paired audit per bin. Reproduce by running round12750/audit.py and then round22750/overlap.py with NumPy. The new implementation independently constructs a least-prime-factor table and joins endpoint pairs by reflected complement. All per-bin survivor counts, center passes, joint passes and exact purity counts match the preceding implementation.

| Starting scale | Both reject | Centers alone reject | Neighbours alone reject | Neither rejects | Pure | Per-bin marginal upper bound summed |
|---|---:|---:|---:|---:|---:|---:|
| 10000 | 2640 | 1324 | 1353 | 626 | 92 | 939 |
| 100000 | 24426 | 6571 | 5447 | 1283 | 164 | 4397 |

For each bin with joint passes J and exclusive rejection counts A,B, the minimum of the two marginal pass counts is J+min(A,B), by R2750 slack. It bounds joint passes and pure collisions without requiring the intersection count as input. The combined marginal bound is 5336 vs 8709 using centers alone, 1909 joint passes and 256 pure collisions. Thus even exact knowledge of joint primality leaves a substantial exclusivity loss. All statements about counts in this note are finite. No new Lean lemma; no uniform second moment bound on E*. Next test splitting the marginal bound into p-residue cells and bound failures of exclusivity on the remaining joint passes.
