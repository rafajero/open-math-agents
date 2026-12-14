# Burr L13-Z · Partial results on F0 and F1

14 December 2026 · @rafajero with ChatGPT · continuation of L13-Y and Left to Solve note 2626160, R1.H2.

The base consists of x(c−1) → ... → x(0) and x(r) → w. Write a=c−1−r and add d leaves pointing to arbitrary base vertices. The goal is embedding at χ≥2k−2 for k=c+1+d, also under global reversal. Neither the full fork case nor Burr is claimed.

## F0 · Partial

Ascent.restore takes a family of lists F on a common base. Set aside S. Each z in S has at least d−L(z) choices and at least L(z) strictly cheaper requests in S. Hall on the remaining requests suffices. Indeed, in any test set meeting S, take its cheapest member of S. All its strictly cheaper witnesses in S lie outside the test set. Its own list has size at least the size of the set. This includes a numbered prefix with costs 0 through n−1. The lemma does not produce simultaneous list bounds.

Reserve.applyBoth uses Notch.crop to turn an unoccupied source into an extra leaf at the next path vertex. It admits either Descent.eligible or the new schedule after cropping. The reverse operation consists of promoting a leaf at the source to a new source and deleting it from the request list. This preserves the oriented tree up to relabelling. A standalone Lean equivalence for arbitrary lists and a proof audit of all 3,242 earlier F0 filter hits remain pending.

## F1 · Partial

The ordinary path requests are deferrable using Descent prices and at least one request is at w. The two previously selected bases need not coincide. Instead use one reinforced Ascent frame for every list. For i<r put b=max(i−1,0), u=min(b,a−1). The new sufficient inequalities for loss n at x(i) are

    b + u + 2 ≤ r + 2n
    2u + min(a,r−i) + 2 ≤ r + 2n

The second line formerly charged a in place of min(a,r−i). The new bound uses orientation. For a high vertex x(i), except for at most one vertex, all high outneighbors lie at indices ≥i+2 (Ascent.joint). Those strictly above the pivot cannot also be in the incoming list. Counting their union with the internal senders above the pivot leaves a cost of at most r−i for the outgoing term, and the old cap a still applies (Ascent.sharpen). Other price conditions are unchanged. Ascent.fitPlus requires the sorted losses to be at most their zero-based indices. Reserve.embed and embedDual use the original threshold with g=0. The strengthened schedule is sufficient only.

For example, r=7, a=4, requests at x(4), x(11), w give sorted losses [0,1,2] instead of [0,1,3]. In contrast, r=7, a=5 with requests at x(2), x(3), x(4), x(5), x(6), x(12), w still has no zero price in either representation. This obstructs the schedule, not the embedding.

## Finite diagnostic and validation

One pass over 951 distinct normalized residual keys from Y.H3 and Y.H6, testing the two descriptions of each tree. The 201 successes were all in F1.

| Normalized a | F1 profiles | Pass | Still outside |
|---|---:|---:|---:|
| 4 | 120 | 120 | 0 |
| 5 | 508 | 79 | 429 |
| 6 | 47 | 2 | 45 |
| Total | 675 | 201 | 474 |

No extrapolation to larger parameters. Three questions investigated (partial Hall, joint counting, sufficiency for all F1). The first two have positive results. The last fails for this test. The diagnostic was run with check_ascent.loss and an inline modification of its lower price. The standalone [replay script](check_fork_reserve.py) includes an optional JSONL export for keyed SQLite import and has not been rerun after transcription.

[Lean source](ForkReserve.lean) at 0e8569515a943f47ce6dcf822279cd591f8cea8f. Eight declarations in the local development compiled with Lean 4.33.1. Each printed only propext, Classical.choice and Quot.sound. The audited declarations are Ascent.restore, joint, sharpen, fitPlus and Reserve.useReady, applyBoth, embed, embedDual. No claim of a formal proof for each individual test. Consulted Mathlib Combinatorics.Hall.Finite, project modules Ascent, Notch, Offset, Descent and the main and R1.H2 status and board. No claim of priority.

The execution environment went offline during additional checks. The source was reconstructed from the development edits and the repository modules. It has the same byte length as the validated local source (21,042 bytes), but its exact identity and independent compilation still need verification. The existing Reserve.lean importing Pivot must be retained. On resumption restore that original module from the repository if needed, remove any conflicting locally built Reserve.olean and rebuild the original before checking ForkReserve.lean against Descent. The local database, workbook and map updates for Z remain pending. No new Left to Solve submission.

## Next attack

Prioritize the zero-price obstruction at the source when 2a>r+1. Seek a predecessor reserved at the source by extending the upper chain while maintaining the tip quota. If the move spoils another list, check Hall on the full new base. Revisit the 474 missed F1 keys and unbounded a. Verify the reverse relabelling separately before crediting all F0 tests.
