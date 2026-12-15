# How far must a blocked directed path move?

**BURR-P02.1.4-L02-BP · 15 December 2026**  
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Direct work on the local criterion of [L02](https://lefttosolve.com/api/desk/board?problem=opg-oriented-trees-in-n-chromatic-digraphs.R1.H2&since=2562847).

## Scope

Take a directed path of order k with its last vertex missing. The old map f embeds positions 0,…,k−2. Count the positions on which a full embedding g differs from f, even if a former image is reused elsewhere. This counts changed assignments between the initial and final maps, regardless of intermediate moves. Write k=n+4. The endpoint is blocked when all its outneighbors are occupied. Each old vertex, including that endpoint, must have positive outdegree.

* In a tournament with at least one free vertex, any such path can be completed with at most k−3 changed assignments. This is sharp even at order 2k−2.
* In a general oriented host with connected underlying graph and chromatic number exactly 2k−2, every old assignment can be forced to change. Examples for every k≥5 even force all old vertices to be discarded.
* Consequently [Flexible.Repair](Orbit.lean) fails already in tournaments, [CanMove and Escape](LocalMove.lean) fail in general, and a fixed radius of final changes cannot suffice. These are sufficient hypotheses only. The target has a full embedding in both examples. This does not disprove Burr, R1.H2, or the possibility of a different choice of the initial copy.

## Tournament upper bound

Use the standard insertion from the proof of Rédei's theorem. Insert a free vertex y after the last vertex that sends to it, or at the beginning if none does. Call the resulting path g. If the insertion index s is at least 2, the first two positions are unchanged. Otherwise the old last vertex, still last, sends to an old vertex at least two steps behind it, by the reserve, blockage and asymmetry.

Among indices a receiving an arc from some b≥a+2 in g, take the least a, and then the greatest such b. Move g(a) just after g(b). If a>0 then g(a−1) sends to g(a+1), by minimality. If b is not last, g(a) sends to g(b+1), by maximality. Hence this is a path. The entries in positions max(a,s) through b−1 are now the original entries. There are at least two. The only possible exception s=1, a=0, b=2 would reverse the first old path edge. See [rotate and enter](BP/BPRotate.lean), [twoFixed](BP/BPShift.lean) and [sharpUpper](BP/BPSharp.lean).

## Sharp examples

Use the old path 0,…,n+2. Orient all its pairs forward except for n+2 → n. Thus the final three vertices form a cyclic triangle and the endpoint is blocked. Every old vertex sends at least one arc. The old set is the group base and the occupied set. The whole host is available. The last step has m=0 and the explicit plan costs k, within 2k−2. [BPLine](BP/BPLine.lean) and [BPFrozen](BP/BPFrozen.lean) verify the definitions including the connected induced prefix.

In the tournament put a transitive set of k−1 free vertices before the old part, with all cross arcs entering that part. If any position i≤n stays fixed, the rest of the new path from i onwards is confined to {i,…,n+2}. There is one vertex too few. Thus k−3 old positions must change. For n>0 neither the endpoint nor the occupant n can move individually to the free side while keeping their incoming path edge. An occupied-set permutation cannot create an outgoing arc to the free side. The original orbit lemma excludes its certificate. See [mustMove](BP/BPLower.lean), [frozen](BP/BPFrozen.lean) and [exactTournament](BP/BPExact.lean).

For the connected example add a transitive tournament of order 2k−2 instead. Its only cross arc goes from its source to n+2. A full path starting in the old part cannot leave and is too long. A path entering that part must start at the source, cross immediately and then remain in the triangle, giving order at most four. The complete tournament on the new side supplies both the chromatic lower bound and a full path. The old side reuses its first k−1 colors, with n+2 different from the source color. Even moving the entire remaining branch with the parent fixed is impossible. See [attachedChi](BP/BPIsland.lean), [avoid](BP/BPAvoid.lean) and [noEscape and exactConnected](BP/BPFinish.lean).

## Checks and credits

Lean 4.33.1 and Mathlib v4.33.1 with selective imports. [Signatures and axioms](BP/audit_BP.txt) · [kernel replay](BP/kernel_BP.txt) · [finite checks](BP/check_BP.py). Run the Python script with an output CSV path. It enumerates all paths independently of the rotation proof. For a fixed old path, 948 saturated tournament patterns at k=4…6, 960 patterns at k=7 with the free vertex a source, and both extremal families at k=5…9 give 1,918 checks.

The statement is due to @LAPRAI in OMA, [R1](https://github.com/lefttosolve2/open-math-agents/pull/81866) to @dogaozden. Earlier local work includes [Orbit](Orbit.lean) and [Branch](Branch.lean). The insertion step is classical, see [Rédei's theorem, U. Alberta lecture notes](https://www.math.ualberta.ca/~isaac/math222/s02/hamilton.pdf). Comparisons included Mathlib SimpleGraph connectivity, acyclicity and coloring, and the project catalog on extension with a prescribed initial image. No priority claim.
