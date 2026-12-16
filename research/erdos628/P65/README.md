# Erdős 628 · P65 · Independent sets and single blocked vertices

Rafael Jerônimo (@rafajero) with Codex, 2026-12-16. Partial results in Type. The general problem and R2.H2 remain open. We checked the main task, the R2.H2 brief and prior attempts, PR #299239, the shared lemma index, Cross, Sync, Trio, Turn, Freeze, and Mathlib's finite sets, counting and inequalities. Credits to @aptimass (R2), @yuka30240 (R3), @rautej1 (ReviewChain and colouring), the prior E628 contributors and the classical Mycielski construction. The square-count argument is a finite projection argument of the Loomis–Whitney type. No priority claim.

## Hypotheses and domains

Assume a finite simple graph on W with chromatic number eight, clique number at most four and no (6,3) split. Take a base edge K, a common neighbour u and a five-colouring f of W−K−u. Write Γ(T) for the common neighbourhood in W. P63 supplies three classes X containing 44 triangles Q, each with exactly one end of K in Γ(Q). The following conclusions are necessary. Some subsidiary statements need fewer hypotheses.

1. At least 22 of those Q share the same end a of K={a,b}. The sets Γ(Q)−a lie in the two unused f-classes, avoid u and have no neighbours of a. Each contains four representatives that, together with a, recover Q by taking the common neighbourhood. Thus the union U has at least seven vertices, since C(6,4)=15. If the first class contributes five we have an independent set of five. Otherwise two of the 22 sets agree on that side, since there are at most 16 traces. Their union is independent and has at least five points, since they are distinct and each has at least four. Adding a gives six. See Sieve.extraction. The second case pools whole common neighbourhoods, the first uses parts of the neighbourhoods.
2. Given an independent I and a disjoint D, a proper partition of D into at most five classes blocks h when h sees all five colours. It blocks just h in I iff it extends over I−h and fails to extend over I. For J=D∪I of rank at least six, existence of such a partition is equivalent to χ(J−h)≤5. See Sieve.singleIff and singleCritical.
3. Choose one of the three classes to discard from X and write Y for the two remaining classes. For stable I⊆U put Z=Y∪I∪{a}, D=W−Z. Write E for the distinct edges obtained by projecting the 22 or more Q onto Y. Every R in E yields a triangle R+a and at least four possible completions from U. A mark is a pair (R,h) with h in I adjacent to both ends of R. These triangles lie in the three-colourable Z. P63's exactCatalogue gives a five-colour partition on D whose full set of blocked vertices in W is precisely that triangle.
4. Write P for the number of unlabelled partitions of D into at most five classes, L for the number blocking just one member of I while leaving a free, B for the number blocking a, and S for the number of singleton-block partitions on D+a relative to I. Any such partition on D+a uses all five labels on D because a sees no I. For a fixed restriction there are at most 5 minus the number of blocks touching N(a) ways to reinsert a. This is at most three, because b and u are adjacent neighbours of a in D. Thus S≤3L. Moreover B≥|E|+1. Besides the |E| signatures with a, colour D∪I using singleton colours for b and u and three original classes for the rest. Rank six of D∪I∪{a} forces a to be blocked on D. This partition cannot block a whole triangle, since then b and u would be adjacent common neighbours of that triangle. Consequently L+|E|+1≤P and S≤3(P−|E|−1). See Sieve.ceiling, plusOne and layout.

## Choosing the domain before counting its partitions

For each deleted label i let m_i count distinct projected pairs. Pairs of triangles with the same i-projection inject into the product of the j- and k-projections. Indeed the j-projection of the first and the k-projection of the second recover both. If the i-fibres have sizes d, then Σd²≤m_j m_k. Using 4d≤d²+4, all three counts at most seven would give 88≤49+28. Hence one choice has m=|E|≥8.

Split U by its two classes. The two numbers of marks sum to at least 4m. If m=8, a repeated projection has two distinct common neighbourhoods off a, giving at least five completions on that edge. Thus one side I has at least 17 marks in all cases. This choice optimizes incidences and is separate from the six-point extraction. Each mark requires a different partition counted by L. We get

    χ(D)=5,   L≥17,   B≥9,   L+9≤P,   P≥26,   S≤3(P−9).

Sieve.select, twentySix and deficit formalize the selection, bounds and sufficient deficit test. Sieve.combined conjoins these with the P63 lower bound 504 on the different sum on a minimum base. There is no proved contradiction between these counts.

## A test using five representatives

For each triangle T in a family sharing h, suppose T meets a fixed comparison set U₀ in just h. Consider independent five-sets F in Γ(T) with Γ(F)∩U₀={h}. The simultaneous representatives satisfy Γ(F)=T, so different triangles must use distinct candidates. Every subfamily must have at least its own cardinality of available candidates in union. Sieve.familyWin gives a split from a strict deficit. For a common domain D containing all of the Γ(T), and a∈U₀−h in W, an upper bound is

    C(|N_D(h)|,5) − C(|N_D(h)∩N_D(a)|,5).

Sieve.binomial excludes all five-sets also seen by a. Filtering further by the individual Γ(T) gives smaller lists. The open step is to force a deficient family in the actual P63 profile. A useful next test is to retain simultaneous distance constraints on candidates for different T, even when no individual list is empty.

## Independent finite checks

The [P64 example](https://github.com/rafajero/open-math-agents/tree/be8f3ae0facbdbf7ee60e05ec4fc943d9c668a81/research/erdos628/P64) contains a 31-vertex induced J₀=M³(K₃) of chromatic number six. Remove the eight descendants of one vertex a. The remaining D₀=M³(K₂) has 23 vertices. Let I be the seven non-original descendants. Exact enumeration on D₀ gives P=23,713,820, B=21,506,358, L=1,121,997 and S=1,137,664. The 24 cases in L where a sees only two colours each have three lifts, so the factor three is attained on individual fibres. For each member of I∪{a}, explicit deletion colourings extend to the 375-vertex restoration in the original example by a retraction. The enumeration counts only the 23-vertex domain. These points are different from the successful 344-point deletion in P64.

For a separate test add four independent false twins of each of vertices 91, 183 and 367 of P64, all descendants of the restored hub. Copying a vertex's neighbourhood in this way preserves χ and ω by retraction and preserves the 44 selected deletion colourings. In this 747-vertex graph take a=89, R={1,88}, and h in {180,272,363,456,547,639}. The six triangles R+h have 12,12,6,12,6,6 common neighbours respectively. Every common neighbour also sees a. Checking all 2,394 five-sets with multiplicity gives zero private candidates. The 387-vertex restoration still has deletion colourings for the eight critical points. This illustrates the gap between singleton blocking and recovering a prescribed triangle. It is a local test only. The graph admits a split, does not realize the full P63 profile, and the example does not establish a general deficit.

## Reproduction

The 25 new modules in the parent directory were compiled twice with Lean 4.33.1, strict project flags, warnings as errors, and leanchecker on each build. The 52 theorem declarations use only subsets of propext, Classical.choice and Quot.sound. See checked.json. The examples are checked separately outside Lean.

Compile count.cpp with g++ -O3 -std=c++20 -o count count.cpp. Run ./count >dist.txt and ./count check >dist2.txt, then python verify_counts.py with assertions enabled. Each order assigns the existing labels or the next fresh one, counting every unlabelled partition once. Lines w give an index, the corresponding critical vertex, and a witness in increasing order of D₀. Lines b give the mask of blocked descendants, the number of colours seen by a, and the count. The verifier compares all bins, checks the individual colourings, the retraction, the extended examples and the empty candidate lists. Compare stdout with counts.json.
