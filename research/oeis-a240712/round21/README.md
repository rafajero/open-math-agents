# R21 · Three-window certificates and sharp failure-chain density

Official R1.H2 asks for a qualified prime partition of every 2n with n>300. H1 is recorded as proved, H2 open. A qualified prime has a prime neighbor at distance 6 or 12. We extend R19 Profiles and R20 Neighbors; all results here are auxiliary. The public brief and those two rounds were checked for prior work. Lean uses Std and the existing Profiles module.

## 1–2. Three windows

Choose left slots x+6i and synchronous right slots 2n−x−6i for i=0,...,5. Every window of four consecutive slots uses the R19 five-row score; reverse its four right bits to obtain the earlier increasing order. A win is a row center or direct mixed repair. Use separated rectangles, so each window's largest left slot is at most its least right slot. A win gives an ordered qualified partition by R19. Of 4096 mask pairs, 1797 fail in all three windows, with exactly 111 distinct ordered score triples (triples.csv gives the full distribution). Their coordinatewise maxima are (4,4,6),(4,6,4),(5,3,5),(6,4,4). In particular 6–4–6 wins. Among realizable coordinatewise lower bounds whose two adjacent pairs individually permit failure, exactly (5,0,6),(6,0,5),(5,4,5) are minimal. For exact scores the two smallest certificates by total score are (0,2,4),(4,2,0). For example, the first certifies a win even though each of (0,2),(2,4) occurs on a failing pair. The exact zeros matter. Minimality and counts are exhaustive finite computations; Chains.triple (namespace A240712.Round21) checks sufficiency for all five certificates; faithful and win_goal relate the encoded test to the R19 result.

## 3–4. Sharp bound on arbitrary chains

Each state consists of three synchronous bits per side, numbered l+8r. Each four-slot mask pair u,v gives an edge from (u mod 8)+8(v mod 8) to floor(u/2)+8 floor(v/2), weighted by the five-row score, provided the window fails. This is a 64-state, 160-edge graph. Enumerating its three-edge paths reproduces all 111 multiplicities independently of the six-slot scan. On E6 a global counterexample would follow such a path wherever the rectangles are separated. Local masks alone do not test global E6 membership.

For a path of length L and total score S, 3S+p(start) ≤ 14L+p(end), where potential.csv gives integer p between 0 and 4. Check the inequality on each edge and sum. Thus 3S ≤ 14L+4, so exceeding this threshold proves a representation. For closed paths, the endpoint correction vanishes. The cycle 58→57→60→58 has weights 4,6,4 and attains 14/3. A one-edge path of weight 6 attains the uniform additive constant 4. Both constants are optimal in the Boolean graph. check.py finds the least feasible slope by finite rational search and computes potentials by longest-path relaxation; verification only needs the table, the edge inequalities and the cycle. It is still open whether actual prime masks must realize a winning window somewhere for every exceptional n.

## 6. A five-prime mixed certificate

Write y=2n−18−x with x+18≤y. Among the 200 four-slot mask pairs with no gap-six center, four have row profile at least (0,0,0,2,1). Their two inclusion-minimal marked supports in increasing coordinates are

* A: x+6,x+18 and y+6,y+12,y+18. The partition uses x+6 and y+12, with neighbors x+18 and y+6.
* B: x+6,x+12,x+18 and y+6,y+18. The partition uses x+12 and y+6, with neighbors x+6 and y+18.

Each pattern is directly sufficient whenever its entries are prime. The necessity of containing one of them is conditional on the specified profile and absence of the local six-center. This connects failure of the gap-six A240713 route to a mixed A240712 witness.

For support I,J and fixed n, exclude residues x=-6i or x=2n−18+6j modulo p. residues.csv lists every permitted residue for each target class at p=2,3,5,7,11. At p=2 there is one permitted residue. At p=3 there are two if 3 divides n and one otherwise. At p=5 there are two if n=2 mod 5 and one otherwise, for either support. Every prime p>5 leaves a residue because at most five residues are excluded. Hence each pattern is locally admissible for every n; CRT yields avoidance of any fixed finite set of primes. Exclusion describes coprimality: a form equal to the screening prime can itself be prime. Neither this calculation nor CRT gives five primes in the separated interval for every n.

## Reproduce

Run python3 round21/check.py from the problem directory. With the project's Lean 4.33.1, compile round19/Profiles.lean with -o /tmp/Profiles.olean, then run LEAN_PATH=/tmp lean round21/Chains.lean. Inspect the printed axioms. Next: determine how long the maximizing cycles survive when the phase of x modulo 5,7,11 is tracked together with n, allowing exceptions for forms equal to a screening prime.

Prior-art check: the OEIS entries in oeis/oeisdata label both positivity questions conjectural. GitHub issue/PR searches for A240712 in mathlib4 and formal-conjectures returned zero; the direct reusable results used here are the fork's R19 and R20 lemmas. In A240713 the second partition must have the same total and a smaller prime differing by 6 or 12. The two mixed five-prime patterns guarantee an A240712 partition without assuming such a second partition.
