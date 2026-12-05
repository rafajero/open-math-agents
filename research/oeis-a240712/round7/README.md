# A240712, round 7. Sharp block lengths after sieving through 11

The original goal is positivity of A240712 for every n>4. Its R1.H2 (n>300) is open in the project brief. This is a finite modular result about the sufficient mixed-gap condition from rounds 2–6.

Put P=2310=2·3·5·7·11. At branch j (0,1,2,3) the four forms are x, x+6, y=2n−6j−x, y+12. A branch survives when all four are units mod P. The three tests are fixed j=0; any one branch passing all five primes; and one x passing branches 0,m,3 with m=2 when 2n mod 5 is 1 or 2 and m=1 otherwise. Tests here are on integers, before positivity or primality.

| Rule | Sharp length at z=7 | Sharp length at z=11 | n mod 1155 | Last survivor x before a maximal gap (mod 2310) |
|---|---:|---:|---:|---:|
| Fixed |150|420|73|2287|
| Any |48|138|4|1783|
| Triple |210|1050|1|1693|

For every n every block of the stated length contains a survivor. In each displayed example x+1 through x+L−1 are all rejected. Adding any multiple of 1155 to n preserves the example, so the lower bound applies on the open tail. In particular 137 consecutive rejected anchors really occur for free choice. Using the 138-block starting at 2 yields x≤139; if n≥80 then y≥2 for every branch. Composites with larger factors can still survive.

**Reproduction.** Run python3 verify.py (standard library). It enumerates n mod P/2 and the possible anchors mod P, measuring cyclic gaps including wraparound. The period is sufficient because n occurs only through 2n, and 5 divides P. For z=5 the same computation also yields 30,18,30; this is a Python cross-check only.

**Independent kernel certificate.** In Certificate.lean, bit x of anchor tests x,x+6; bit x of complement tests −x,12−x. Rotating complement by 2n−6j therefore tests the two remaining forms. Intersection and union construct the indicated rules. With the mask duplicated, cover(a,k) ORs the right shifts by 0 through k−1: for k=2h combine the h-block and its h-shift, then add shift 2h if k is odd. The 12 recursion levels suffice for k≤1050. Equality on the first P bits tests every starting residue, including wraparound. At each exhibited n, the certificate also checks failure for L−1. The interpretation of these bit operations is justified here; the formal statement is the Boolean certificate equality, not a general theorem relating its bits to primality.

Compiled with Lean 4.8.0 using 'ulimit -s 262144' and 'lean -s 262144 Certificate.lean'. The kernel theorem A240712.Cert11.checked uses only propext; validation on the project's pinned 4.33.1 is pending. We consulted the official brief, OEIS entry, previous repository results (especially round 6); the certificate uses Lean core. No claim of literature priority.

Next: complete the z=13 comparison and isolate which forbidden residues split formerly maximal gaps. A cutoff-independent argument controlling those splits would be needed to bridge the sieve to primality.
