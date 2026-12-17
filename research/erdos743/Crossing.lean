import Rigidity

/-!
Erdős 743 P9. External switches of a coloured complete graph.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The algebra below concerns auxiliary criteria, not the full conjecture.
-/
namespace E743.External
open E743.Cut E743.Rigid Finset
variable {V I : Type} [DecidableEq V] {x y a b : V}
  {c : V → V → I} {p S : I → Bool}

def aligned (c : V → V → I) (S : I → Bool) (x y v : V) :=
  S (c x v) = S (c y v)

def diag (A B C D : Bool) := A = D ∧ B = C ∧ A ≠ B

omit [DecidableEq V] in
theorem rectangle (A B C D r s : Bool) :
    (((if r then B else A) = (if s then D else C) ∧
      (if r then A else B) = (if s then C else D)) ∧ ¬(A = C ∧ B = D)) ↔
    r ≠ s ∧ diag A B C D := by
  cases r <;> cases s <;> simp [diag] <;> grind

omit [DecidableEq V] in
theorem distinct {i j k l : I} (h : diag (S i) (S j) (S k) (S l))
    (e : p i = p j) (f : p k = p l) (g : p i ≠ p k) :
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  unfold diag at h
  grind

omit [DecidableEq V] in
theorem splitLegal (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) :
    Legal c x y S ↔ (∀ v, v ≠ x → v ≠ y → v ≠ a → v ≠ b → aligned c S x y v) ∧
      aligned c S x y a ∧ aligned c S x y b := by
  unfold Legal aligned
  constructor
  · intro h
    exact ⟨fun z zx zy _ _ => h z zx zy,h a xa.symm ya.symm,h b xb.symm yb.symm⟩
  rintro ⟨h,f,g⟩ v vx vy
  by_cases e : v = a
  · exact e.symm ▸ f
  by_cases l : v = b
  · exact l.symm ▸ g
  exact h v vx vy e l

theorem column (xa : x ≠ a) (xb : x ≠ b) (ne : a ≠ b)
    (l : Legal c a b p) (sym : ∀ u v, c u v = c v u) :
    let t := repaint c p a b
    S (t x a) = (if p (c x a) then S (c x b) else S (c x a)) ∧
    S (t x b) = (if p (c x a) then S (c x a) else S (c x b)) := by
  have i := l x xa xb
  rw [sym a x,sym b x] at i
  cases h : p (c x a) <;> simp [repaint,← i,h,Cut.flip,xa,xb,ne.symm]

theorem fixed (xa : x ≠ a) (xb : x ≠ b) {v : V} (va : v ≠ a) (vb : v ≠ b) :
    repaint c p a b x v = c x v := by
  simp [repaint,Cut.flip,xa,xb,va,vb]

/-- A prescribed illegal cut becomes legal exactly by crossing the two diagonals.
The guard on the target marks is external to Legal and is unchanged. -/
theorem opening (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b)
    (ne : a ≠ b) (l : Legal c a b p) (sym : ∀ u v, c u v = c v u) :
    Legal (repaint c p a b) x y S ∧ ¬ Legal c x y S ↔
    (∀ v, v ≠ x → v ≠ y → v ≠ a → v ≠ b → aligned c S x y v) ∧
    p (c x a) ≠ p (c y a) ∧ diag (S (c x a)) (S (c x b)) (S (c y a)) (S (c y b)) := by
  have h : (∀ v, v ≠ x → v ≠ y → v ≠ a → v ≠ b → aligned (repaint c p a b) S x y v) ↔
      (∀ v, v ≠ x → v ≠ y → v ≠ a → v ≠ b → aligned c S x y v) := by
    apply forall_congr'
    intro v
    by_cases e : v = a
    · simp [e]
    by_cases f : v = b
    · simp [f]
    simp only [aligned,fixed xa xb e f,fixed ya yb e f]
  rw [splitLegal xa xb ya yb,splitLegal (c := c) xa xb ya yb,h,← rectangle]
  have g := column (S := S) xa xb ne l sym
  have k := column (S := S) ya yb ne l sym
  simp only [aligned,g.1,g.2,k.1,k.2]
  tauto

def miss (A B : Bool) : ℕ := if A = B then 0 else 1

def mu (U : Finset V) (c : V → V → I) (S : I → Bool) (x y : V) :=
  ∑ v ∈ U, miss (S (c x v)) (S (c y v))

theorem descent {U : Finset V} (ha : a ∈ U) (hb : b ∈ U)
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b)
    (ne : a ≠ b) (l : Legal c a b p) (sym : ∀ u v, c u v = c v u)
    (ht : p (c x a) ≠ p (c y a)) (hs : diag (S (c x a)) (S (c x b)) (S (c y a)) (S (c y b))) :
    mu U c S x y = mu U (repaint c p a b) S x y + 2 := by
  have g := column (S := S) xa xb ne l sym
  have k := column (S := S) ya yb ne l sym
  have m := (rectangle _ _ _ _ _ _).mpr ⟨ht,hs⟩
  have i : mu ((U.erase a).erase b) c S x y =
      mu ((U.erase a).erase b) (repaint c p a b) S x y := by
    apply sum_congr rfl
    intro v hv
    simp only [mem_erase] at hv
    rw [fixed xa xb hv.2.1 hv.1,fixed ya yb hv.2.1 hv.1]
  unfold mu at *
  have hb' := mem_erase.mpr ⟨ne.symm,hb⟩
  have e : S (c x a) ≠ S (c y a) := by unfold diag at hs; grind
  have f : S (c x b) ≠ S (c y b) := by unfold diag at hs; grind
  rw [← add_sum_erase _ _ ha,← add_sum_erase _ _ hb',
      ← add_sum_erase U (fun v => miss (S (repaint c p a b x v)) (S (repaint c p a b y v))) ha,
      ← add_sum_erase _ (fun v => miss (S (repaint c p a b x v)) (S (repaint c p a b y v))) hb',i]
  simp only [g.1,g.2,k.1,k.2,miss,e,f,m.1.1,m.1.2,if_true,if_false]
  omega
end E743.External

namespace E743.External
open Finset E743.Cut E743.Rigid
variable {V I : Type} [DecidableEq V] [DecidableEq I] {x y a b : V}
  {c : V → V → I} {p S : I → Bool}

def Lbit (A B : Bool) : ℤ := if A && !B then 1 else 0

def deg (U : Finset V) (c : V → V → I) (x : V) (i : I) : ℤ :=
  ∑ v ∈ U, if c x v = i then (1 : ℤ) else 0

omit [DecidableEq V] in
theorem count (U : Finset V) (J : Finset I) :
    ∑ i ∈ J, deg U c x i = ∑ v ∈ U, if c x v ∈ J then (1 : ℤ) else 0 := by
  unfold deg
  rw [sum_comm]
  simp

/-- U excludes both endpoints. The edges xy and yx cancel. -/
theorem balance (U : Finset V) (J : Finset I) (hx : x ∉ U) (hy : y ∉ U)
    (sym : c x y = c y x) :
    ∑ i ∈ J, (deg (insert y U) c x i - deg (insert x U) c y i) =
    (∑ v ∈ U, Lbit (decide (c x v ∈ J)) (decide (c y v ∈ J))) -
    ∑ v ∈ U, Lbit (decide (c y v ∈ J)) (decide (c x v ∈ J)) := by
  rw [sum_sub_distrib,count,count,sum_insert hy,sum_insert hx,sym,add_sub_add_left_eq_sub,
    ← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  by_cases h : c x v ∈ J <;> by_cases k : c y v ∈ J <;> simp [Lbit,h,k]

theorem stable {U : Finset V} (ha : a ∈ U) (hb : b ∈ U)
    (xa : x ≠ a) (xb : x ≠ b) (ne : a ≠ b) (l : Legal c a b p)
    (sym : ∀ u v, c u v = c v u) (i : I) :
    deg U (repaint c p a b) x i = deg U c x i := by
  have e := l x xa xb
  rw [sym a x,sym b x] at e
  have d : deg ((U.erase a).erase b) (repaint c p a b) x i =
      deg ((U.erase a).erase b) c x i := by
    apply sum_congr rfl
    intro v hv
    simp only [mem_erase] at hv
    rw [fixed xa xb hv.2.1 hv.1]
  unfold deg at *
  have hb' := mem_erase.mpr ⟨ne.symm,hb⟩
  rw [← add_sum_erase _ _ ha,← add_sum_erase _ _ hb',
    ← add_sum_erase U (fun v => if c x v = i then (1 : ℤ) else 0) ha,
    ← add_sum_erase _ (fun v => if c x v = i then (1 : ℤ) else 0) hb',d]
  cases h : p (c x a) <;> simp [repaint,← e,h,Cut.flip,xa,xb,ne.symm]; omega

/- A diagonal with a mobile tip at a and a donor at b is unusable
in a one-step locked configuration. -/
omit [DecidableEq V] [DecidableEq I] in
theorem trapped {A B P : I → V → Prop} (l : Legal c a b p)
    (sym : ∀ u v, c u v = c v u) (ya : y ≠ a) (yb : y ≠ b)
    (locked : Respect A B P a b (fun i => p i = true))
    (leaf : B (c x a) a) (parent : A (c y b) b) :
    p (c x a) = p (c y a) := by
  have h := (locked b a (.inr ⟨rfl,rfl⟩) _ parent).1 _ leaf
  have g := l y ya yb
  rw [sym a y,sym b y] at g
  grind

/-- s=t+f nonauxiliary rows. At most one row at the residual endpoint
can be a leaf there. At least two leaves per missing row, and at most
f-2 private occupied tips. -/
theorem abundance {s t f present tips bad : ℕ}
    (part : s = t + f) (budget : 2 * present ≤ s + 1)
    (two : 2 * (s - present) ≤ tips) (privateBound : bad + 2 ≤ f) :
    t + 1 ≤ tips - bad := by omega
end E743.External

namespace E743.External
open E743.Cut E743.Rigid Finset
variable {V I : Type} [DecidableEq V] {x y a : V}
  {c : V → V → I} {p S : I → Bool}

/-- The first pair is x,a; the second x,y. Once the second cut is
fixed, each clause reads just one bit of the first cut. -/
theorem common (xa : x ≠ a) (xy : x ≠ y) (ya : y ≠ a)
    (sym : ∀ u v, c u v = c v u) :
    Legal (repaint c p x a) x y S ↔
    S (c x a) = (if p (c y a) then S (c y x) else S (c y a)) ∧
    ∀ z, z ≠ x → z ≠ y → z ≠ a →
      (if p (c x z) then S (c a z) else S (c x z)) = S (c y z) := by
  have u : S (repaint c p x a x a) = S (c x a) := by
    simp [repaint,Cut.flip,xa.symm,sym a x]
  have v : S (repaint c p x a y a) =
      (if p (c y a) then S (c y x) else S (c y a)) := by
    cases e : p (c y a) <;> simp [repaint,Cut.flip,xy.symm,ya,xa.symm,e]
  have r (z : V) (zx : z ≠ x) (za : z ≠ a) : S (repaint c p x a x z) =
      (if p (c x z) then S (c a z) else S (c x z)) := by
    cases e : p (c x z) <;> simp [repaint,Cut.flip,zx,za,e]
  constructor
  · intro h
    refine ⟨u.symm.trans ((h a xa.symm ya.symm).trans v),?_⟩
    intro z zx zy za
    rw [← r z zx za,← fixed (p := p) (c := c) xy.symm ya zx za]
    exact h z zx zy
  rintro ⟨g,k⟩ z zx zy
  by_cases e : z = a
  · subst z
    rw [u,v,g]
  rw [r z zx e,fixed xy.symm ya zx e]
  exact k z zx zy e

/-- Empty domain at one component is witnessed by at most two clauses. -/
theorem conflict {J K : Type} (component : J → K) (ok : J → Bool → Prop) :
    (¬ ∃ t : K → Bool, ∀ j, ok j (t (component j))) ↔
    ∃ i j, component i = component j ∧ ¬ok i false ∧ ¬ok j true := by
  classical
  constructor
  · contrapose!
    intro h
    refine ⟨fun k => decide (∃ i, component i = k ∧ ¬ok i false),?_⟩
    intro j
    dsimp only
    by_cases e : ∃ i, component i = component j ∧ ¬ok i false
    · rw [decide_eq_true e]
      obtain ⟨i,g,b⟩ := e
      exact h i j g b
    rw [decide_eq_false e]
    by_contra s
    exact e ⟨j,rfl,s⟩
  rintro ⟨i,j,e,f,g⟩ ⟨t,h⟩
  have r := h i
  rw [e] at r
  cases l : t (component j)
  · exact f (l ▸ r)
  · exact g (l ▸ h j)

open E743.Finish
variable {U : ∀ k, SimpleGraph (Fin k)} {n : ℕ} {C : V → V → ℕ}
  {T R : ℕ → Bool} {u v : V}

omit [DecidableEq V] in
theorem legalCut (l : Legal C u v T) : Cut0 C u v (fun i => T i = true) :=
  fun z h g => by simp only [l z h g]

theorem symPaint (sym : ∀ i j, C i j = C j i) :
    ∀ i j, repaint C T u v i j = repaint C T u v j i := by
  intro i j
  simp only [repaint,sym i j,sym (Cut.flip u v i) (Cut.flip u v j)]

def marked (B : Base U n V) (i : ℕ) (z : V) := i ∈ Icc 4 n ∧ B.mark i = z

def colours (B : Base U n V) (C : V → V → ℕ) :=
  ∀ k ∈ Icc 4 n, ∀ i j, ¬ B.leaf k i → ¬ B.leaf k j →
    (U k).Adj i j → C (B.old k i) (B.old k j) = k

def step (B : Base U n V) (sym : ∀ i j, C i j = C j i) (e : u ≠ v)
    (h : colours B C) (l : Legal C u v T)
    (g : Guard (marked B) u v (fun i => T i = true)) :=
  rebase B sym e h (legalCut l) g

theorem afterStep (B : Base U n V) (sym : ∀ i j, C i j = C j i) (e : u ≠ v)
    (h : colours B C) (l : Legal C u v T)
    (g : Guard (marked B) u v (fun i => T i = true)) :
    colours (step B sym e h l g) (repaint C T u v) := by
  intro k hk i j a b t
  have w := h k hk i j a b t
  have ne : B.old k i ≠ B.old k j :=
    fun f => t.ne (B.faithful k hk i j a b f)
  have f := sideEq T sym e l ne
  change repaint C T u v (E743.Split.change (fun i => T i = true) u v k (B.old k i))
    (E743.Split.change (fun i => T i = true) u v k (B.old k j)) = k
  have sw (z : V) : Equiv.swap u v z = Cut.flip u v z := by
    simp [Equiv.swap_apply_def,Cut.flip]
  cases r : T k
  · simp [E743.Split.change,r,repaint,w]
  simp [E743.Split.change,r,repaint,sw,f,w,Cut.twice]

def twiceBase (B : Base U n V) (sym : ∀ i j, C i j = C j i) (e : u ≠ v)
    (h : colours B C) (l : Legal C u v T)
    (g : Guard (marked B) u v (fun i => T i = true)) (xy : x ≠ y)
    (k : Legal (repaint C T u v) x y R)
    (q : Guard (marked (step B sym e h l g)) x y (fun i => R i = true)) :
    Base U n V :=
  step _ (symPaint sym) xy (afterStep B sym e h l g) k q
end E743.External

namespace E743.External
/-- The three partitions use pairs among the three matchings:
if two diagonals are opposite to a third, they agree with each other. -/
theorem three {A B C D E F : Bool} (h : diag A B C D) (g : diag E B C F) :
    ¬ diag E A D F := by
  unfold diag at *
  cases A <;> cases B <;> cases E <;> simp_all

/-- Projection mod h in the path construction. Flip a lift by h to
exchange the two possible vertices above the same residue. -/
theorem liftEq (h a b : ℕ) (hp : 0 < h) (eq : a % h = b % h) :
    (a % (2*h) ≠ (b+h) % (2*h)) ↔ a % (2*h) = b % (2*h) := by
  have u := Nat.mod_lt a (show 0 < 2*h by omega)
  have v := Nat.mod_lt b (show 0 < 2*h by omega)
  have r : a % (2*h) % h = b % (2*h) % h := by
    rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _),Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
  rw [← Nat.mod_add_mod b (2*h) h]
  generalize a % (2*h) = x at *
  generalize b % (2*h) = y at *
  by_cases i : x < h
  · rw [Nat.mod_eq_of_lt i] at r
    by_cases j : y < h
    · rw [Nat.mod_eq_of_lt j] at r
      rw [Nat.mod_eq_of_lt (show y + h < 2*h by omega)]
      omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at r
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at r
  by_cases j : y < h
  · rw [Nat.mod_eq_of_lt j] at r
    rw [Nat.mod_eq_of_lt (show y + h < 2*h by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (show h ≤ y by omega),Nat.mod_eq_of_lt (by omega)] at r
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega
end E743.External

/-
Reproducible counterexample E743-O29 (auxiliary method only).

The next 14 lines partition K15 on 0,...,14. Each row gives its mark
(-1 for the gap), then edges as successive pairs. Append a fresh leaf
to the marked vertex of each non-gap row to recover the original tree.
All root orbits are singletons in the respective unrooted cores.
-1 6 13
9 9 10 9 14
5 3 5 4 5 5 10
1 0 7 1 13 7 13 7 14
10 0 9 1 2 1 10 2 9 3 9
13 0 12 2 3 2 6 3 13 4 12 6 12
11 0 5 2 5 4 10 4 11 5 8 8 13 10 13
8 0 2 0 6 2 14 3 7 4 7 6 8 7 11 11 14
3 2 7 3 4 4 13 5 13 5 14 6 9 6 14 7 9 7 10
12 0 3 0 4 1 3 1 6 2 8 4 14 6 11 8 10 8 14 11 12
4 1 5 1 9 2 12 3 8 3 14 4 8 5 12 9 11 10 12 11 13 13 14
6 0 1 0 8 1 7 2 4 2 10 3 12 4 6 5 7 5 11 8 12 10 11 12 14
2 0 10 0 13 1 4 1 11 1 14 2 13 3 6 3 10 6 7 7 12 8 9 8 11 9 12
7 0 11 0 14 1 8 1 12 2 11 3 11 4 9 5 6 5 9 6 10 7 8 9 13 10 14 12 13

Enumeration, independent of the cut criterion. For a,b in each
unordered pair let g_i(v) be the adjacency bit mask at v in row i.
Iterate the kernel over F2 of the columns
   (g_i(a) XOR g_i(b)) AND NOT ((1 << a) OR (1 << b)).
A vector T in this kernel exchanges a,b in the selected rows.
Indeed every total edge multiplicity remains odd, hence is exactly one
by total cardinality. Discard repeated marks. Recompute at step two.
At each finish iterate rows d and each leaf z at y in d. If z is
the mark, accept when y is vacant. Otherwise ask for 1 or 13 as
a subset sum of deg_i(y)-[i=d] over rows not marked at y.
This is the P7 payment test augmented by the P8 vacant-parent rule.
Counts include empty actions and complemented vectors.
Of 4060 partition-preserving first moves, 3772 keep distinct marks.
None works in one step. Among 10050080 ordered legal sequences on
disjoint pairs none works. There are 3925056 sequences with one
shared site, 1496 admitting a P7 payment and 128 more with the
additional rule. The enumeration is computational, not a Lean proof.

Explicit repair. Transpose 0,14 in rows 1,4 (two tips at 9);
then 0,1 in rows 1,6,10. Pay one by row 6 at 1, donor row 12
with tip 4. Five edges change owner. In particular this does NOT
obstruct the desired existential choice over all marked bases.

Why there is always a balanced cut, yet the minimum is inconclusive.
Suppose all direct and single-switch payments fail. Write U for the
two gap endpoints and D for the t non-gap mobile-leaf parents.
By the P7 argument U,D are disjoint and occupied, and all non-gap
mobile tips lie in the f=m-2-t remaining positions. At each x in U,
s=m-2 non-gap rows have total degree s, at most one occurrence
of degree one (it would have to be marked). Each row missing x
has at least two mobile tips: take a terminal internal node in the
original rooted at the deleted leaf. A single child leaf there
would allow self-payment. At most f-2 incidences can be unique
mobile tips at occupied sites. Thus abundance gives at least t+1
choices (i,y) with x absent, y mobile in i and either vacant or
mobile also in another row. Use donor 0, and the other row as payer
or the holder of x for vacancy. The cut {0,i} respects holders and
has exactly one disagreement of either sign: the mate a of x and
the parent b of y in i. However 0 has a mobile leaf at a, and i
is a donor at b. The one-step obstruction forces their bits equal
in every preparatory switch at a,b (trapped). Even after exterior
preparations fixing x,y this reasoning persists as long as every
state is blocked. The minimum mismatch is two in a one-step locked
state, but minimizing it alone does not guarantee an opening.

For an overlapping preparation x,a and target x,y, common reads
one bit per constraint for fixed final cut S. Impose equality for
first-switch components and, when transporting, for the two first
holders. Fix the intermediate holders on x,a and the transported
source of the donor and payer (or vacancy). These add unary tests.
By conflict, impossibility for that choice is witnessed by one
component and at most two tests. For final-only rematching fix the
holders at the union of sites. Outside it the root lists are fixed.
Check an exterior matching on the remaining rows independently,
after excluding any forbidden original tips. Each fixed holder
tests membership by undoing the row permutations, again a unary test.
The existence of a successful choice for every family remains open.
-/
