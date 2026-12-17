import Switch7

/-!
Erdős 743, P8. Rigidity under a single partial transposition.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Uses the auxiliary statements in research/erdos743. This is not a proof
of the existential extension or of the tree packing conjecture.
-/
namespace E743.Rigid
open E743.Split E743.Slide Finset
variable {I V : Type} {c : V → V → I} {a b : V} {S : I → Prop}
  {P : I → V → Prop}

def Cut0 (c : V → V → I) (a b : V) (S : I → Prop) :=
  ∀ z, z ≠ a → z ≠ b → (S (c a z) ↔ S (c b z))
def Guard (P : I → V → Prop) (a b : V) (S : I → Prop) :=
  ∀ i j, P i a → P j b → (S i ↔ S j)
def Unique (P : I → V → Prop) := ∀ i j v, P i v → P j v → i = j

variable [DecidableEq V] [DecidablePred S]

theorem twice (i : I) (v : V) : change S a b i (change S a b i v) = v := by
  by_cases e : S i <;> simp [change,e]

theorem owner (sym : ∀ u v, c u v = c v u) (ne : a ≠ b) :
    (∀ u v, u ≠ v → ∃! i, c (change S a b i u) (change S a b i v) = i) ↔
      Cut0 c a b S := by
  constructor
  · intro h z za zb
    obtain ⟨i,hi,_⟩ := h a z za.symm
    obtain ⟨j,hj,_⟩ := h b z zb.symm
    by_cases e : S i <;> by_cases f : S j <;>
      simp [change,e,f,Equiv.swap_apply_of_ne_of_ne za zb] at hi hj <;> grind
  · intro h u v uv
    let p : I → Bool := fun k => decide (S k)
    have l : Cut.Legal c a b p := by
      intro z za zb
      simp [p,h z za zb]
    have e (i : I) (x : V) : change S a b i x = if p i then Cut.flip a b x else x := by
      by_cases f : S i <;> simp [change,p,f,Cut.flip,Equiv.swap_apply_def]
    simp_rw [e, ← Cut.partition p sym ne l uv]
    exact ⟨_,rfl,fun _ t => t.symm⟩

def move (P : I → V → Prop) (S : I → Prop) [DecidablePred S] (a b : V) :=
  fun i v => P i (change S a b i v)

theorem holders (u : Unique P) : Unique (move P S a b) ↔ Guard P a b S := by
  constructor
  · intro h i j hi hj
    have l := h i j a
    have r := h i j b
    by_cases e : S i <;> by_cases f : S j <;> simp [move,change,e,f] at l r ⊢ <;> grind
  · intro g i j x hi hj
    by_cases e : x = a
    · subst x
      by_cases s : S i <;> by_cases t : S j <;> simp [move,change,s,t] at hi hj <;>
        unfold Unique at u <;> unfold Guard at g <;> grind
    by_cases f : x = b
    · subst x
      by_cases s : S i <;> by_cases t : S j <;> simp [move,change,s,t] at hi hj <;>
        unfold Unique at u <;> unfold Guard at g <;> grind
    by_cases s : S i <;> by_cases t : S j <;>
      simp [move,change,s,t,Equiv.swap_apply_of_ne_of_ne e f] at hi hj <;> exact u i j x hi hj

-- A donor, a unit leaf, and the same-row payment test are all row-local.
def Locked (A B T P : I → V → Prop) :=
  ∀ i v, A i v → ¬ T i v ∧ (∀ j, B j v → i = j) ∧ ∃ k, P k v
def Ends (a b x y : V) := x = a ∧ y = b ∨ x = b ∧ y = a
def Respect (A B P : I → V → Prop) (a b : V) (S : I → Prop) :=
  ∀ x y, Ends a b x y → ∀ i, A i x →
    (∀ j, B j y → (S i ↔ S j)) ∧ ((∀ k, ¬ P k y) → ∀ k, P k x → (S i ↔ S k))

variable {A B T : I → V → Prop}

theorem diff {i j : I} (h : ¬ (S i ↔ S j)) {x y : V} (e : Ends a b x y) :
    change S a b j (change S a b i x) = y := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    by_cases r : S i <;> by_cases t : S j <;> simp_all [change]

theorem equal {i j : I} (h : S i ↔ S j) (x : V) :
    change S a b j (change S a b i x) = x := by
  by_cases r : S i <;> by_cases t : S j <;> simp_all [change]

theorem exactCut (u : Unique P) (l : Locked A B T P) (g : Guard P a b S) :
    Locked (move A S a b) (move B S a b) (move T S a b) (move P S a b) ↔
      Respect A B P a b S := by
  constructor
  · intro h x y e i d
    have q := h i (change S a b i x) (by simpa only [move,twice] using d)
    constructor
    · intro j hj
      by_contra n
      have := q.2.1 j (by rwa [move,diff n e])
      exact n (this ▸ Iff.rfl)
    · intro f j hj
      obtain ⟨k,hk⟩ := q.2.2
      unfold move at hk
      by_cases t : S i ↔ S k
      · rw [equal t] at hk
        rwa [← u k j x hk hj]
      rw [diff t e] at hk
      exact (f _ hk).elim
  · intro h i v d
    let x := change S a b i v
    change A i x at d
    obtain ⟨n,t,k,m⟩ := l i x d
    have z : change S a b i x = v := twice i v
    have step (y : V) (e : Ends a b x y) : (∀ j, B j (change S a b j v) → i = j) ∧
        ∃ j, P j (change S a b j v) := by
      have r := h x y e i d
      rw [← z]
      constructor
      · intro j hj
        by_cases s : S i ↔ S j
        · rw [equal s] at hj
          exact t j hj
        rw [diff s e] at hj
        exact (s (r.1 j hj)).elim
      · by_cases s : S i ↔ S k
        · exact ⟨k,by rwa [equal s]⟩
        by_cases o : ∃ j, P j y
        · obtain ⟨j,hj⟩ := o
          have kj : S k ↔ S j := by
            rcases e with ⟨u1,u2⟩|⟨u1,u2⟩
            · exact g k j (u1 ▸ m) (u2 ▸ hj)
            exact (g j k (u2 ▸ hj) (u1 ▸ m)).symm
          exact ⟨j,by rwa [diff (fun b => s (b.trans kj.symm)) e]⟩
        exact (s (r.2 (not_exists.mp o) k m)).elim
    refine ⟨n,?_⟩
    by_cases e : x = a
    · exact step b (.inl ⟨e,rfl⟩)
    by_cases f : x = b
    · exact step a (.inr ⟨f,rfl⟩)
    have eq (j : I) : change S a b j x = x := by
      by_cases s : S j <;> simp [change,s,Equiv.swap_apply_of_ne_of_ne e f]
    have xv := (eq i).symm.trans z
    simpa only [move,← xv,eq] using And.intro t (show ∃ k, P k x from ⟨k,m⟩)

variable {N : I → V → Finset V}
def Don (N : I → V → Finset V) (P : I → V → Prop) (i : I) (x : V) :=
  (mobile N P i x).Nonempty
def Test (N : I → V → Finset V) (P : I → V → Prop) (n : ℕ) (i : I) (x : V) :=
  (N i x).card = n ∧ ¬ P i x
def Shut (N : I → V → Finset V) (P : I → V → Prop) :=
  Locked (Don N P) (Test N P 1) (Test N P 2) P

theorem relabel :
    Shut (moved N S a b) (move P S a b) =
      Locked (move (Don N P) S a b) (move (Test N P 1) S a b)
        (move (Test N P 2) S a b) (move P S a b) := by
  have t (n : ℕ) : Test (moved N S a b) (move P S a b) n = move (Test N P n) S a b := by
    funext i x
    rw [Test,moved,card_image_of_injective _ (change S a b i).injective]
    rfl
  have d : Don (moved N S a b) (move P S a b) = move (Don N P) S a b := by
    funext i x
    apply propext
    classical
    constructor
    · rintro ⟨u,h⟩
      rw [mobile,mem_filter] at h
      obtain ⟨⟨z,hz,rfl⟩,h1,h2⟩ := (show (∃ z ∈ N i (change S a b i x), change S a b i z = u) ∧ _ from ⟨mem_image.mp h.1,h.2⟩)
      refine ⟨z,?_⟩
      rw [mobile,mem_filter]
      rw [moved,card_image_of_injective _ (change S a b i).injective,twice] at h1
      exact ⟨hz,h1,by simpa only [move,twice] using h2⟩
    · rintro ⟨z,h⟩
      rw [mobile,mem_filter] at h
      refine ⟨change S a b i z,?_⟩
      rw [mobile,mem_filter]
      refine ⟨mem_image_of_mem _ h.1,?_⟩
      rw [moved,card_image_of_injective _ (change S a b i).injective,twice]
      exact ⟨h.2.1,by simpa only [move,twice] using h.2.2⟩
  rw [Shut,d,t,t]

theorem criterion (u : Unique P) (l : Shut N P) (g : Guard P a b S) :
    Shut (moved N S a b) (move P S a b) ↔
    Respect (Don N P) (Test N P 1) P a b S := by
  rw [relabel]
  exact exactCut u l g

omit [DecidableEq V] in
theorem payments [DecidableEq I] [Fintype I] {q : ℕ}
    (tot : ∀ v, ∑ i, (N i v).card = q+1)
    (inc : ∀ i v, P i v → 0 < (N i v).card)
    (prot : ∀ i v, Don N P i v → P i v → 1 < (N i v).card) :
    Shut N P ↔ ∀ i v, Don N P i v → ¬ Pay N P v i 1 ∧ ¬ Pay N P v i q := by
  unfold Shut Locked
  apply forall_congr'
  intro i
  apply forall_congr'
  intro v
  apply forall_congr'
  intro h
  have pos : 0 < (N i v).card := by
    classical
    obtain ⟨w,hw⟩ := h
    rw [mobile,mem_filter] at hw
    exact card_pos.mpr ⟨w,hw.1⟩
  rw [payOne pos,payFull (tot v) (fun k => inc k v) pos (prot i v h)]
  unfold Test
  grind

open E743.Finish
variable {U : ∀ k, SimpleGraph (Fin k)} {n : ℕ} {C : V → V → ℕ} {D : ℕ → Prop}
  [DecidablePred D]

/-- Colour numbers are the original orders. An extra colour can own
the gap, and never enters the set of marks. -/
def rebase (b0 : Base U n V) (sym : ∀ u v, C u v = C v u) (ne : a ≠ b)
    (col : ∀ k ∈ Icc 4 n, ∀ u v, ¬ b0.leaf k u → ¬ b0.leaf k v →
      (U k).Adj u v → C (b0.old k u) (b0.old k v) = k)
    (l : Cut0 C a b D)
    (g : Guard (fun k v => k ∈ Icc 4 n ∧ b0.mark k = v) a b D) :
    Base U n V where
  old k := change D a b k ∘ b0.old k
  leaf := b0.leaf
  mark k := change D a b k (b0.mark k)
  single := b0.single
  pendant := b0.pendant
  parent k h u v e t := congrArg _ (b0.parent k h u v e t)
  faithful k h u v e t eq := b0.faithful k h u v e t ((change D a b k).injective eq)
  distinct := by
    have un : Unique (fun k v => k ∈ Icc 4 n ∧ b0.mark k = v) :=
      fun _ _ _ r s => b0.distinct r.1 s.1 (r.2.trans s.2.symm)
    intro i hi j hj eq
    apply (holders un).mpr g i j (change D a b j (b0.mark j))
    · change change D a b i (b0.mark i) = change D a b j (b0.mark j) at eq
      rw [move,← eq,twice]
      exact ⟨hi,rfl⟩
    rw [move,twice]
    exact ⟨hj,rfl⟩
  packed := by
    intro i hi j hj lt u v w z r s t q e f ex ey
    have uv : b0.old i u ≠ b0.old i v := fun h => e.ne (b0.faithful i hi u v r s h)
    obtain ⟨k,_,h⟩ := (owner sym ne).mpr l _ _ ((change D a b i).injective.ne uv)
    simp only [Function.comp_apply] at ex ey
    apply lt.ne
    apply Eq.trans (b := k)
    · apply h
      rw [twice,twice]
      exact col i hi u v r s e
    symm
    apply h
    rw [ex,ey,twice,twice]
    exact col j hj w z t q f
end E743.Rigid

namespace E743.Cut
open Finset E743.Rematch
variable {V I : Type} [DecidableEq V] {X : Finset V} {L K E : I → Finset V}
  {M : Finset I}

/-- Delete the two special columns before finding the least maximum block.
The reference lists may already allow both columns for every active row. -/
theorem twoColumns [Fintype I] (size : X.card ≤ 2)
    (extL : ∀ i, L i \ X = E i) (extK : ∀ i, K i \ X = E i)
    (active : ∀ i, (L i ∩ X).Nonempty → (K i ∩ X).Nonempty)
    (ok : SDR L) (b : Block E univ M) :
    SDR K ↔ (val E M = 2 → 2 ≤ (M.biUnion K ∩ X).card) := by
  have tally (A : I → Finset V) (e : ∀ i, A i \ X = E i) (S : Finset I) :
      (S.biUnion A \ X) = S.biUnion E := by
    ext x
    simp only [mem_sdiff,mem_biUnion,← e]
    grind
  have count (A : I → Finset V) (e : ∀ i, A i \ X = E i) (S : Finset I) :
      (S.biUnion A).card = (S.biUnion E).card + (S.biUnion A ∩ X).card := by
    rw [← tally A e]
    exact (card_sdiff_add_card_inter _ _).symm
  have ref (S : Finset I) : val E S ≤ ((S.biUnion L ∩ X).card : ℤ) := by
    have q := (all_card_le_biUnion_card_iff_existsInjective' L).mpr ok S
    rw [count L extL] at q
    unfold val
    omega
  have ub (S : Finset I) : val E S ≤ 2 :=
    (ref S).trans (by exact_mod_cast (card_le_card (inter_subset_right (s₁ := S.biUnion L))).trans size)
  unfold SDR
  rw [← all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · intro h eq
    specialize h M
    rw [count K extK] at h
    unfold val at eq
    omega
  · intro h S
    rw [count K extK]
    suffices q : val E S ≤ ((S.biUnion K ∩ X).card : ℤ) by unfold val at q; omega
    by_cases u : val E S = 2
    · have top := b.1.2 S (subset_univ _)
      have o := ub M
      have sub : M ⊆ S := b.2 S ⟨subset_univ _,fun W _ => u ▸ ub W⟩
      have z := (h (by omega)).trans (card_le_card
        (inter_subset_inter (biUnion_subset_biUnion_of_subset_left K sub) (Subset.refl X)))
      omega
    by_cases a : 0 < val E S
    · have t := ref S
      obtain ⟨x,r⟩ := card_pos.mp (show 0 < (S.biUnion L ∩ X).card by omega)
      obtain ⟨l,d⟩ := mem_inter.mp r
      obtain ⟨i,hi,f⟩ := mem_biUnion.mp l
      obtain ⟨y,p⟩ := active i ⟨x,mem_inter.mpr ⟨f,d⟩⟩
      have q : 0 < (S.biUnion K ∩ X).card := card_pos.mpr
        ⟨y,mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,(mem_inter.mp p).1⟩,(mem_inter.mp p).2⟩⟩
      have := ub S
      omega
    omega
end E743.Cut

namespace E743.Fork.Donor
open SimpleGraph
variable {I V : Type} [DecidableEq I] [DecidableEq V]
  {G : I → SimpleGraph V} {d : I} {y z : V}

/-- Prune the light side. The OLD donor tip can carry its own mark.
Old marks remain distinct and avoid the new marked vertex y.
For a selected subset not containing d the same statement works with
a-1 transferred spokes on the light side. -/
theorem markedTip (H : Donor G d y z) (P : I → V → Prop) (old : Rigid.Unique P)
    (free : ∀ i, ¬ P i y) (p : I → Bool) (stay : p d = false) :
    (∀ i j u v, P i u → P j v → place d y z p i u = place d y z p j v → i = j) ∧
    (∀ i u, P i u → place d y z p i u ≠ some y) ∧
    (∀ i j, i ≠ j → Disjoint ((G i).map (place d y z p i)).edgeSet
      ((G j).map (place d y z p j)).edgeSet) ∧
    ∀ b : Bool, ∀ i, ¬ ((G i).map (place d y z p i)).Adj (side y b) (some z) := by
  have mark (i : I) (u : V) (m : P i u) :
      place d y z p i u = if i = d ∧ u = z then none else some u := by
    unfold place start
    split
    · next t => simp [t.1,stay,switch]
    exact outside _ (fun e => free i (e ▸ m))
  refine ⟨?_,?_,H.disjoint p,fun b => (H.vacant p H.edge.ne b H.edge.symm).mpr (.inl rfl)⟩
  · intro i j u v r s e
    rw [mark i u r,mark j v s] at e
    split at e <;> split at e <;> simp at e <;> unfold Rigid.Unique at old <;> grind
  · intro i u r
    rw [mark i u r]
    split
    · simp
    exact fun e => free i ((Option.some.inj e) ▸ r)

theorem light (H : Donor G d y z) (P : I → V → Prop) (old : Rigid.Unique P)
    (free : ∀ i, ¬ P i y) :
    let f := place d y z (fun _ => false)
    (∀ i j u v, P i u → P j v → f i u = f j v → i = j) ∧
    (∀ i u, P i u → f i u ≠ some y) ∧
    (∀ i j, i ≠ j → Disjoint ((G i).map (f i)).edgeSet ((G j).map (f j)).edgeSet) ∧
    (∀ i, ¬ ((G i).map (f i)).Adj (some y) (some z)) ∧
    ∀ v, v ≠ y → ∀ i, ¬ ((G i).map (f i)).Adj none (some v) := by
  obtain ⟨u,e,g,b⟩ := markedTip H P old free (fun _ => false) rfl
  refine ⟨u,e,g,b false,?_⟩
  intro v ne
  obtain ⟨i,hi,_⟩ := H.cover y v ne.symm
  exact (H.vacant (fun _ => false) ne true hi).mpr (.inr (by decide))
end E743.Fork.Donor

namespace E743.Rigid
open E743.Cut E743.Split
variable {I V : Type} [DecidableEq V] {a b x y : V} {c : V → V → I}
  {S : I → Prop} {p : I → Bool}

/-- Repair a cut at x,y by a preparatory switch on two exterior
positions a,b. Here x gets exchanged and y stays. The cut S may be
arbitrary. This can be used to lower a mismatch potential as well. -/
theorem cross (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b)
    (ne : a ≠ b) (l : Legal c a b p)
    (mx : p (c x a) = true) (my : p (c y a) = false)
    (plain : ∀ z, z ≠ x → z ≠ y → z ≠ a → z ≠ b → (S (c x z) ↔ S (c y z)))
    (ab : S (c x a) ↔ S (c y b)) (ba : S (c x b) ↔ S (c y a))
    (sym : ∀ u v, c u v = c v u) :
    Cut0 (repaint c p a b) x y S := by
  have i := l x xa xb
  have j := l y ya yb
  rw [sym a x,sym b x] at i
  rw [sym a y,sym b y] at j
  intro z zx zy
  by_cases u : z = a
  · subst z
    simpa [repaint,mx,my,Cut.flip,xa,xb] using ba
  by_cases v : z = b
  · subst z
    simpa [repaint,← i,← j,mx,my,Cut.flip,xa,xb,ne.symm] using ab
  simpa [repaint,Cut.flip,xa,xb,ya,yb,u,v] using plain z zx zy u v

/- A cycle of simultaneous changes of pruning. Its new tips need
not all agree. The new labelled incidences are a permutation of
the old ones; the same permutation, reversed, cycles the marks. -/
omit [DecidableEq V] in
theorem reroot (s : Equiv.Perm I) (mark tip : I → V) (inj : Function.Injective mark) :
    Function.Injective (mark ∘ s) ∧ Set.range (mark ∘ s) = Set.range mark ∧
    (∀ i, (mark i,tip (s.symm i)) = (mark (s (s.symm i)),tip (s.symm i))) ∧
    Set.range (fun i => (mark i,tip (s.symm i))) =
    Set.range (fun i => (mark (s i),tip i)) := by
  refine ⟨inj.comp s.injective,?_,by simp,?_⟩
  · ext x
    exact ⟨fun ⟨i,h⟩ => ⟨s i,h⟩,fun ⟨i,h⟩ => ⟨s.symm i,by simpa using h⟩⟩
  ext x
  exact ⟨fun ⟨i,h⟩ => ⟨s.symm i,by simpa using h⟩,fun ⟨i,h⟩ => ⟨s i,by simpa using h⟩⟩

omit [DecidableEq V] in
theorem cyclePay [DecidableEq I] (N : I → V → Finset V) (P : I → V → Prop)
    {i : I} {q t w : V} (changed : q ≠ t) (marks : ∀ v, P i v → v = t)
    (colour : (N i q).card = 2) (leaf : (N i w).card = 1)
    (edge : w ∈ N i q) (wt : w ≠ t) :
    Don N P i q ∧ E743.Slide.Pay N P q i 1 := by
  classical
  refine ⟨⟨w,?_⟩,(E743.Slide.payOne (by omega : 0 < (N i q).card)).mpr
    (.inl ⟨colour,fun h => changed (marks _ h)⟩)⟩
  rw [E743.Slide.mobile,Finset.mem_filter]
  exact ⟨edge,leaf,fun h => wt (marks _ h)⟩
end E743.Rigid

namespace E743.Rigid
/-- A literal is a function of the free component bits. There is an
orientation displaying two different endpoints iff the active literals
are not all the same function. No exchange of quantifiers is assumed. -/
theorem common {I J : Type} (F : I → J → Bool) (A : Set I) :
    (∀ z, ∀ i ∈ A, ∀ j ∈ A, F i z = F j z) ↔
      ∀ i ∈ A, ∀ j ∈ A, F i = F j :=
  ⟨fun h i hi j hj => funext fun z => h z i hi j hj,
   fun h z i hi j hj => congrFun (h i hi j hj) z⟩

/-- Projecting the coloured terminal arrows at w to marks is a partial
permutation. On paths with different endpoints, the number of path ends
is at least the number of non-loop arrows divided by the length bound. -/
theorem paths {I : Type} (U : Finset I) (length : I → ℕ) (k : ℕ)
    (bound : ∀ i ∈ U, length i < k) :
    (∑ i ∈ U, length i) + U.card ≤ U.card * k := by
  have w := Finset.sum_le_sum (s := U) (f := fun i => length i + 1)
    (g := fun _ => k) (fun i hi => bound i hi)
  simpa [Finset.sum_add_distrib] using w
end E743.Rigid

namespace E743.Wheel
/-- Antipodes are in opposite halves modulo 2b if h = b mod 2b. -/
theorem bandFlip {h b : ℕ} (hb : h % (2*b) = b) (pos : 0 < b) (x : ℕ) :
    (x+h) % (2*b) < b ↔ b ≤ x % (2*b) := by
  rw [Nat.add_mod, hb]
  have u := Nat.mod_lt x (show 0 < 2*b by omega)
  by_cases a : x % (2*b) < b
  · rw [Nat.mod_eq_of_lt (by omega : x % (2*b)+b < 2*b)]
    omega
  rw [Nat.mod_eq_sub_mod (show 2*b ≤ x % (2*b)+b by omega),
    Nat.mod_eq_of_lt (by omega : x % (2*b)+b-2*b < 2*b)]
  omega

/-- Different translations separate the anchors. Hall separates the
other residues. This third separation is between the two types of marks. -/
theorem bandSeparate {h b : ℕ} (hb : h % (2*b) = b) (pos : 0 < b)
    {i j c r : ℕ} (left : (i+c) % (2*b) < b) (right : (j+c) % (2*b) < b)
    (same : r % (2*b) = c % (2*b)) :
    (i+c) % (2*h) ≠ (j+r+h) % (2*h) := by
  have z : 2*b ∣ 2*h := by
    have e := Nat.mod_add_div h (2*b)
    rw [hb] at e
    refine ⟨1 + 2 * (h/(2*b)),?_⟩
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (2*b) 2]
    omega
  have e : (j+r) % (2*b) < b := by
    rw [Nat.add_mod,same,← Nat.add_mod]
    exact right
  intro eq
  have k := congrArg (fun t => t % (2*b)) eq
  rw [Nat.mod_mod_of_dvd _ z,Nat.mod_mod_of_dvd _ z] at k
  rw [k] at left
  exact (Nat.not_le.mpr e) ((bandFlip hb pos _).mp left)
end E743.Wheel

/-
Written consequences and finite certificates, separate from the Lean
declarations. See also Rematch.lean and Switch7.lean on this branch.

In a marked base on m vertices there are m-2 trees with 2,...,m-1
edges plus one unmarked edge (row 0). Restore each original by adding
one leaf at its mark. Distinct marks leave two vacant positions.
The new top has a path y-z-x with a,b positive leaves at the two ends,
a+b=m-1. The marked extension seeks to delete one of these leaves,
enlarge the host by x and use the enlarged base in Finish.Base.packing.
Neither this general extension nor the conjecture has been proved here.

For x,y join the owners of xv,yv for all other v. Add an edge between
the two mark holders if present. The first graph tests edge switches
(owner), the augmented graph also transports marks (holders, rebase).
Respect is tested in both directions. A donor has a mobile leaf and is
itself marked at the pivot only in degree at least two. All marked
vertices have positive degree in their own rows. The degree total is
m-1 at every site. Thus payments applies, including row zero as donor
or payer. Under failure of both payments before the move, criterion
shows failure after every transported switch iff for every pivot p and
other w each donor at p is linked to each mobile leaf row at w in the
augmented graph, and, when w is vacant, to the holder of p in the
first graph. The latter holder exists by failure of the full payment.
Indeed linkage means no cut can separate the given colours. Edges pw
are fixed as unordered pairs. No other position changes its tests.

There is a further option beyond those two tests. If y is vacant and
z is any leaf at y (even the donor's MARK), replace z by the new x.
Place the pruned top on yz and all xv except xy, marked at y. The
removed leaf is the one at the light end. The old mark on z, if any,
now lies at x. The old auxiliary is dropped in its new location.
More generally swap y,x afterwards on rows excluding the donor with
total degree a-1 at y. The free spokes are yv for transferred rows
and xv for the rest, with both yz,xz free. Thus there are a-1 and b
leaves and the new mark stays at y. See markedTip, light and vacant.
Consequently global failure forces the parent of EVERY leaf to be
occupied and linked to its leaf row against both vacancies.

For a fixed switch p,w, require some component bits, e.g. moving a
donor d with tip z at p and keeping a payer j at w. In the original
root orbits ban z in d and w in j (no bans on the unmarked row).
Transport these bans with the rows, also when z=w. For the preceding
light-side option instead move d and require final w vacant, without
banning z. Alternatively guess both final holders including vacancies,
discard repeats and inconsistent bits, then match all remaining rows
outside {p,w}. These exterior lists never depend on the bits.

Here is a single common Hall certificate, avoiding all holder guesses.
For the two-site problem write E for the exterior lists. First give
each row touching the two sites access to both. Failure already at
this relaxation excludes every orientation. Otherwise take M to be
the least maximizer for E. Its deficiency is at most two. By
twoColumns, deficiency below two permits any consistent orientation.
At two, exactly the union of the actual options on M must show both
sites. Each such incidence on M is a literal (original side XOR the
colour's component bit). After substituting forced bits, failure for
ALL orientations is equivalent to all literals being the same function.
Indeed two different functions differ somewhere. If an SDR existed
before the switch, both sides occurred on M. Hence a collapse can only
be to a constant. All active incidences of M were in forced components,
on opposite initial sides for opposite bits. This is stronger than a
restriction on just the two currently selected holders. For the one
remaining site (w left vacant), exterior deficiency above one fails,
zero suffices, and at one it is enough to activate that site on M.
The latter follows directly by Hall since all positive sets contain M.
One maximum exterior matching suffices to find M by alternating search
from unmatched rows. Every maximizing family contains the unmatched
rows and is closed under following an allowed edge to its matched row.
The reached rows attain the deficit since every reached site is matched.

Propagation. For a preliminary switch a,b disjoint from x,y the only
nontrivial change to the augmented graph for x,y is to cross the two
edges indexed by a,b. This is feasible iff the owners of xa and ya
are in different augmented components for a,b. Indeed both x-edges
exchange together, as do both y-edges. Exchanging neither or both
leaves the multigraph unchanged up to edge order. Thus a cut openable
in this way has exactly two old crossings in opposite directions
(see cross). Recompute the graphs for intersecting switches.

A cycle of distinct rows with marks q_i can also be re-pruned if
row i has a mobile tip w_i at q_(i+1), and w_(i-1) equals w_i or
is absent in row i. Delete q_(i+1) w_i, add q_i w_(i-1), mark q_(i+1).
Edges and marks are permuted. Restore one leaf to see the same original
tree in each row. An old marked leaf now has unprotected degree two
and pays one. With a common tip w this exchanges w and the shared
restored leaf on a cycle of the arrows from marks to parents of w.

Even order supplement to Rematch.lean. For m=2h let b be the largest
power of 2 dividing h. Use the finite Walecki order W from that file.
Suppose lengths m-1,m-2 can mark the same offset t from an end.
In every pair l,m-1-l for 2<=l<h orient one path to allow t and the
other to allow u measured from its outer end with W_u = W_t mod 2b.
Then a marked path base exists. Give the h-2 pairs distinct translations
i mod h with i+W_u distinct mod h by Marshall Hall Jr. (Proc. AMS 3
(1952), 584-587, append two dummy differences making the sum zero).
Use the two unused translations for the whole path and the length
m-2 path with its one-edge complement. Lift i modulo 2h so i+W_t
lies in the lower half modulo 2b, possible by bandFlip. Reversing W
is translation by h, so on each pair the opposite mark is i+W_u+h.
It lies in the other half by bandSeparate. Both sets are injective.
This sufficient condition allows nonconstant offsets. It does not
settle arbitrary prescribed roots.

Reproducible counterexamples to auxiliary one-step claims. Data are
[edge lists, marks]. Use zero-based rows and unordered edges. To check
a certificate enumerate unordered site pairs and all subsets of rows,
swap those two sites on the subset, keep exactly edge partitions.
Try distinct marks in the transported rooted automorphism orbits.
For each leaf z at y not marked in row d, form all subset sums of
deg_i(y)-[i=d] over rows not marking y. Check 1 and m-2.

K13. All transported switches fail the original payments. Of
78*4096 masks, 1752 partition and 1640 transport marks injectively.
Only row 2 has multiple options {7,9,11}. Rematching gives 32 winning
assignments. The new light-side option also works directly at 6.
[[[[1,4]],[[2,5],[5,11]],[[7,8],[8,9],[8,11]],[[4,8],[6,12],[8,12],[11,12]],[[0,6],[2,12],[5,6],[5,12],[10,12]],[[0,12],[1,2],[1,12],[2,11],[7,12],[10,11]],[[0,4],[0,9],[3,7],[3,9],[3,10],[4,6],[6,11]],[[0,10],[0,11],[1,11],[2,3],[3,5],[3,6],[5,7],[7,10]],[[0,1],[0,2],[1,7],[2,10],[3,4],[4,7],[6,9],[9,10],[9,11]],[[0,5],[0,7],[1,3],[1,9],[2,8],[3,8],[4,9],[4,10],[5,10],[6,8]],[[0,8],[1,6],[1,8],[2,6],[2,7],[4,5],[4,11],[5,9],[7,11],[8,10],[9,12]],[[0,3],[1,5],[1,10],[2,4],[2,9],[3,11],[3,12],[4,12],[5,8],[6,7],[6,10],[7,9]]],[null,5,9,4,0,10,11,1,3,7,12,8]]

K15. All root orbits are singletons. Of 105*16384 masks, 4008
partition and 3848 transport marks injectively. None succeeds even
allowing a marked tip at a vacant parent. The original of row 2 has
four leaves. Swap 9,14 in rows 6,10 and then 3,8 in rows 4,10,11,12,13.
Now use donor 2 at 3 with tip 2 and pay with row 13. Thus this does
not obstruct two switches or the existential inductive claim.
[[[[1,9]],[[5,11],[5,14]],[[2,3],[3,10],[3,11]],[[3,4],[3,6],[6,11],[6,14]],[[0,4],[0,8],[0,14],[1,2],[1,14]],[[0,1],[0,12],[1,7],[4,7],[7,10],[12,13]],[[0,2],[0,5],[2,8],[4,5],[5,10],[8,14],[9,14]],[[2,6],[6,8],[6,13],[7,9],[7,12],[9,11],[10,11],[10,13]],[[1,4],[2,7],[4,11],[5,7],[5,9],[7,14],[8,10],[8,11],[9,10]],[[0,9],[0,13],[2,12],[3,8],[3,9],[4,8],[4,14],[7,13],[10,12],[12,14]],[[1,6],[1,11],[2,9],[2,14],[4,6],[5,12],[5,13],[6,10],[8,9],[8,13],[11,12]],[[0,3],[1,8],[1,10],[2,10],[2,11],[3,5],[4,13],[5,6],[6,12],[8,12],[11,13],[13,14]],[[0,6],[0,10],[1,3],[1,12],[2,4],[2,13],[3,7],[3,14],[4,12],[6,9],[7,8],[7,11],[9,13]],[[0,7],[0,11],[1,5],[1,13],[2,5],[3,12],[3,13],[4,9],[4,10],[5,8],[6,7],[9,12],[10,14],[11,14]]],[null,5,3,4,2,13,9,12,1,7,14,0,10,6]]
-/
