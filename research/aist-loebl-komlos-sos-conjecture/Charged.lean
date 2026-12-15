import Lists

/-!
# Rooted two-list inequality with demands activated at low images

LKS-17, @rafajero with Codex. Based on Lists.lean and the argument of
Next.md §8. The permutation proof in Erdos548.lean is by GPT-6 Astra
in the FrontierMath Erdős benchmark (Tom Adamczewski, Thomas Bloom,
Epoch AI). Adapted from github.com/tadamcz/erdos548, Git blob
393c2e60a872d00f4a9df6b40fbb2a518eff18dc. Apache 2.0, see
ES-NOTICE.md and ES-LICENSE.

The charge is paid one unit at a time. A later mark supplies one extra
vertex. For the edge, use reversal to move the root from the endpoint
with demand to the other endpoint. All copies used in a branch include
the optional leaves, so the prefix rotation applies without modification.
-/

open SimpleGraph Erdos548 Finset LKS.Lists
namespace LKS.Charged
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable
variable {U V : Type} [DecidableEq V]

/-- A core copy together with its disjoint sets of reserved leaf images. -/
def valid [Fintype U] [DecidableEq U] (T : SimpleGraph U) (R : Finset U)
    (G : SimpleGraph V) (X Y low : Finset V) (t : U → ℕ) : Prop :=
  ∃ f : T.Copy G, (∀ i ∈ R, f i ∈ X) ∧ (∀ i ∈ Rᶜ, f i ∈ Y) ∧
    ∃ W : U → Finset V, (∀ i, (W i).card = if f i ∈ low then t i else 0) ∧
    (∀ i, ∀ v ∈ W i, v ∈ X ∧ G.Adj (f i) v ∧ ∀ j, v ≠ f j) ∧
    (∀ i j, i ≠ j → Disjoint (W i) (W j))

/-- The head b and the prefix S contain both the core and every reservation. -/
def family (T : SimpleGraph U) (r : U) (c : U → Bool)
    (G : SimpleGraph V) (L : Bool → Finset V) (low : Finset V) (t : U → ℕ)
    (b : V) (S : Finset V) : Prop :=
  ∃ f : T.Copy G, f r = b ∧ (∀ i, f i ∈ L (c i)) ∧ (∀ i, f i ∈ insert b S) ∧
    ∃ W : U → Finset V, (∀ i, (W i).card = if f i ∈ low then t i else 0) ∧
    (∀ i, ∀ v ∈ W i, v ∈ L true ∧ G.Adj (f i) v ∧ ∀ j, v ≠ f j) ∧
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ (∀ i, W i ⊆ S)

noncomputable def count (T : SimpleGraph U) (r : U) (c : U → Bool)
    (G : SimpleGraph V) (L : Bool → Finset V) (low : Finset V) (t : U → ℕ)
    (l : List V) : ℕ :=
  fullWordCount l (mark G L (c r)) (family T r c G L low t)

/-- At most one cut per permutation with a head in X may be lost. -/
lemma loss (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l)
    (N : V → V → Prop) (A B : V → Finset V → Prop) (X : Finset V)
    (root : ∀ b S, A b S → b ∉ X → B b S)
    (step : ∀ b S R w, S ⊆ R → N b w → w ∈ R → w ∉ S → A b S → B b R) :
    fullWordCount l N A ≤ fullWordCount l N B + X.card * (l.length-1).factorial := by
  classical
  let D := fullGoodWordCuts l N A
  let E := fullGoodWordCuts l N B
  let F := fun b => (permutationWords (l.erase b)).image (List.cons b)
  have bound : (X.biUnion F).card ≤ X.card * (l.length-1).factorial := by
    apply card_biUnion_le_card_mul
    intro b _
    apply card_image_le.trans
    rw [permutationWords_card _ (hl.erase b),List.length_erase_of_mem (hall b)]
  have first : ∀ p ∈ D \ E, ∀ j, j < p.2 → ¬FullWordQualifies N A p.1 j := by
    rintro ⟨u,k⟩ hp j hj hgood
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    obtain ⟨perm,hk,b,q,rfl,hm,hA⟩ := (mem_fullGoodWordCuts _ _ _ u k).mp ha
    apply hb
    refine (mem_fullGoodWordCuts _ _ _ _ _).mpr ⟨perm,hk,b,q,rfl,hm,?_⟩
    have hkq : k ≤ q.length := by rw [← perm.length_eq,List.length_cons] at hk; omega
    have hnd := (List.nodup_cons.mp (perm.nodup_iff.mpr hl)).2
    have hjk : j < k := hj
    have hs := ((fullWordQualifies_cons N A b q j).mp hgood).2
    obtain ⟨pos,hw⟩ := (markedEnd_take_iff (N b) q k hkq).mp hm
    apply step b _ _ _ _ hw _ _ hs
    · intro v hv
      apply List.mem_toFinset.mpr
      have h := List.mem_toFinset.mp hv
      have hh : v ∈ (q.take k).take j := by simpa only [List.take_take,min_eq_left hjk.le,min_eq_right hjk.le] using h
      exact List.mem_of_mem_take hh
    · apply List.mem_toFinset.mpr
      have he : k-1 < (q.take k).length := by simp only [List.length_take]; omega
      simpa only [List.getElem_take] using List.getElem_mem (l := q.take k) he
    · intro h
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp h)
      rw [List.getElem_take] at he
      have eq := hnd.getElem_inj_iff.mp he
      rw [List.length_take] at hi
      omega
  have small : (D \ E).card ≤ X.card * (l.length-1).factorial := by
    refine le_trans ?_ bound
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨u,k⟩ hp
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
      obtain ⟨perm,hk,b,q,rfl,hm,hA⟩ := (mem_fullGoodWordCuts _ _ _ u k).mp ha
      have bx : b ∈ X := by
        by_contra hn
        exact hb ((mem_fullGoodWordCuts _ _ _ _ _).mpr
          ⟨perm,hk,b,q,rfl,hm,root b _ hA hn⟩)
      exact mem_biUnion.mpr ⟨b,bx,mem_image.mpr
        ⟨q,(mem_permutationWords _ _).mpr (List.cons_perm_iff_perm_erase.mp perm).2,rfl⟩⟩
    · intro p hp q hq he
      have a := (mem_fullGoodWordCuts l N A p.1 p.2).mp (mem_sdiff.mp hp).1
      have b := (mem_fullGoodWordCuts l N A q.1 q.2).mp (mem_sdiff.mp hq).1
      apply Prod.ext he
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact first q hq _ h (he ▸ a.2.2)
      · exact first p hp _ h (he.symm ▸ b.2.2)
  have := card_le_card (show D ⊆ E ∪ (D \ E) by
    intro p hp
    by_cases h : p ∈ E
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩))
  exact this.trans ((card_union_le _ _).trans (Nat.add_le_add_left small _))

/-- Raise the demand at one root of color false by one. -/
lemma unitCharge (T : SimpleGraph U) (r : U) (c : U → Bool) (hr : c r = false)
    (G : SimpleGraph V) (L : Bool → Finset V) (low : Finset V) (t u : U → ℕ)
    (same : ∀ i, i ≠ r → t i = u i) (inc : t r + 1 = u r)
    (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l) :
    count T r c G L low t l ≤ count T r c G L low u l +
      (L false ∩ low).card * (l.length-1).factorial := by
  classical
  apply loss l hl hall
  · rintro b S ⟨f,fr,fc,span,W,sz,ok,dis,ws⟩ hn
    refine ⟨f,fr,fc,span,W,?_,ok,dis,ws⟩
    intro i
    rw [sz]
    by_cases hi : i = r
    · subst i
      have non : f r ∉ low := fun h => hn (mem_inter.mpr
        ⟨by rw [← fr,← hr]; exact fc r,fr ▸ h⟩)
      rw [if_neg non,if_neg non]
    rw [same i hi]
  rintro b S R w sub ⟨_,wc,adj⟩ wr nS ⟨f,fr,fc,span,W,sz,ok,dis,ws⟩
  have nw (i) : w ∉ W i := fun h => nS (ws i h)
  have nf (j) : w ≠ f j := by
    intro h
    exact nS ((mem_insert.mp (span j)).resolve_left (fun hj => adj.ne (h.trans hj).symm) |>
      fun hj => h.symm ▸ hj)
  let Z := fun i => if i = r ∧ f r ∈ low then insert w (W i) else W i
  refine ⟨f,fr,fc,fun i => insert_subset_insert b sub (span i),Z,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i = r
    · subst i
      by_cases h : f r ∈ low
      · simp only [Z,if_pos (And.intro rfl h),card_insert_of_notMem (nw r),sz,if_pos h,inc]
      simp [Z,h,sz]
    simp [Z,hi,sz,same i hi]
  · intro i v hv
    unfold Z at hv
    split at hv
    · rename_i h
      rcases mem_insert.mp hv with rfl|h'
      · rw [h.1,fr]
        rw [hr] at wc
        exact ⟨wc,adj,nf⟩
      exact ok _ _ h'
    exact ok _ _ hv
  · intro i j h
    apply Finset.disjoint_left.mpr
    intro v hi hj
    unfold Z at hi hj
    split at hi <;> split at hj
    · rename_i a b'
      exact h (a.1.trans b'.1.symm)
    · rcases mem_insert.mp hi with rfl | hv
      · exact nw j hj
      exact Finset.disjoint_left.mp (dis _ _ h) hv hj
    · rcases mem_insert.mp hj with rfl | hv
      · exact nw i hi
      exact Finset.disjoint_left.mp (dis _ _ h) hi hv
    exact Finset.disjoint_left.mp (dis _ _ h) hi hj
  intro i
  unfold Z
  split
  · exact insert_subset wr ((ws i).trans sub)
  exact (ws i).trans sub

/-- Cost of restoring an arbitrary demand at one root. -/
lemma charge (T : SimpleGraph U) (r : U) (c : U → Bool)
    (G : SimpleGraph V) (L : Bool → Finset V) (low : Finset V) (t u : U → ℕ)
    (same : ∀ i, i ≠ r → t i = u i) (zero : t r = 0) (supp : c r = true → u r = 0)
    (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l) :
    count T r c G L low t l ≤ count T r c G L low u l +
      u r * ((L false ∩ low).card * (l.length-1).factorial) := by
  classical
  let d : ℕ → U → ℕ := fun n i => if i = r then n else t i
  have dd : d (u r) = u := by
    funext i
    by_cases hi : i = r
    · simp [d,hi]
    simp [d,hi,same i hi]
  suffices h : ∀ n, n ≤ u r → count T r c G L low t l ≤ count T r c G L low (d n) l +
      n * ((L false ∩ low).card * (l.length-1).factorial) by
    simpa only [dd] using h (u r) le_rfl
  intro n
  induction n with
  | zero =>
    have eq : d 0 = t := by
      funext i
      by_cases h : i = r <;> simp [d,h,zero]
    simp [eq]
  | succ n ih =>
    intro hn
    have hr : c r = false := by
      cases hc : c r
      · rfl
      have := supp hc
      omega
    have h := unitCharge T r c hr G L low (d n) (d (n+1))
      (fun i hi => by simp [d,hi]) (by simp [d]) l hl hall
    have := ih (by omega)
    rw [Nat.succ_mul]
    omega

omit [DecidableEq V] in
/-- Shape and new prefix at a reversed cut. -/
lemma reversal (b w : V) (q p : List V) (k : ℕ) (hk : k ≤ q.length)
    (hp : q.take k = p ++ [w]) :
    ∃ a : List V, reverseWordAt (b::q) (k+1) = w::a ∧
      a.take k = p.reverse ++ [b] := by
  let z := q.drop k
  have hq : q=p++w::z := by
    have he := List.take_append_drop k q
    rw [hp] at he
    simpa only [List.append_assoc,List.singleton_append] using he.symm
  have hpk : p.length+1=k := by
    have he := congrArg List.length hp
    simp only [List.length_take,List.length_append,List.length_singleton] at he
    omega
  refine ⟨p.reverse++b::z.reverse,?_,?_⟩
  · rw [hq,← hpk]
    simpa only [Nat.add_assoc] using reverseWordAt_decomposition b w p z
  have he : p.reverse++b::z.reverse=(p.reverse++[b])++z.reverse := by
    simp only [List.append_assoc,List.singleton_append]
  have hlen : (p.reverse++[b]).length=k := by
    simp only [List.length_append,List.length_reverse,List.length_singleton]
    exact hpk
  rw [he,← hlen,List.take_left]

/-- A sufficient test for the rooted edge, with reservations only at s. -/
lemma edgePlacement [Fintype U] (T : SimpleGraph U) (r s : U) (e : T.Adj r s)
    (ht : Fintype.card U = 2) (c : U → Bool) (flip : c r = !c s)
    (G : SimpleGraph V) (L : Bool → Finset V) (low : Finset V) (t : U → ℕ)
    (zero : t r = 0) (w b : V) (S Z : Finset V)
    (h : mark G L (c s) b w) (hb : b ∈ S)
    (size : Z.card = if b ∈ low then t s else 0)
    (ok : ∀ v ∈ Z, v ∈ L true ∧ G.Adj b v ∧ v ≠ w ∧ v ∈ S) :
    family T r c G L low t w S := by
  classical
  have all : (univ : Finset U) = {r,s} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,ht,card_pair e.ne]
  have cases' (i : U) : i = r ∨ i = s := by
    have hi := mem_univ i
    rwa [all,mem_insert,mem_singleton] at hi
  obtain ⟨f,fr,span⟩ := rootedWordFamily_of_card_two T r ht G w b h.2.2.symm {b}
    (mem_singleton_self _)
  have fs : f s = b := mem_singleton.mp ((mem_insert.mp (span s)).resolve_left
    (fun h => e.ne (f.injective (fr.trans h.symm))))
  refine ⟨f,fr,?_,fun i => insert_subset_insert w (singleton_subset_iff.mpr hb) (span i),
    (fun i => if i = s then Z else ∅),?_,?_,?_,?_⟩
  · intro i
    rcases cases' i with rfl|rfl
    · rw [fr,flip]; exact h.2.1
    rw [fs]; exact h.1
  · intro i
    rcases cases' i with rfl|rfl
    · simp [e.ne,zero]
    simp [fs,size]
  · intro i v hv
    dsimp only at hv
    split at hv
    · rename_i hi
      obtain ⟨vc,adj,ne,_⟩ := ok _ hv
      rw [hi,fs]
      refine ⟨vc,adj,?_⟩
      intro j
      rcases cases' j with rfl|rfl
      · rw [fr]; exact ne
      rw [fs]; exact adj.ne.symm
    exact (notMem_empty _ hv).elim
  · intro i j ne
    by_cases hs : i = s
    · simp only [if_neg (show j ≠ s from fun hh => ne (hs.trans hh.symm)),disjoint_empty_right]
    simp [hs]
  intro i v hv
  dsimp only at hv
  split at hv
  · exact (ok _ hv).2.2.2
  exact (notMem_empty _ hv).elim

/-- A good mark at s reverses to one at r when only s may have demand.
The old image of r is available if the new root image was a reserved leaf. -/
lemma edgeMove [Fintype U] (T : SimpleGraph U) (r s : U) (e : T.Adj r s)
    (ht : Fintype.card U = 2) (c : U → Bool) (flip : c r = !c s)
    (G : SimpleGraph V) (L : Bool → Finset V) (low : Finset V) (t : U → ℕ)
    (zero : t r = 0) (supp : c s = true → t s = 0)
    (l : List V) (p : List V × ℕ)
    (hp : p ∈ fullGoodWordCuts l (mark G L (c s)) (family T s c G L low t)) :
    reverseCutPair p ∈ fullGoodWordCuts l (mark G L (c r)) (family T r c G L low t) := by
  classical
  obtain ⟨u,k⟩ := p
  obtain ⟨perm,hk,b,q,rfl,hm,f,fs,fc,span,W,sz,ok,_,ws⟩ :=
    (mem_fullGoodWordCuts _ _ _ u k).mp hp
  have hkq : k ≤ q.length := by rw [← perm.length_eq,List.length_cons] at hk; omega
  obtain ⟨w,hw,mark'⟩ := hm
  obtain ⟨a,ha⟩ := List.getLast?_eq_some_iff.mp hw
  obtain ⟨z,hrev,take⟩ := reversal b w q a k hkq ha
  apply (mem_fullGoodWordCuts _ _ _ _ _).mpr
  refine ⟨(reverseWordAt_perm _ _).trans perm,hk,w,z,hrev,?_,?_⟩
  · rw [take]
    exact ⟨b,List.getLast?_concat,by rw [flip]; exact mark'.2.1,
      by rw [flip,Bool.not_not]; exact mark'.1,mark'.2.2.symm⟩
  let D := (insert (f r) (W s)).erase w
  have frW : f r ∉ W s := fun h => (ok _ _ h).2.2 r rfl
  have size : (W s).card ≤ D.card := by
    by_cases h : w ∈ insert (f r) (W s)
    · rw [show D = _ from rfl,card_erase_of_mem h,card_insert_of_notMem frW]; omega
    simp [D,erase_eq_of_notMem h,card_insert_of_notMem frW]
  obtain ⟨Z,sub,event⟩ := exists_subset_card_eq size
  have Zs := event.trans (sz s)
  rw [fs] at Zs
  refine edgePlacement T r s e ht c flip G L low t zero w b _ Z mark'
    (by simp [take]) Zs ?_
  intro v hv
  obtain ⟨ne,hv'⟩ := mem_erase.mp (sub hv)
  have cs : c s = false := by
    cases hh : c s
    · rfl
    have empty : Z = ∅ := card_eq_zero.mp (by simp [Zs,supp hh])
    exact (notMem_empty _ (empty ▸ hv)).elim
  have vc : v ∈ (q.take k).toFinset ∧ G.Adj b v ∧ v ∈ L true := by
    rcases mem_insert.mp hv' with rfl | hv'
    · refine ⟨(mem_insert.mp (span r)).resolve_left ?_,?_,?_⟩
      · exact fun h => e.ne (f.injective (h.trans fs.symm))
      · rw [← fs]; exact f.toHom.map_adj e.symm
      simpa only [flip,cs,Bool.not_false] using fc r
    exact ⟨ws s hv',by rw [← fs]; exact (ok _ _ hv').2.1,(ok _ _ hv').1⟩
  refine ⟨vc.2.2,vc.2.1,ne,?_⟩
  have vm := vc.1
  simp only [ha,List.mem_toFinset,List.mem_append,List.mem_singleton,ne,or_false] at vm
  simp [take,vm]

/-- Inequality at an edge rooted at the zero-demand endpoint. -/
lemma edge [Fintype U] [Fintype V] (T : SimpleGraph U) (r s : U) (e : T.Adj r s)
    (ht : Fintype.card U = 2) (c : U → Bool) (flip : c r = !c s)
    (G : SimpleGraph V) (L : Bool → Finset V) (low : Finset V) (t : U → ℕ)
    (zero : t r = 0) (supp : c s = true → t s = 0)
    (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l) :
    fullWordCount l (mark G L (c r)) (fun _ _ => True) ≤ count T r c G L low t l +
      t s * ((L false ∩ low).card * (l.length-1).factorial) := by
  classical
  have same (i) (h : i ≠ s) : 0 = t i := by
    have all : (univ : Finset U) = {r,s} := by
      symm
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,ht,card_pair e.ne]
    have hi := mem_univ i
    rw [all,mem_insert,mem_singleton] at hi
    rw [hi.resolve_right h,zero]
  have base : fullWordCount l (mark G L (c s)) (fun _ _ => True) ≤
      count T s c G L low (fun _ => 0) l := by
    apply le_trans (Lists.two T s r e.symm ht c flip G L l).1
    apply card_le_card
    intro p hp
    obtain ⟨perm,hk,b,q,he,hm,f,fs,fc,span⟩ :=
      (mem_fullGoodWordCuts _ _ _ p.1 p.2).mp hp
    exact (mem_fullGoodWordCuts _ _ _ _ _).mpr ⟨perm,hk,b,q,he,hm,f,fs,fc,span,
      fun _ => ∅,by simp,by simp,by simp,by simp⟩
  have transfer : count T s c G L low t l ≤ count T r c G L low t l := by
    apply card_le_card_of_injOn reverseCutPair
    · exact fun p hp => edgeMove T r s e ht c flip G L low t zero supp l p hp
    exact fun _ _ _ _ h => reverseCutPair_injective h
  have bound := charge T s c G L low (fun _ => 0) t same rfl supp l hl hall
  rw [flip,reverseBase L (c s) G l hl hall]
  omega

/-- Attach a zero-demand tip using any fresh neighbor of the old root. -/
lemma leaf (T : SimpleGraph U) (r s : U) (hrs : T.Adj r s)
    (tip : ∀ x, T.Adj r x → x=s) (c : U → Bool) (flip : c r = !c s)
    (G : SimpleGraph V) (L : Bool → Finset V) (low : Finset V) (t : U → ℕ)
    (zero : t r = 0) (b w : V) (R S : Finset V) (hb : b ∈ S) (sub : R ⊆ S)
    (hw : w ∉ R) (mark' : mark G L (c s) b w)
    (hf : family (T.induce {r}ᶜ) ⟨s,hrs.ne.symm⟩ (fun i => c i.val) G L low
      (fun i => t i.val) b R) : family T r c G L low t w S := by
  classical
  obtain ⟨f,fr,fc,span,W,sz,ok,dis,ws⟩ := hf
  have hfree : w ∉ Set.range f := by
    rintro ⟨i,hi⟩
    have h := span i
    rw [hi] at h
    exact hw ((mem_insert.mp h).resolve_left mark'.2.2.ne.symm)
  obtain ⟨F,hF,hFw⟩ := attach_single_leaf_copy (T.induce {r}ᶜ) G ⟨s,hrs.ne.symm⟩ f w
    (by rw [fr]; exact mark'.2.2) hfree
  let e := leafRestoreIso T r s hrs tip
  let g := F.comp e.symm.toCopy
  have gr : g r = w := by
    change F (e.symm r) = w
    rw [show e.symm r = Sum.inr 0 from e.symm_apply_eq.mpr rfl,hFw]
  have gi (i) (hi : i ≠ r) : g i = f ⟨i,hi⟩ := by
    change F (e.symm i) = _
    rw [show e.symm i = Sum.inl ⟨i,hi⟩ from e.symm_apply_eq.mpr rfl,hF]
  let Z := fun i => if h : i = r then ∅ else W ⟨i,h⟩
  refine ⟨g,gr,?_,?_,Z,?_,?_,?_,?_⟩
  · intro i
    by_cases h : i = r
    · rw [h,gr,flip]; exact mark'.2.1
    rw [gi _ h]; exact fc ⟨i,h⟩
  · intro i
    by_cases h : i = r
    · rw [h,gr]; exact mem_insert_self _ _
    rw [gi _ h]
    exact mem_insert_of_mem (insert_subset hb sub (span ⟨i,h⟩))
  · intro i
    by_cases h : i = r
    · simp [Z,h,zero]
    rw [gi _ h]; simpa only [Z,dif_neg h] using sz ⟨i,h⟩
  · intro i v hv
    unfold Z at hv
    split at hv
    · exact (notMem_empty _ hv).elim
    rename_i hi
    rw [gi _ hi]
    obtain ⟨vc,a,n⟩ := ok _ _ hv
    refine ⟨vc,a,?_⟩
    intro j
    by_cases hj : j = r
    · rw [hj,gr]
      exact fun h => hw (h ▸ ws _ hv)
    rw [gi _ hj]; exact n ⟨j,hj⟩
  · intro i j ne
    by_cases hi : i = r
    · simp [Z,hi]
    by_cases hj : j = r
    · simp [Z,hj]
    simpa only [Z,dif_neg hi,dif_neg hj] using dis ⟨i,hi⟩ ⟨j,hj⟩
      (fun h => ne (congrArg Subtype.val h))
  intro i
  unfold Z
  split
  · exact empty_subset _
  exact (ws _).trans sub

lemma leafStep (T : SimpleGraph U) (r s : U) (hrs : T.Adj r s)
    (tip : ∀ x, T.Adj r x → x=s) (c : U → Bool) (flip : c r = !c s)
    (G : SimpleGraph V) (L : Bool → Finset V) (low : Finset V) (t : U → ℕ)
    (zero : t r = 0) (l : List V) (hl : l.Nodup) (k : ℕ) (hk : k<l.length)
    (hs : FullWordQualifies (mark G L (c s))
      (family (T.induce {r}ᶜ) ⟨s,hrs.ne.symm⟩ (fun i => c i.val) G L low (fun i => t i.val)) l k)
    (j : ℕ) (hjk : j<k)
    (hj : FullWordQualifies (mark G L (c s))
      (family (T.induce {r}ᶜ) ⟨s,hrs.ne.symm⟩ (fun i => c i.val) G L low (fun i => t i.val)) l j) :
    FullWordQualifies (mark G L (c r)) (family T r c G L low t) (reverseWordAt l (k+1)) k := by
  classical
  obtain ⟨b,q,rfl,hm,_⟩ := hs
  have hkq : k ≤ q.length := by simpa only [List.length_cons,Nat.lt_add_one_iff] using hk
  have earlier := ((fullWordQualifies_cons _ _ b q j).mp hj).2
  obtain ⟨w,hw,mark'⟩ := hm
  obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp hw
  obtain ⟨z,hrev,take⟩ := reversal b w q p k hkq hp
  refine ⟨w,z,hrev,?_,?_⟩
  · rw [take]
    exact ⟨b,List.getLast?_concat,by rw [flip]; exact mark'.2.1,
      by rw [flip,Bool.not_not]; exact mark'.1,mark'.2.2.symm⟩
  have hjp : j ≤ p.length := by
    have he := congrArg List.length hp
    simp only [List.length_take,List.length_append,List.length_singleton] at he
    omega
  have eq : q.take j = p.take j := by
    calc
      q.take j = (q.take k).take j := by simp [List.take_take,min_eq_left hjk.le]
      _ = p.take j := by rw [hp,List.take_append_of_le_length hjp]
  have free : w ∉ (q.take j).toFinset := by
    have hnd : (q.take k).Nodup := (List.nodup_cons.mp hl).2.take
    rw [hp] at hnd
    rw [eq]
    exact fun h => List.disjoint_left.mp hnd.disjoint
      (List.mem_of_mem_take (List.mem_toFinset.mp h)) List.mem_cons_self
  apply leaf T r s hrs tip c flip G L low t zero b w _ _ (by simp [take]) _ free mark' earlier
  intro v hv
  rw [eq] at hv
  have := List.mem_of_mem_take (List.mem_toFinset.mp hv)
  simp [take,this]

lemma glue (c : U → Bool) (L : Bool → Finset V)
    (T : SimpleGraph U) (G : SimpleGraph V) (A : Set U) (r : U) (hr : r ∈ A)
    (hsep : ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x=r)
    (low : Finset V) (t : U → ℕ) (b : V) (R X : Finset V) (hd : Disjoint R X)
    (hf : family (T.induce A) ⟨r,hr⟩ (fun x => c x.val) G L low (fun i => t i.val) b R)
    (hg : family (T.induce (Aᶜ ∪ {r})) ⟨r,Or.inr rfl⟩ (fun x => c x.val) G L low (fun i => t i.val) b X) :
    family T r c G L low t b (R ∪ X) := by
  classical
  obtain ⟨f,hfr,fc,hfspan,W,sw,ow,dw,rw'⟩ := hf
  obtain ⟨g,hgr,gc,hgspan,Z,sz,oz,dz,xz⟩ := hg
  let F : U → V := fun x => if hx : x ∈ A then f ⟨x,hx⟩ else g ⟨x,Or.inl hx⟩
  have hcross : ∀ x : A, ∀ y : (Aᶜ ∪ {r} : Set U), y.val ∉ A → f x ≠ g y := by
    intro x y hy he
    have hgneq : g y ≠ b := by
      intro hb
      have hy' : y=⟨r,Or.inr rfl⟩ := g.injective (hb.trans hgr.symm)
      exact hy (by simpa only [hy'] using hr)
    have hfR : f x ∈ R := (Finset.mem_insert.mp (hfspan x)).resolve_left (fun hh => hgneq (he.symm.trans hh))
    have hgX : g y ∈ X := (Finset.mem_insert.mp (hgspan y)).resolve_left hgneq
    exact Finset.disjoint_left.mp hd hfR (he.symm ▸ hgX)
  have hmap : ∀ {x y}, T.Adj x y → G.Adj (F x) (F y) := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simpa only [F,dif_pos hx,dif_pos hy] using
        (show G.Adj (f ⟨x,hx⟩) (f ⟨y,hy⟩) from f.toHom.map_adj hxy)
    · have hxr := hsep x hx y hy hxy
      subst x
      have he := g.toHom.map_adj (show (T.induce (Aᶜ ∪ {r})).Adj
        ⟨r,Or.inr rfl⟩ ⟨y,Or.inl hy⟩ from hxy)
      change G.Adj (g ⟨r,Or.inr rfl⟩) (g ⟨y,Or.inl hy⟩) at he
      simpa only [F,dif_pos hr,dif_neg hy,hfr,hgr] using he
    · have hyr := hsep y hy x hx hxy.symm
      subst y
      have he := g.toHom.map_adj (show (T.induce (Aᶜ ∪ {r})).Adj
        ⟨x,Or.inl hx⟩ ⟨r,Or.inr rfl⟩ from hxy)
      change G.Adj (g ⟨x,Or.inl hx⟩) (g ⟨r,Or.inr rfl⟩) at he
      simpa only [F,dif_neg hx,dif_pos hr,hfr,hgr] using he
    · simpa only [F,dif_neg hx,dif_neg hy] using
        (show G.Adj (g ⟨x,Or.inl hx⟩) (g ⟨y,Or.inl hy⟩) from g.toHom.map_adj hxy)
  have hinj : Function.Injective F := by
    intro x y he
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · have he' : f ⟨x,hx⟩=f ⟨y,hy⟩ := by simpa only [F,dif_pos hx,dif_pos hy] using he
      exact congrArg Subtype.val (f.injective he')
    · exact (hcross ⟨x,hx⟩ ⟨y,Or.inl hy⟩ hy (by simpa only [F,dif_pos hx,dif_neg hy] using he)).elim
    · exact (hcross ⟨y,hy⟩ ⟨x,Or.inl hx⟩ hx (by simpa only [F,dif_neg hx,dif_pos hy] using he.symm)).elim
    · have he' : g ⟨x,Or.inl hx⟩=g ⟨y,Or.inl hy⟩ := by simpa only [F,dif_neg hx,dif_neg hy] using he
      exact congrArg Subtype.val (g.injective he')
  let D : U → Finset V := fun x => if hx : x ∈ A then W ⟨x,hx⟩ else Z ⟨x,Or.inl hx⟩
  refine ⟨⟨⟨F,hmap⟩,hinj⟩,?_,?_,?_,D,?_,?_,?_,?_⟩
  · change F r = b
    simpa only [F,dif_pos hr] using hfr
  · intro x
    change F x ∈ L (c x)
    by_cases hx : x ∈ A
    · simpa only [F,dif_pos hx] using fc ⟨x,hx⟩
    · simpa only [F,dif_neg hx] using gc ⟨x,Or.inl hx⟩
  · intro x
    by_cases hx : x ∈ A
    · change F x ∈ _
      rw [show F x=f ⟨x,hx⟩ by simp only [F,dif_pos hx]]
      exact Finset.insert_subset_insert b Finset.subset_union_left (hfspan ⟨x,hx⟩)
    · change F x ∈ _
      rw [show F x=g ⟨x,Or.inl hx⟩ by simp only [F,dif_neg hx]]
      exact Finset.insert_subset_insert b Finset.subset_union_right (hgspan ⟨x,Or.inl hx⟩)
  · intro i
    change (D i).card = if F i ∈ low then t i else 0
    by_cases h : i ∈ A
    · simpa only [D,F,dif_pos h] using sw ⟨i,h⟩
    simpa only [D,F,dif_neg h] using sz ⟨i,Or.inl h⟩
  · intro i v hv
    change v ∈ L true ∧ G.Adj (F i) v ∧ ∀ j, v ≠ F j
    by_cases hi : i ∈ A
    · simp only [D,F,dif_pos hi] at hv ⊢
      obtain ⟨vc,adj,free⟩ := ow _ _ hv
      refine ⟨vc,adj,?_⟩
      intro j
      by_cases hj : j ∈ A
      · rw [dif_pos hj]; exact free _
      rw [dif_neg hj]
      intro eq
      have vb : v ≠ b := by rw [← hfr]; exact free _
      have hx := hgspan ⟨j,Or.inl hj⟩
      rw [← eq] at hx
      exact Finset.disjoint_left.mp hd (rw' _ hv) ((mem_insert.mp hx).resolve_left vb)
    simp only [D,F,dif_neg hi] at hv ⊢
    obtain ⟨vc,adj,free⟩ := oz _ _ hv
    refine ⟨vc,adj,?_⟩
    intro j
    by_cases hj : j ∈ A
    · rw [dif_pos hj]
      intro eq
      have vb : v ≠ b := by rw [← hgr]; exact free _
      have hx := hfspan ⟨j,hj⟩
      rw [← eq] at hx
      exact Finset.disjoint_left.mp hd ((mem_insert.mp hx).resolve_left vb) (xz _ hv)
    rw [dif_neg hj]; exact free _
  · intro i j ne
    unfold D
    split <;> split
    · exact dw _ _ (fun h => ne (congrArg Subtype.val h))
    · exact hd.mono (rw' _) (xz _)
    · exact hd.symm.mono (xz _) (rw' _)
    exact dz _ _ (fun h => ne (congrArg Subtype.val h))
  intro i
  unfold D
  split
  · exact (rw' _).trans subset_union_left
  exact (xz _).trans subset_union_right

/-- Restriction to any branch containing the root. -/
lemma restrict (c : U → Bool) (L : Bool → Finset V)
    (T : SimpleGraph U) (G : SimpleGraph V) (A : Set U) (r : U) (hr : r ∈ A)
    (low : Finset V) (t : U → ℕ) (b : V) (S : Finset V)
    (h : family T r c G L low t b S) :
    family (T.induce A) ⟨r,hr⟩ (fun i => c i.val) G L low (fun i => t i.val) b S := by
  obtain ⟨f,fr,fc,span,W,sz,ok,dis,ws⟩ := h
  refine ⟨f.comp (Copy.induce T A),fr,fun i => fc i.val,fun i => span i.val,
    fun i => W i.val,fun i => sz i.val,?_,?_,fun i => ws i.val⟩
  · intro i v hv
    obtain ⟨vc,adj,free⟩ := ok _ _ hv
    exact ⟨vc,adj,fun j => free j.val⟩
  exact fun i j ne => dis _ _ (fun h => ne (Subtype.ext h))

/-- Rotation inequality for two rooted branches, including all reservations. -/
lemma glueStep (c : U → Bool) (L : Bool → Finset V)
    (T : SimpleGraph U) (G : SimpleGraph V) (A : Set U) (r : U) (hr : r ∈ A)
    (hsep : ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x=r)
    (low : Finset V) (t : U → ℕ) (l : List V) (hl : l.Nodup) :
    count (T.induce A) ⟨r,hr⟩ (fun x => c x.val) G L low (fun i => t i.val) l +
    count (T.induce (Aᶜ ∪ {r})) ⟨r,Or.inr rfl⟩ (fun x => c x.val) G L low (fun i => t i.val) l ≤
      fullWordCount l (mark G L (c r)) (fun _ _ => True) +
      (L (c r)).card * (l.length-1).factorial + count T r c G L low t l := by
  unfold count
  change fullWordCount l (mark G L (c r)) _ + fullWordCount l (mark G L (c r)) _ ≤ _
  apply glueCount l hl
  · rintro x R ⟨g,gr,gc,_⟩
    exact gr ▸ gc ⟨r,Or.inr rfl⟩
  · exact restrict c L T G A r hr low t
  exact glue c L T G A r hr hsep low t

/-- Inductive inequality. Remove the demand at the root before the split.
The only duplicated cost is then the ordinary charge for the common root. -/
lemma aux [Fintype V] (G : SimpleGraph V) (L : Bool → Finset V) (low : Finset V)
    (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l) (n : ℕ) :
    ∀ (U : Type) [Fintype U] (T : SimpleGraph U) (r : U) (_hT : T.IsTree)
      (_ht : Fintype.card U=n) (_ht2 : 2 ≤ n) (c : U → Bool)
      (_part : ∀ x y, T.Adj x y → c y = !c x) (t : U → ℕ)
      (_supp : ∀ i, c i = true → t i = 0),
      fullWordCount l (mark G L (c r)) (fun _ _ => True) +
        ((L false).card + (L true).card) * (l.length-1).factorial ≤
      count T r c G L low t l + ∑ x, ((L (!c x)).card * (l.length-1).factorial +
        t x * ((L false ∩ low).card * (l.length-1).factorial)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ T r hT ht ht2 c part u support
    classical
    let t := fun i => if i = r then 0 else u i
    have zero : t r = 0 := by simp [t]
    have same (i) (hi : i ≠ r) : t i = u i := by simp [t,hi]
    have supp (i) (hi : c i = true) : t i = 0 := by simp [t,support _ hi]
    have pay := charge T r c G L low t u same zero (support r) l hl hall
    let K := (L false ∩ low).card * (l.length-1).factorial
    let weight := fun (z : U → ℕ) (x : U) => (L (!c x)).card * (l.length-1).factorial + z x * K
    have total : (∑ x, weight t x) + u r * K = ∑ x, weight u x := by
      rw [← dropWeight (weight t) r,← dropWeight (weight u) r]
      have eq : (∑ i : ({r}ᶜ : Set U), weight t i.val) = ∑ i : ({r}ᶜ : Set U), weight u i.val := by
        exact sum_congr rfl fun i _ => by simp only [weight,same i.val i.property]
      rw [eq]
      simp only [weight,zero,Nat.zero_mul,Nat.add_zero,Nat.add_assoc]
    suffices reduced : fullWordCount l (mark G L (c r)) (fun _ _ => True) +
        ((L false).card + (L true).card) * (l.length-1).factorial ≤
        count T r c G L low t l + ∑ x, weight t x by
      change _ ≤ count T r c G L low u l + ∑ x, weight u x
      rw [← total]
      change _ ≤ count T r c G L low u l + u r * K at pay
      omega
    have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨s,hrs⟩ := hT.connected.preconnected.exists_adj_of_nontrivial r
    have flip := part s r hrs.symm
    have cancel : ((L false).card + (L true).card) * (l.length-1).factorial =
        weight t r + (L (c r)).card * (l.length-1).factorial := by
      unfold weight
      cases c r <;> simp [zero,Nat.add_mul,Nat.add_comm]
    by_cases htbase : n=2
    · have size := ht.trans htbase
      have ok := edge T r s hrs size c flip G L low t zero (supp s) l hl hall
      have all : (univ : Finset U) = {r,s} := by
        symm
        apply eq_of_subset_of_card_le (subset_univ _)
        rw [card_univ,size,card_pair hrs.ne]
      rw [all,sum_pair hrs.ne,cancel]
      have eq : weight t s = (L (c r)).card * (l.length-1).factorial + t s * K := by
        simp only [weight,flip]
      rw [eq]
      change _ ≤ count T r c G L low t l + t s * K at ok
      omega
    have ht3 : 3 ≤ n := by omega
    by_cases hleaf : ∀ z, T.Adj r z → z=s
    · have hdeg : T.degree r=1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨s,hrs,hleaf⟩
      let A : Set U := {r}ᶜ
      let a : A := ⟨s,hrs.ne.symm⟩
      have hTA : (T.induce A).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg,hT.isAcyclic.induce A⟩
      have hcard : Fintype.card A=n-1 := by
        simp only [A,Fintype.card_compl_set,Fintype.card_unique,ht]
      let d : A → Bool := fun i => c i.val
      let z : A → ℕ := fun i => t i.val
      have bound := ih (Fintype.card A) (by omega) A (T.induce A) a hTA rfl
        (by omega) d (fun i j e => part i.val j.val e) z (fun i => supp i.val)
      have move : count (T.induce A) a d G L low z l ≤
          count T r c G L low t l + (L (c s)).card * (l.length-1).factorial := by
        apply transfer _ _ _ _ _ _ hl hall
        · rintro b R ⟨f,fr,fc,_⟩
          exact fr ▸ fc a
        intro q hq k hk hs j hjk hj
        exact leafStep T r s hrs hleaf c flip G L low t zero q (hq.nodup_iff.mpr hl)
          k (by rwa [hq.length_eq]) hs j hjk hj
      have rev : fullWordCount l (mark G L (c r)) (fun _ _ => True) =
          fullWordCount l (mark G L (d a)) (fun _ _ => True) := by
        rw [flip]
        exact reverseBase L (c s) G l hl hall
      have cost : (∑ i : A, weight t i.val) + (L (c s)).card * (l.length-1).factorial =
          ∑ i, weight t i := by
        have h := dropWeight (weight t) r
        rw [show weight t r = (L (c s)).card * (l.length-1).factorial by
          simp only [weight,flip,Bool.not_not,zero,Nat.zero_mul,Nat.add_zero]] at h
        exact h
      change _ ≤ count (T.induce A) a d G L low z l + ∑ i : A, weight t i.val at bound
      rw [rev,← cost]
      omega
    · push Not at hleaf
      obtain ⟨z,hrz,hzs⟩ := hleaf
      obtain ⟨A,hr,hA,hB,hA2,hB2,hAlt,hBlt,hcard,hsep⟩ :=
        tree_root_partition T hT r s z hrs hrz hzs.symm
      simp only [Nat.card_eq_fintype_card,ht] at hAlt hBlt hcard
      simp only [Nat.card_eq_fintype_card] at hA2 hB2
      let B : Set U := Aᶜ ∪ {r}
      let a : A := ⟨r,hr⟩
      let b : B := ⟨r,Or.inr rfl⟩
      let d : A → Bool := fun x => c x.val
      let e : B → Bool := fun x => c x.val
      let v : A → ℕ := fun x => t x.val
      let w : B → ℕ := fun x => t x.val
      have boundA := ih (Fintype.card A) hAlt A (T.induce A) a hA rfl hA2 d
        (fun i j h => part i.val j.val h) v (fun i => supp i.val)
      have boundB := ih (Fintype.card B) hBlt B (T.induce B) b hB rfl hB2 e
        (fun i j h => part i.val j.val h) w (fun i => supp i.val)
      have step := glueStep c L T G A r hr hsep low t l hl
      change count (T.induce A) a d G L low v l + count (T.induce B) b e G L low w l ≤ _ at step
      have cost : (∑ i : A, weight t i.val) + (∑ i : B, weight t i.val) =
          (∑ i, weight t i) + weight t r := by
        apply splitWeight (weight t) A B r
        · ext x
          simp [B]
        · ext x
          by_cases h : x = r
          · subst x; simp [B,hr]
          by_cases j : x ∈ A <;> simp [B,h,j]
      change _ ≤ count (T.induce A) a d G L low v l + ∑ i : A, weight t i.val at boundA
      change _ ≤ count (T.induce B) b e G L low w l + ∑ i : B, weight t i.val at boundB
      rw [show d a = c r from rfl] at boundA
      rw [show e b = c r from rfl] at boundB
      omega

variable [Fintype U] [DecidableEq U] [Fintype V]

/-- Rooted inequality (8) of Next.md. The lists can overlap. -/
theorem rooted (T : SimpleGraph U) (hT : T.IsTree) (two : 2 ≤ Fintype.card U)
    (r : U) (A : Finset U) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y low : Finset V) (t : U → ℕ)
    (ht : ∀ i ∈ A, t i = 0)
    (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l) :
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) * (l.length-1).factorial ≤
      count T r (fun i => decide (i ∈ A)) G (fun b => if b then X else Y) low t l +
        ((Aᶜ.card-1)*X.card + (A.card-1)*Y.card + (∑ i, t i) * (Y ∩ low).card)*(l.length-1).factorial := by
  classical
  let c : U → Bool := fun i => decide (i ∈ A)
  let L : Bool → Finset V := fun b => if b then X else Y
  have flip (x y) (e : T.Adj x y) : c y = !c x := by
    by_cases h : y ∈ A
    · have j : x ∉ A := fun a => (part x y e).mp a h
      simp [c,h,j]
    have j := (part x y e).mpr h
    simp [c,h,j]
  have supp (i : U) (h : c i = true) : t i = 0 := ht i (by simpa [c] using h)
  have h := aux G L low l hl hall _ U T r hT rfl two c flip t supp
  have rev : fullWordCount l (mark G L (c r)) (fun _ _ => True) =
      fullWordCount l (mark G L true) (fun _ _ => True) := by
    cases c r
    · exact reverseBase L true G l hl hall
    rfl
  have ini : fullWordCount l (mark G L true) (fun _ _ => True) =
      (l.length-1).factorial * (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) := by
    rw [initial L true G l hl hall]
    congr 1
    apply sum_congr (show L true = X from rfl)
    intro x _
    congr 1
    ext z
    simp [L,and_comm]
  have cost : (∑ i, (L (!c i)).card) = A.card*Y.card + Aᶜ.card*X.card := by
    rw [← sum_add_sum_compl A]
    congr 1
    · rw [sum_congr rfl (show ∀ i ∈ A, (L (!c i)).card = Y.card from
        fun i hi => by simp [L,c,hi])]
      simp
    rw [sum_congr rfl (show ∀ i ∈ Aᶜ, (L (!c i)).card = X.card from
      fun i hi => by simp [L,c,mem_compl.mp hi])]
    simp
  rw [rev,ini,sum_add_distrib,← sum_mul,← sum_mul,cost,
    mul_comm (l.length-1).factorial,← Nat.mul_assoc (∑ i, t i)] at h
  have le : A.card*Y.card + Aᶜ.card*X.card ≤
      ((Aᶜ.card-1)*X.card + (A.card-1)*Y.card) + (Y.card+X.card) := by
    have ha := Nat.mul_le_mul_right Y.card (show A.card ≤ A.card-1+1 by omega)
    have hb := Nat.mul_le_mul_right X.card (show Aᶜ.card ≤ Aᶜ.card-1+1 by omega)
    rw [Nat.add_mul, one_mul] at ha hb
    omega
  have le' := Nat.mul_le_mul_right (l.length-1).factorial le
  rw [Nat.add_mul _ (Y.card + X.card)] at le'
  change _ + (Y.card + X.card)*(l.length-1).factorial ≤ count T r c G L low t l +
    ((A.card*Y.card + Aᶜ.card*X.card)*(l.length-1).factorial +
      ((∑ i, t i)*(Y ∩ low).card)*(l.length-1).factorial) at h
  rw [Nat.add_mul _ ((∑ i, t i) * (Y ∩ low).card)]
  change _ ≤ count T r c G L low t l + _
  omega

/-- A missing copy with prescribed, possibly overlapping lists on the
two colors forces an upper bound on the number of ordered edges. -/
theorem bound (T : SimpleGraph U) (hT : T.IsTree) (two : 2 ≤ Fintype.card U)
    (A : Finset U) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y low : Finset V) (t : U → ℕ)
    (ht : ∀ i ∈ A, t i = 0)
    (fail : ¬ valid T A G X Y low t) :
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) ≤
      (Aᶜ.card-1)*X.card + (A.card-1)*Y.card + (∑ i, t i)*(Y ∩ low).card := by
  classical
  let l : List V := univ.toList
  have hl : l.Nodup := nodup_toList _
  have hall (x : V) : x ∈ l := by simp [l]
  obtain ⟨r⟩ := hT.connected.nonempty
  have hb := rooted T hT two r A part G X Y low t ht l hl hall
  have zero : count T r (fun i => decide (i ∈ A)) G (fun b => if b then X else Y) low t l = 0 := by
    unfold count fullWordCount
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨q,k⟩ hp
    obtain ⟨_,_,b,z,_,_,f,_,fc,_,W,sz,ok,dis,_⟩ := (mem_fullGoodWordCuts _ _ _ _ _).mp hp
    apply fail
    exact ⟨f,fun i hi => by simpa [hi] using fc i,
      fun i hi => by simpa [mem_compl.mp hi] using fc i,W,sz,ok,dis⟩
  rw [zero,zero_add] at hb
  exact Nat.le_of_mul_le_mul_right hb (Nat.factorial_pos _)

end LKS.Charged
