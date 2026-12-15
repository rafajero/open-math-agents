import Almost

/-!
# Equality in the rooted count forces a local copy

LKS-18, @rafajero with Codex. Based on the charged count of LKS-17,
Next.md §9 and Root.md §4. The permutation method comes from GPT-6
Astra in the FrontierMath Erdős benchmark. See ES-NOTICE.md and
ES-LICENSE for attribution of Erdos548.lean.

A prefix that supports the reduced problem must contain every mark.
Hence there is at most one good cut per word. At equality this puts
a copy of the reduced tree inside each designated head's neighborhood.
-/

open SimpleGraph Erdos548 Finset
namespace LKS.Saturate
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable
variable {V U : Type} [DecidableEq V]

/-- If every mark must have appeared, the projection from good cuts to
words is injective. At full count it covers each word with allowed head. -/
lemma covers (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l)
    (N : V → V → Prop) (A : V → Finset V → Prop) (X : Finset V)
    (head : ∀ b S, A b S → b ∈ X)
    (used : ∀ b S w, A b S → N b w → w ∈ S)
    (many : X.card * (l.length-1).factorial ≤ fullWordCount l N A)
    (y : V) (q : List V) (eq : l = y::q) (hy : y ∈ X) :
    ∃ k, MarkedEnd (N y) (q.take k) ∧ A y (q.take k).toFinset := by
  classical
  let D := fullGoodWordCuts l N A
  let F := fun b => (permutationWords (l.erase b)).image (List.cons b)
  have bound : (X.biUnion F).card ≤ X.card * (l.length-1).factorial := by
    apply card_biUnion_le_card_mul
    intro b _
    apply card_image_le.trans
    rw [permutationWords_card _ (hl.erase b),List.length_erase_of_mem (hall b)]
  have first : ∀ p ∈ D, ∀ j, j < p.2 → ¬FullWordQualifies N A p.1 j := by
    rintro ⟨u,k⟩ hp j hj hgood
    obtain ⟨perm,hk,b,z,rfl,hm,_⟩ := (mem_fullGoodWordCuts _ _ _ u k).mp hp
    have hkq : k ≤ z.length := by rw [← perm.length_eq,List.length_cons] at hk; omega
    have hnd := (List.nodup_cons.mp (perm.nodup_iff.mpr hl)).2
    have hjk : j < k := hj
    have hs := ((fullWordQualifies_cons N A b z j).mp hgood).2
    obtain ⟨pos,hw⟩ := (markedEnd_take_iff (N b) z k hkq).mp hm
    have h := used b _ _ hs hw
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp h)
    rw [List.getElem_take] at he
    have same := hnd.getElem_inj_iff.mp he
    rw [List.length_take] at hi
    omega
  have onto : Set.SurjOn Prod.fst (D : Set (List V × ℕ)) (X.biUnion F) := by
    apply Finset.surjOn_of_injOn_of_card_le Prod.fst _ _ (bound.trans many)
    · rintro ⟨u,k⟩ hp
      obtain ⟨perm,_,b,z,rfl,_,hA⟩ := (mem_fullGoodWordCuts _ _ _ u k).mp hp
      exact mem_biUnion.mpr ⟨b,head _ _ hA,mem_image.mpr
        ⟨z,(mem_permutationWords _ _).mpr (List.cons_perm_iff_perm_erase.mp perm).2,rfl⟩⟩
    · intro p hp q' hq he
      have a := (mem_fullGoodWordCuts l N A p.1 p.2).mp hp
      have b := (mem_fullGoodWordCuts l N A q'.1 q'.2).mp hq
      apply Prod.ext he
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact first q' hq _ h (he ▸ a.2.2)
      · exact first p hp _ h (he.symm ▸ b.2.2)
  have perm : (y::q).Perm l := eq ▸ List.Perm.refl _
  have mem : y::q ∈ X.biUnion F := mem_biUnion.mpr ⟨y,hy,mem_image.mpr
    ⟨q,(mem_permutationWords _ _).mpr (List.cons_perm_iff_perm_erase.mp perm).2,rfl⟩⟩
  obtain ⟨⟨u,k⟩,hu,he⟩ := onto mem
  change u = y::q at he
  subst u
  exact ⟨k,(fullWordQualifies_cons _ _ _ _ _).mp
    ((mem_fullGoodWordCuts l N A _ _).mp hu).2.2⟩

/-- Put every marked letter first in the tail. The supporting prefix
then consists exactly of the marked set. -/
lemma localize [Fintype V] (N : V → V → Prop) (A : V → Finset V → Prop) (X : Finset V)
    (head : ∀ b S, A b S → b ∈ X)
    (used : ∀ b S w, A b S → N b w → w ∈ S)
    (many : ∀ l : List V, l.Nodup → (∀ b, b ∈ l) →
      X.card * (l.length-1).factorial ≤ fullWordCount l N A)
    (y : V) (hy : y ∈ X) (S : Finset V) (mem : ∀ v, v ∈ S ↔ N y v)
    (ny : y ∉ S) : A y S := by
  classical
  let B := (insert y S)ᶜ
  let q := S.toList ++ B.toList
  let l := y::q
  have hl : l.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨by simp [q,ny,B],List.nodup_append.mpr ⟨nodup_toList _,nodup_toList _,?_⟩⟩
    intro v hv w hw eq
    subst w
    exact mem_compl.mp (mem_toList.mp hw) (mem_insert_of_mem (mem_toList.mp hv))
  have hall (v) : v ∈ l := by
    by_cases h : v = y
    · simp [l,h]
    by_cases e : v ∈ S <;> simp [l,q,B,h,e]
  obtain ⟨k,⟨w,hw,mark⟩,ok⟩ := covers l hl hall N A X head used (many l hl hall) y q rfl hy
  have nil : B.toList.take (k-S.toList.length) = [] := by
    by_contra hn
    unfold q at hw
    rw [List.take_append,List.getLast?_append_of_ne_nil _ hn] at hw
    have wb : w ∈ B := mem_toList.mp (List.mem_of_mem_take
      (List.mem_of_mem_getLast? (show w ∈ (B.toList.take (k-S.toList.length)).getLast? by rw [hw]; rfl)))
    exact mem_compl.mp wb (mem_insert_of_mem ((mem _).mpr mark))
  have eq : (q.take k).toFinset = S := by
    apply Subset.antisymm
    · unfold q
      rw [List.take_append,nil,List.append_nil]
      exact fun v h => mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp h))
    exact fun v h => used y _ v ok ((mem v).mp h)
  exact eq ▸ ok

variable {n : ℕ} [Fintype U] [DecidableEq U]

/-- A core and its reserved sets inside any prefix yield a permissible copy. -/
lemma whole (F : SimpleGraph U) (R : Finset U) (s : U)
    (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (t : U → ℕ)
    (b : Fin n) (S : Finset (Fin n))
    (ok : Charged.family F s (fun i => decide (i ∈ R)) G
      (fun z => if z then H else univ) Hᶜ t b S) :
    Charged.valid F R G H univ Hᶜ t := by
  obtain ⟨f,_,fc,_,W,sz,edge,dis,_⟩ := ok
  exact ⟨f,fun i hi => by simpa [hi] using fc i,fun _ _ => mem_univ _,W,sz,edge,dis⟩

/-- When the list bound is exceeded by the number of allowed heads, the
root can be placed at each such head with all other positions among its
neighbors in H, provided no supported prefix can have an unused mark. -/
lemma neighborhood (F : SimpleGraph U) (tree : F.IsTree) (R : Finset U)
    (part : ∀ x y, F.Adj x y → (x ∈ R ↔ y ∉ R)) (two : 2 ≤ Fintype.card U)
    (s : U) (hs : s ∉ R)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (t : U → ℕ)
    (zero : ∀ i ∈ R, t i = 0) (X : Finset (Fin n))
    (eq : (∑ x ∈ H, G.degree x) ≥
      (Rᶜ.card-1)*H.card + (R.card-1)*n + (∑ i, t i)*Hᶜ.card + X.card)
    (head : ∀ b S, Charged.family F s (fun i => decide (i ∈ R)) G
      (fun z => if z then H else univ) Hᶜ t b S → b ∈ X)
    (used : ∀ b S w, Charged.family F s (fun i => decide (i ∈ R)) G
      (fun z => if z then H else univ) Hᶜ t b S → w ∈ H → G.Adj b w → w ∈ S) :
    ∀ y ∈ X, Fintype.card U - 1 ≤ (G.neighborFinset y ∩ H).card := by
  classical
  let c : U → Bool := fun i => decide (i ∈ R)
  let L : Bool → Finset (Fin n) := fun z => if z then H else univ
  let N := Lists.mark G L (c s)
  let A := Charged.family F s c G L Hᶜ t
  have cs : c s = false := by simp [c,hs]
  have marks (b w) : N b w ↔ w ∈ H ∧ G.Adj b w := by simp [N,Lists.mark,L,cs]
  have many (l : List (Fin n)) (hl : l.Nodup) (hall : ∀ b, b ∈ l) :
      X.card * (l.length-1).factorial ≤ fullWordCount l N A := by
    have h := Charged.rooted F tree two s R part G H univ Hᶜ t zero l hl hall
    simp only [inter_univ,univ_inter,card_neighborFinset_eq_degree,card_univ,Fintype.card_fin] at h
    have le := Nat.mul_le_mul_right (l.length-1).factorial eq
    rw [Nat.add_mul _ X.card] at le
    change _ ≤ fullWordCount l N A + _ at h
    omega
  intro y hy
  let S := G.neighborFinset y ∩ H
  have mem (v) : v ∈ S ↔ N y v := by simp [S,marks,and_comm]
  obtain ⟨f,_,_,span,_⟩ := localize N A X head
    (fun b S w ok h => used b S w ok ((marks b w).mp h).1 ((marks b w).mp h).2)
    many y hy S mem (by simp [S])
  have le : (univ : Finset U).card ≤ (insert y S).card :=
    card_le_card_of_injOn f (fun i _ => span i) (fun _ _ _ _ h => f.injective h)
  rw [card_univ,card_insert_of_notMem (by simp [S])] at le
  change _ ≤ S.card
  omega

/-- Delete a tip in the first color. Every head, including a low one,
must then support the reduced core inside its high neighborhood. -/
theorem allHeads (F : SimpleGraph U) (tree : F.IsTree) (R : Finset U)
    (part : ∀ x y, F.Adj x y → (x ∈ R ↔ y ∉ R)) (two : 3 ≤ Fintype.card U)
    (hR : 2 ≤ R.card) (r s : U) (hr : r ∈ R) (adj : F.Adj r s)
    (tip : ∀ z, F.Adj r z → z=s)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (t : U → ℕ)
    (zero : ∀ i ∈ R, t i = 0) (fail : ¬ Charged.valid F R G H univ Hᶜ t)
    (eq : (∑ x ∈ H, G.degree x) =
      (Rᶜ.card-1)*H.card + (R.card-1)*n + (∑ i, t i)*Hᶜ.card) :
    ∀ y, Fintype.card U - 2 ≤ (G.neighborFinset y ∩ H).card := by
  classical
  let A : Set U := {r}ᶜ
  let a : A := ⟨s,adj.ne.symm⟩
  let B : Finset A := univ.filter fun i => i.val ∈ R
  let d : A → ℕ := fun i => t i.val
  have memB (i : A) : i ∈ B ↔ i.val ∈ R := by simp [B]
  have sb : s ∉ R := (part r s adj).mp hr
  have ab : a ∉ B := fun h => sb ((memB _).mp h)
  have deg : F.degree r=1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨s,adj,tip⟩
  have treeA : (F.induce A).IsTree :=
    ⟨tree.connected.induce_compl_singleton_of_degree_eq_one deg,tree.isAcyclic.induce A⟩
  have cardA : Fintype.card A = Fintype.card U - 1 := by
    simp only [A,Fintype.card_compl_set,Fintype.card_unique]
  have cardB : B.card = R.card - 1 := by
    rw [← card_erase_of_mem hr]
    apply card_bij (fun i _ => i.val)
    · exact fun i h => mem_erase.mpr ⟨i.property,(memB _).mp h⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    intro i hi
    obtain ⟨ne,ir⟩ := mem_erase.mp hi
    exact ⟨⟨i,ne⟩,(memB _).mpr ir,rfl⟩
  have cardC : Bᶜ.card = Rᶜ.card := by
    have := card_add_card_compl B
    have := card_add_card_compl R
    omega
  have den : (∑ i, d i) = ∑ i, t i := by
    have h := Lists.dropWeight t r
    rw [zero r hr,Nat.add_zero] at h
    exact h
  have color (i j : A) (e : (F.induce A).Adj i j) : i ∈ B ↔ j ∉ B := by
    rw [memB,memB]
    exact part _ _ e
  have cost : (∑ x ∈ H, G.degree x) ≥
      (Bᶜ.card-1)*H.card + (B.card-1)*n + (∑ i, d i)*Hᶜ.card + (univ : Finset (Fin n)).card := by
    rw [eq,cardC,den,card_univ,Fintype.card_fin,show R.card-1=B.card-1+1 by omega,
      Nat.add_mul,Nat.one_mul]
    omega
  have zeroA (i) (hi : i ∈ B) : d i = 0 := zero _ ((memB _).mp hi)
  intro y
  rw [show Fintype.card U - 2 = Fintype.card A - 1 by omega]
  refine neighborhood (F.induce A) treeA B color (by omega) a ab G H d zeroA univ cost
    (fun b _ _ => mem_univ b) ?_ y (mem_univ y)
  intro b S w ok wh bw
  by_contra nw
  apply fail
  let c : U → Bool := fun i => decide (i ∈ R)
  let L : Bool → Finset (Fin n) := fun z => if z then H else univ
  have cs : c s = false := by simp [c,sb]
  have flip : c r = !c s := by simp [c,sb,hr]
  have co : (fun i : A => decide (i ∈ B)) = fun i => c i.val := by
    funext i
    simp [c,memB]
  rw [co] at ok
  have mark : Lists.mark G L (c s) b w := by simp [Lists.mark,cs,L,wh,bw]
  apply whole F R r G H t w (insert b S)
  exact Charged.leaf F r s adj tip c flip G L Hᶜ t (zero r hr) b w S _ (mem_insert_self _ _)
    (subset_insert _ _) nw mark ok

/-- Reduce a single positive demand by one unit. Every low head then
supports the reduced configuration, whether or not the vertex is a tip. -/
theorem low (F : SimpleGraph U) (tree : F.IsTree) (R : Finset U)
    (part : ∀ x y, F.Adj x y → (x ∈ R ↔ y ∉ R)) (two : 2 ≤ Fintype.card U)
    (s : U) (hs : s ∉ R)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (t : U → ℕ)
    (zero : ∀ i ∈ R, t i = 0) (pos : 0 < t s)
    (fail : ¬ Charged.valid F R G H univ Hᶜ t)
    (eq : (∑ x ∈ H, G.degree x) =
      (Rᶜ.card-1)*H.card + (R.card-1)*n + (∑ i, t i)*Hᶜ.card) :
    ∀ y ∈ Hᶜ, Fintype.card U - 1 ≤ (G.neighborFinset y ∩ H).card := by
  classical
  let d := fun i => if i = s then t s - 1 else t i
  have zero' (i) (hi : i ∈ R) : d i = 0 := by
    have ne : i ≠ s := fun h => hs (h ▸ hi)
    simp [d,ne,zero _ hi]
  have total : (∑ i, t i) = (∑ i, d i) + 1 := by
    rw [← Lists.dropWeight t s,← Lists.dropWeight d s]
    have same : (∑ i : ({s}ᶜ : Set U), t i.val) = ∑ i : ({s}ᶜ : Set U), d i.val :=
      sum_congr rfl fun i _ => (if_neg (show i.val ≠ s from i.property)).symm
    rw [same,show d s = t s - 1 by simp [d]]
    omega
  have cost : (∑ x ∈ H, G.degree x) ≥
      (Rᶜ.card-1)*H.card + (R.card-1)*n + (∑ i, d i)*Hᶜ.card + Hᶜ.card := by
    rw [eq,total,Nat.add_mul _ 1 Hᶜ.card,Nat.one_mul]
    omega
  refine neighborhood F tree R part two s hs G H d zero' Hᶜ cost ?_ ?_
  · rintro b S ⟨f,fr,fc,span,W,sz,ok,dis,ws⟩
    by_contra hn
    apply fail
    apply whole F R s G H t b S
    refine ⟨f,fr,fc,span,W,?_,ok,dis,ws⟩
    intro i
    rw [sz]
    by_cases h : i = s
    · simp only [h,fr,if_neg hn]
    simp only [d,if_neg h]
  rintro b S w ⟨f,fr,fc,span,W,sz,ok,dis,ws⟩ wh adj
  by_contra nw
  apply fail
  have free (i) : w ∉ W i := fun h => nw (ws i h)
  have nf (i) : w ≠ f i := by
    intro h
    have wi := span i
    rw [← h] at wi
    exact nw ((mem_insert.mp wi).resolve_left adj.ne.symm)
  let Z := fun i => if i = s ∧ b ∈ Hᶜ then insert w (W i) else W i
  refine ⟨f,fun i hi => by simpa [hi] using fc i,fun _ _ => mem_univ _,Z,?_,?_,?_⟩
  · intro i
    by_cases h : i = s
    · subst i
      by_cases bh : b ∈ Hᶜ
      · simp only [Z,if_pos (And.intro rfl bh),card_insert_of_notMem (free s),
          sz,fr,if_pos bh,d,if_pos rfl,Nat.sub_add_cancel pos]
      simp [Z,sz,fr,bh]
    simp [Z,h,sz,d]
  · intro i v hv
    unfold Z at hv
    split at hv
    · rename_i h
      rcases mem_insert.mp hv with rfl|h'
      · rw [h.1,fr]
        exact ⟨wh,adj,nf⟩
      exact ok _ _ h'
    exact ok _ _ hv
  intro i j h
  apply Finset.disjoint_left.mpr
  intro v hi hj
  unfold Z at hi hj
  split at hi <;> split at hj
  · rename_i a a'
    exact h (a.1.trans a'.1.symm)
  · rcases mem_insert.mp hi with rfl | hv
    · exact free j hj
    exact Finset.disjoint_left.mp (dis _ _ h) hv hj
  · rcases mem_insert.mp hj with rfl | hv
    · exact free i hi
    exact Finset.disjoint_left.mp (dis _ _ h) hi hv
  exact Finset.disjoint_left.mp (dis _ _ h) hi hj

end LKS.Saturate
