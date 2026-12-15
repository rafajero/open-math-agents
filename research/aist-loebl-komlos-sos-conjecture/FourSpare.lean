import Known
import Quadratic

/-!
# All trees with at most four spare vertices, Loebl–Komlós–Sós

@rafajero · LKS-04 · Main result LKS.Finish.up_to_five. Partial toward
the full conjecture. No lower bound on k or assumption on the tree shape.

Lean 4.33.1. As for LKS-03, use Submission (b6cc67b6), Triple (3600b6f4),
Four (838831f6), Growing (4eea3e49), More (1a825e96) and Quadratic (c612d0a8)
in that order from rafajero/open-math-agents. The first is the R2.H2.R1
reduction in PR 296436, compiled with the R2 reduction available.

Additional dependencies from lefttosolve2/open-math-agents
* reductions/aist-loebl-komlos-sos-conjecture.R1.lean at
  85ad5ef064f680d956f8441ec44650301c93ee15 by @Jakeybakeypants
* proofs/aist-loebl-komlos-sos-conjecture.R1.H2.lean at
  8f54c26e35fd6894212a51eda353571b3d1274f2 by @PhantasticUniverse, PR 219990

With both files in those paths, the following Python snippet builds the
source of the two extra local modules. It keeps only proved auxiliary
declarations and supplies a local finiteness instance and ring1 to use
the smaller imports. Compile Base, Known and then this file.

from pathlib import Path
tag='aist-loebl-komlos-sos-conjecture'
r=Path('reductions/'+tag+'.R1.lean').read_text().splitlines(True)
h=Path('proofs/'+tag+'.R1.H2.lean').read_text().splitlines(True)
s=r[1:203]+r[882:1008]+r[1039:1040]
s.insert(86,'  letI : Fintype G.ConnectedComponent := Fintype.ofSurjective G.connectedComponentMk (by rintro ⟨x⟩; exact ⟨x,rfl⟩)\n')
Path('Base.lean').write_text('import More\nimport Mathlib.Tactic.Ring.Basic\n'+''.join(s))
Path('Known.lean').write_text('import Base\n'+''.join(h[1:4860]).replace('by ring\n','by ring1\n'))
-/

section
/-!
# Longest path bridge for the four-spare case
Research by @rafajero. The imported LKS_H2 namespace is from the accepted
R1.H2 proof at 8f54c26e. It supplies the Bazgan–Li–Woźniak path embedding,
the Piguet–Stein small diameter theorem and a longest path. The new step
below extracts the branch or the spanning path with the desired degrees.
-/
open SimpleGraph Finset LKS_H2
namespace LKS.Bridge

theorem branch {k d : ℕ} {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
    (ht : T.IsTree) {p : Fin (d+1) → Fin (k+1)} (path : IsPathSeq T p)
    (mx : ∀ m, ∀ q : Fin (m+1) → Fin (k+1), IsPathSeq T q → m ≤ d)
    (short : d < k) : ∃ u, 3 ≤ T.degree u := by
  let S := univ.image p
  have sc : S.card = d+1 := by unfold S; rw [card_image_of_injective _ path.1,card_univ,Fintype.card_fin]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Sᶜ.card by
    have h := card_add_card_compl S
    rw [Fintype.card_fin] at h
    omega)
  obtain ⟨r,q,hq,first,last,out⟩ := exists_first_hit_path ht.connected S
    ⟨p ⟨0,by omega⟩,mem_image_of_mem p (mem_univ _)⟩ x
  have hr : 0 < r := by
    by_contra! no
    have e : r = 0 := by omega
    subst r
    exact (mem_compl.mp hx) (first ▸ last)
  obtain ⟨j,_,eq⟩ := mem_image.mp last
  let v := q ⟨r-1,by omega⟩
  have off (i) : p i ≠ v := fun e =>
    out (r-1) (by omega) (e ▸ mem_image_of_mem p (mem_univ _))
  have adj : T.Adj v (p j) := by
    rw [eq]
    have a := hq.2 (r-1) (by omega)
    rwa [show (⟨r-1+1,by omega⟩ : Fin (r+1)) = ⟨r,by omega⟩ by ext; simp; omega] at a
  have left : 0 < j.val := by
    by_contra! h
    rw [show j = ⟨0,by omega⟩ from Fin.ext (show j.val = 0 by omega)] at adj
    have := mx _ _ (path.cons off adj)
    omega
  have right : j.val < d := by
    by_contra! h
    rw [show j = ⟨d-0,by omega⟩ by ext; simp; omega] at adj
    have := mx _ _ (path.reverse.cons (v := v) (fun i => off _) adj)
    omega
  let u := (⟨j.val-1,by omega⟩ : Fin (d+1))
  let w := (⟨j.val+1,by omega⟩ : Fin (d+1))
  have a : T.Adj (p u) (p j) := by
    have e := path.2 (j.val-1) (by omega)
    rwa [show (⟨j.val-1+1,by omega⟩ : Fin (d+1)) = j by ext; simp; omega] at e
  have b : T.Adj (p j) (p w) := path.2 j.val right
  have sub : ({p u,p w,v} : Finset _) ⊆ T.neighborFinset (p j) := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_neighborFinset]
    exact ⟨a.symm,b,adj.symm⟩
  have uw : p u ≠ p w := fun e => by
    have h := congrArg Fin.val (path.1 e)
    simp only [u,w] at h
    omega
  have z := card_le_card sub
  rw [card_neighborFinset_eq_degree,card_eq_three.mpr ⟨p u,p w,v,uw,off u,off w,rfl⟩] at z
  exact ⟨_,z⟩

/-- With the original median condition, failure forces at least eight
edges and some vertex of degree at least three. In fact a longest path
also omits at least two vertices. -/
theorem necessary {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (ht : T.IsTree)
    (fail : ¬ Nonempty (T.Copy G)) :
    8 ≤ k ∧ (∃ u, 3 ≤ T.degree u) ∧
      ∀ m, ∀ q : Fin (m+1) → Fin (k+1), IsPathSeq T q → m+2 ≤ k := by
  obtain ⟨d,p,dp,dk,path,mx⟩ := tree_longest_path hk T ht
  have big : 5 < d := by
    by_contra! h
    obtain ⟨a,b,e,t⟩ := tree_central_edge_of_diam_le_five ht dp h path mx
    exact fail (lks_diam5_of_central_edge hn hk G med T ht a b e t)
  have sh : d < k := by
    by_contra! h
    have := dk.antisymm h
    subst d
    exact fail (embed_tree_path hn hk G med T ht p path)
  have gap : d+2 ≤ k := by
    by_contra! no
    have eq : d+1 = k := by omega
    subst k
    exact fail (embed_tree_path_plus_leaf hn (by omega) G med T ht p path)
  exact ⟨by omega,branch ht path mx sh,fun m q h => by have := mx m q h; omega⟩

end LKS.Bridge
end

section
/-!
# Columns lemmas for the Loebl–Komlós–Sós conjecture
Research by @rafajero, continuing LKS-03.
-/
open SimpleGraph Finset
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Five LKS.Growing LKS.Patch LKS.Reserve 
namespace LKS.Columns
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

/-- Refit a block into the set L, avoiding at most the already used
images. No preimage calculation is needed by the caller. -/
lemma move {A S K : Finset W} {U L : Finset V} {f : W → V} (v : V)
    (ks : K ⊆ A) (ss : S ⊆ A) (fi : Set.InjOn f ↑A) (fu : A.image f = U)
    (lu : L ⊆ U) (en : (S \ K).card + K.card ≤ L.card) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      (∀ t ∈ K, g t = f t) ∧ (∀ t ∈ S \ K, g t ∈ L) := by
  have sub : L \ K.image f ⊆ (A \ K).image f := by
    intro x h
    obtain ⟨xl,no⟩ := mem_sdiff.mp h
    have xu := lu xl
    rw [← fu] at xu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp xu
    exact mem_image_of_mem f (mem_sdiff.mpr ⟨ht,fun a => no (mem_image_of_mem f a)⟩)
  have enough : (S \ K).card ≤ (L \ K.image f).card := by
    have := card_le_card_sdiff_add_card (s := L) (t := K.image f)
    have := card_image_le (s := K) (f := f)
    omega
  obtain ⟨g,gi,gu,gk,gs⟩ := refit v ks ss fi fu sub enough
  exact ⟨g,gi,gu,gk,fun t h => (mem_sdiff.mp (gs t h)).1⟩

/-- Fit two intersecting blocks. The first target may be used to cover
all the positions displaced by the second. -/
lemma mount {A S K : Finset W} {U P Q : Finset V} (v : V)
    (eq : U.card = A.card) (ks : K ⊆ A) (ss : S ⊆ A)
    (pu : P ⊆ U) (qu : Q ⊆ U) (en : (S \ K).card + K.card ≤ P.card)
    (cq : K.card ≤ Q.card) (meet : (S ∩ K).card ≤ (P ∩ Q).card) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      (∀ t ∈ S, g t ∈ P) ∧ (∀ t ∈ K, g t ∈ Q) := by
  have sub : S ∩ K ⊆ A := inter_subset_left.trans ss
  obtain ⟨f,fi,fu,ok⟩ := place_block v sub (inter_subset_left.trans pu) eq meet
  obtain ⟨h,hi,hu,hk,hq⟩ := move v sub ks fi fu qu (by
    rw [card_sdiff_add_card_eq_card (inter_subset_right : S ∩ K ⊆ K)]; exact cq)
  obtain ⟨g,gi,gu,gk,gp⟩ := move v ks ss hi hu pu en
  refine ⟨g,gi,gu,?_,?_⟩
  · intro t ht
    by_cases tk : t ∈ K
    · have a := mem_inter.mpr ⟨ht,tk⟩
      rw [gk t tk,hk t a]
      exact (mem_inter.mp (ok t a)).1
    exact gp _ (mem_sdiff.mpr ⟨ht,tk⟩)
  intro t ht
  rw [gk t ht]
  by_cases a : t ∈ S ∩ K
  · rw [hk t a]
    exact (mem_inter.mp (ok t a)).2
  exact hq _ (mem_sdiff.mpr ⟨ht,a⟩)

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- With at most r misses per row, some column sees at least m rows. -/
lemma dense (G : SimpleGraph V) [DecidableRel G.Adj] (U X : Finset V) (m r : ℕ)
    (cap : ∀ u ∈ U, (X \ G.neighborFinset u).card ≤ r)
    (b : U.card*r < X.card*(U.card+1-m)) (hm : m ≤ U.card) :
    ∃ w ∈ X, m ≤ (U.filter fun u => G.Adj u w).card := by
  by_contra! bad
  have low : X.card*(U.card+1-m) ≤ U.card*r := by
    apply card_mul_le_card_mul (fun w u => ¬G.Adj u w)
    · intro w hw
      change U.card+1-m ≤ (U.filter fun u => ¬G.Adj u w).card
      have := card_filter_add_card_filter_not (s := U) (fun u => G.Adj u w)
      have := bad w hw
      omega
    intro u hu
    apply le_trans _ (cap u hu)
    apply card_le_card
    intro w h
    obtain ⟨a,z⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨a,fun e => z ((G.mem_neighborFinset _ _).mp e)⟩
  exact b.not_ge low

lemma high (G : SimpleGraph V) [DecidableRel G.Adj] {U Y X : Finset V}
    (m : ℕ) (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ 4)
    (yu : Y ⊆ U) (xo : X ⊆ Uᶜ) (b : Y.card*4 < X.card*(Y.card+1-m)) (hm : m ≤ Y.card) :
    ∃ w ∈ X, m ≤ (Y.filter fun u => G.Adj u w).card := by
  apply dense G Y X m 4 _ b hm
  exact fun u h => (card_le_card (sdiff_subset_sdiff xo (Subset.refl _))).trans (cap _ (yu h))

omit [DecidableEq W] in
lemma keep_option [Fintype W] {T : SimpleGraph W} [DecidableRel T.Adj]
    {U : Finset V} {f g : W → V} {t : W} {w : V}
    (old : w ∈ options T G U f t) (fixed : ∀ x ∈ T.neighborFinset t, g x = f x) :
    w ∈ options T G U g t := by
  obtain ⟨a,h⟩ := opt_iff.mp old
  exact opt_iff.mpr ⟨a,fun x hx => by rw [fixed _ hx]; exact h x hx⟩

/-- Three external representatives suffice for three nonleaves, provided
the two selected lists can be assigned distinct nonpivot columns. -/
theorem two_columns [Fintype W] {T : SimpleGraph W} [DecidableRel T.Adj]
    {A : Finset W} {U : Finset V} {v : V}
    (eq : U.card = A.card) (cv : Uᶜ.card = Aᶜ.card+4)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ 4)
    (common : ∀ u ∈ U, G.Adj u v)
    {y z : W} (ys : T.neighborFinset y ⊆ A) (zs : T.neighborFinset z ⊆ A)
    (meet : (T.neighborFinset y ∩ T.neighborFinset z).card = 1)
    {m n : ℕ} (sum : T.degree y+T.degree z ≤ m+1)
    (dz : T.degree z ≤ n) (cross : A.card < m+n)
    (bm : A.card*4 < (Aᶜ.card+3)*(A.card+1-m)) (am : m ≤ A.card)
    (bn : A.card*4 < (Aᶜ.card+2)*(A.card+1-n)) (an : n ≤ A.card) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      ∃ p ∈ options T G U g y, ∃ q ∈ options T G U g z, p ≠ v ∧ q ≠ v ∧ q ≠ p := by
  have nv : v ∈ Uᶜ := mem_compl.mpr (fun h => (common v h).ne rfl)
  let X := Uᶜ.erase v
  have cx : X.card = Aᶜ.card+3 := by unfold X; rw [card_erase_of_mem nv,cv]; omega
  obtain ⟨p,hp,pc⟩ := high G m cap (Subset.refl U) (erase_subset v Uᶜ)
    (by change U.card*4 < X.card*_; rw [cx,eq]; exact bm) (by omega)
  obtain ⟨q,hq,qc⟩ := high G n cap (Subset.refl U) ((erase_subset p X).trans (erase_subset v Uᶜ))
    (by rw [card_erase_of_mem hp,cx,eq,show Aᶜ.card+3-1 = Aᶜ.card+2 by omega]; exact bn) (by omega)
  let P := U.filter fun u => G.Adj u p
  let Q := U.filter fun u => G.Adj u q
  change m ≤ P.card at pc
  change n ≤ Q.card at qc
  have large := card_le_card (show P ∪ Q ⊆ U from union_subset (filter_subset _ _) (filter_subset _ _))
  have inter := card_union_add_card_inter P Q
  have sz := card_sdiff_add_card_inter (T.neighborFinset y) (T.neighborFinset z)
  rw [card_neighborFinset_eq_degree,meet] at sz
  obtain ⟨g,gi,gu,a,b⟩ := mount v eq zs ys (show P ⊆ U from filter_subset _ _)
    (show Q ⊆ U from filter_subset _ _) (by rw [card_neighborFinset_eq_degree]; omega) (by
      rw [card_neighborFinset_eq_degree]; omega) (by omega)
  obtain ⟨pv,po⟩ := mem_erase.mp hp
  obtain ⟨qp,qx⟩ := mem_erase.mp hq
  obtain ⟨qv,qo⟩ := mem_erase.mp qx
  exact ⟨g,gi,gu,p,opt_iff.mpr ⟨mem_compl.mp po,fun _ h => (mem_filter.mp (a _ h)).2⟩,
    q,opt_iff.mpr ⟨mem_compl.mp qo,fun _ h => (mem_filter.mp (b _ h)).2⟩,pv,qv,qp⟩

end LKS.Columns
end

section
/-!
# Rows lemmas for the Loebl–Komlós–Sós conjecture
Research by @rafajero, continuing LKS-03.
-/
open SimpleGraph Finset
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Five LKS.Growing LKS.Patch LKS.Reserve LKS.Columns LKS.Triples
namespace LKS.Rows
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

/-- For a small external universe, save two units on a first pair and
one unit on an adjacent pair. This refines the four-row argument. -/
lemma overlap_rows (U X : Finset V) (D : V → Finset V)
    (large : 2*U.card > X.card) (sz : 4 ≤ X.card) (small : X.card ≤ 9)
    (cap : ∀ u ∈ U, (D u).card ≤ 4) (sub : ∀ u ∈ U, D u ⊆ X) :
    ∃ i ∈ U, ∃ j ∈ U, ∃ k ∈ U, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (D i ∪ D j).card ≤ 6 ∧ (D i ∪ D k).card ≤ 7 := by
  have aug : ∀ u : V, ∃ F : Finset V, u ∈ U → D u ⊆ F ∧ F ⊆ X ∧ F.card = 4 := by
    intro u
    by_cases h : u ∈ U
    · obtain ⟨F,a,b,c⟩ := exists_subsuperset_card_eq (sub u h) (cap u h) (by omega)
      exact ⟨F,fun _ => ⟨a,b,c⟩⟩
    exact ⟨∅,fun hu => (h hu).elim⟩
  choose F cov using aug
  have many : ∃ w ∈ X, 2 < (U.filter fun u => w ∈ F u).card := by
    by_contra! bad
    have e : U.card * 4 ≤ X.card * 2 := by
      apply card_mul_le_card_mul (fun u w => w ∈ F u)
      · intro u hu
        have eq : bipartiteAbove (fun u w => w ∈ F u) X u = F u := by
          ext w
          rw [mem_bipartiteAbove]
          exact ⟨fun a => a.2,fun h => ⟨(cov u hu).2.1 h,h⟩⟩
        rw [eq,(cov u hu).2.2]
      exact bad
    omega
  obtain ⟨w,wx,hw⟩ := many
  let P := U.filter fun u => w ∈ F u
  let R (u) := (F u).erase w
  have pu : P ⊆ U := filter_subset _ _
  have rc (u) (h : u ∈ P) : (R u).card ≤ 3 := by
    unfold R
    rw [card_erase_of_mem (mem_filter.mp h).2,(cov _ (pu h)).2.2]
  have save : (P.biUnion R).card < P.card*3 := by
    have st : P.biUnion R ⊆ X.erase w := by
      intro a ha
      obtain ⟨u,h,h'⟩ := mem_biUnion.mp ha
      exact mem_erase.mpr ⟨(mem_erase.mp h').1,(cov u (pu h)).2.1 (mem_erase.mp h').2⟩
    have := card_le_card st
    have := card_erase_add_one wx
    change 2 < P.card at hw
    omega
  change 2 < P.card at hw
  obtain ⟨i,hi,j,hj,ij,loss⟩ := saving_pair P R 3 (by omega) rc save
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((P.erase i).erase j).card by
    have := card_erase_add_one hi
    have := card_erase_add_one (show j ∈ P.erase i from mem_erase.mpr ⟨ij.symm,hj⟩)
    omega)
  obtain ⟨kj,hk⟩ := mem_erase.mp hk
  obtain ⟨ki,hk⟩ := mem_erase.mp hk
  have bound (x) (hx : x ∈ P) : (D i ∪ D x).card ≤ (R i ∪ R x).card+1 := by
    have sub' : D i ∪ D x ⊆ insert w (R i ∪ R x) := by
      intro y h
      by_cases e : y = w
      · exact mem_insert.mpr (.inl e)
      apply mem_insert_of_mem
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ (mem_erase.mpr ⟨e,(cov _ (pu hi)).1 h⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨e,(cov _ (pu hx)).1 h⟩)
    exact (card_le_card sub').trans (card_insert_le _ _)
  refine ⟨i,pu hi,j,pu hj,k,pu hk,ij,ki.symm,kj.symm,(bound _ hj).trans (by omega),?_⟩
  have := (card_union_le (R i) (R k)).trans (Nat.add_le_add (rc _ hi) (rc _ hk))
  exact (bound _ hk).trans (by omega)

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every internal nonedge saves an external position on both ends. -/
lemma save {U : Finset V} {i j : V} {b d : ℕ}
    (hi : i ∈ U) (hj : j ∈ U) (ij : i ≠ j) (non : ¬G.Adj i j)
    (cv : Uᶜ.card = b+d) (deg : U.card+b ≤ G.degree i+1) :
    (Uᶜ \ G.neighborFinset i).card+1 ≤ d := by
  have s : insert j (Uᶜ \ G.neighborFinset i) ⊆ (U.erase j)ᶜ \ G.neighborFinset i := by
    intro t h
    rcases mem_insert.mp h with rfl|h
    · exact mem_sdiff.mpr ⟨mem_compl.mpr (notMem_erase _ _),fun a => non ((G.mem_neighborFinset _ _).mp a)⟩
    exact mem_sdiff.mpr ⟨mem_compl.mpr (fun a =>
      mem_compl.mp (mem_sdiff.mp h).1 (mem_erase.mp a).2),(mem_sdiff.mp h).2⟩
  have cj := card_erase_add_one hj
  have h := outside_bound (G := G) (U.erase j) i (mem_erase.mpr ⟨ij,hi⟩) (b+1) (by omega)
  have h' := card_le_card s
  rw [card_insert_of_notMem (fun a => mem_compl.mp (mem_sdiff.mp a).1 hj)] at h'
  have := card_add_card_compl U
  have := card_add_card_compl (U.erase j)
  omega

/-- Selection in the borderline case n=13. A pivot sees at least five
high vertices. In a clique discard one more pivot, otherwise use both
ends of a nonedge among the four chosen rows. -/
theorem thirteen (G : SimpleGraph V) [DecidableRel G.Adj] (ord : Fintype.card V = 13)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => 9 ≤ G.degree x+1).card) :
    ∃ U : Finset V, U.card = 4 ∧ (∀ u ∈ U, 9 ≤ G.degree u+1) ∧
      ∃ v, (∀ u ∈ U, G.Adj u v) ∧
      ∃ i ∈ U, ∃ j ∈ U, ∃ k ∈ U, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        ((Uᶜ \ G.neighborFinset i) ∪ (Uᶜ \ G.neighborFinset j)).card ≤ 6 ∧
        ((Uᶜ \ G.neighborFinset i) ∪ (Uᶜ \ G.neighborFinset k)).card ≤ 7 := by
  let H := univ.filter fun x => 9 ≤ G.degree x+1
  change Fintype.card V ≤ 2*H.card at med
  have rich : ∃ v : V, 5 ≤ (H.filter fun x => G.Adj x v).card := by
    by_contra! bad
    have a : H.card*8 ≤ (univ : Finset V).card*4 := by
      apply card_mul_le_card_mul G.Adj
      · intro u h
        have e : bipartiteAbove G.Adj univ u = G.neighborFinset u := by
          ext; simp [mem_bipartiteAbove]
        rw [e,card_neighborFinset_eq_degree]
        have := (mem_filter.mp h).2
        omega
      exact fun v _ => Nat.le_of_lt_succ (bad v)
    rw [card_univ] at a
    omega
  obtain ⟨v,hv⟩ := rich
  let Q := H.filter fun x => G.Adj x v
  have qh (x) (h : x ∈ Q) : 9 ≤ G.degree x+1 := (mem_filter.mp (mem_filter.mp h).1).2
  have qv (x) (h : x ∈ Q) : G.Adj x v := (mem_filter.mp h).2
  change 5 ≤ Q.card at hv
  by_cases cl : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → G.Adj i j
  · obtain ⟨U,uq,cu⟩ := exists_subset_card_eq (show 4 ≤ Q.card by omega)
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (Q \ U).card by rw [card_sdiff_of_subset uq]; omega)
    obtain ⟨pq,pu⟩ := mem_sdiff.mp hp
    have cv : Uᶜ.card = 9 := by have := card_add_card_compl U; omega
    let X := (Uᶜ.erase v).erase p
    have x : X.card = 7 := by
      have z : v ∈ Uᶜ := mem_compl.mpr (fun h => (qv _ (uq h)).ne rfl)
      have u : p ∈ Uᶜ.erase v := mem_erase.mpr ⟨(qv _ pq).ne,mem_compl.mpr pu⟩
      unfold X
      rw [card_erase_of_mem u,card_erase_of_mem z,cv]
    refine ⟨U,cu,fun t h => qh _ (uq h),v,fun t h => qv _ (uq h),?_⟩
    apply overlap_rows U X (fun t => Uᶜ \ G.neighborFinset t) (by omega) (by omega) (by omega)
    · intro t h
      have := outside_bound (G := G) U t h 5 (by rw [cu]; exact qh _ (uq h))
      omega
    intro u hu a h
    obtain ⟨out,no⟩ := mem_sdiff.mp h
    have adj := cl u (uq hu) p pq (fun e => pu (e ▸ hu))
    exact mem_erase.mpr ⟨fun e => no ((G.mem_neighborFinset _ _).mpr (e.symm ▸ adj)),
      mem_erase.mpr ⟨fun e => no ((G.mem_neighborFinset _ _).mpr (e.symm ▸ qv _ (uq hu))),out⟩⟩
  push Not at cl
  obtain ⟨i,ih,j,jh,ij,no⟩ := cl
  have sub : ({i,j} : Finset V) ⊆ Q := by simp [insert_subset_iff,ih,jh]
  obtain ⟨U,pu,uq,cu⟩ := exists_subsuperset_card_eq sub (show ({i,j} : Finset V).card ≤ 4 by
    rw [card_eq_two.mpr ⟨i,j,ij,rfl⟩]; omega) (by omega)
  have iu := pu (mem_insert_self _ _)
  have ju := pu (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (U \ {i,j}).card by
    rw [card_sdiff_of_subset pu,cu,card_eq_two.mpr ⟨i,j,ij,rfl⟩]; omega)
  obtain ⟨ku,kn⟩ := mem_sdiff.mp hk
  have cv : Uᶜ.card = 5+4 := by have := card_add_card_compl U; omega
  have a := save iu ju ij no cv (by rw [cu]; exact qh _ ih)
  have b := save ju iu ij.symm (fun h => no h.symm : ¬G.Adj j i) cv (by rw [cu]; exact qh _ jh)
  have h := outside_bound (G := G) U k ku 5 (by rw [cu]; exact qh _ (uq ku))
  refine ⟨U,cu,fun t h => qh _ (uq h),v,fun t h => qv _ (uq h),i,iu,j,ju,k,ku,ij,
    fun e => kn (mem_insert.mpr (.inl e.symm)),fun e => kn (by simp [e]),?_,?_⟩
  · exact (card_union_le _ _).trans (by omega)
  exact (card_union_le _ _).trans (by omega)

end LKS.Rows
end

section
/-!
# Pair lemmas for the Loebl–Komlós–Sós conjecture
Research by @rafajero, continuing LKS-03.
-/
open SimpleGraph Finset
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Five LKS.Growing LKS.Patch LKS.Reserve LKS.Columns LKS.Triples LKS.Rows
namespace LKS.Pair
variable {W V : Type*} [DecidableEq W] [DecidableEq V]
variable [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- In small classes two distinct subdivisions can be made to lose at
most six and seven positions, without requiring them to be adjacent. -/
theorem two_lists (ht : T.IsTree) {A : Finset W} {U : Finset V} {v : V}
    (eq : U.card = A.card) (cv : Uᶜ.card = Aᶜ.card+4)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ 4)
    (common : ∀ u ∈ U, G.Adj u v)
    (room : Aᶜ.card+4 ≤ (A.card-2)*4 ∨ A.card = 4)
    {y z : W} (yz : y ≠ z) (ys : T.neighborFinset y ⊆ A) (zs : T.neighborFinset z ⊆ A)
    (dy : T.degree y = 2) (dz : T.degree z = 2)
    (meet : A.card = 4 → 0 < (T.neighborFinset y ∩ T.neighborFinset z).card)
    {i j k : V} (iu : i ∈ U) (ju : j ∈ U) (ku : k ∈ U) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : ((Uᶜ \ G.neighborFinset i) ∪ (Uᶜ \ G.neighborFinset j)).card ≤ 6)
    (b : ((Uᶜ \ G.neighborFinset i) ∪ (Uᶜ \ G.neighborFinset k)).card ≤ 7) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      Aᶜ.card ≤ (options T G U g y).card+2 ∧ Aᶜ.card ≤ (options T G U g z).card+3 := by
  let Y := T.neighborFinset y
  let Z := T.neighborFinset z
  have cy : Y.card = 2 := (card_neighborFinset_eq_degree _ _).trans dy
  have cz : Z.card = 2 := (card_neighborFinset_eq_degree _ _).trans dz
  have diff := card_sdiff_add_card_inter Z Y
  rw [inter_comm] at diff
  have ov : (Y ∩ Z).card ≤ 1 := overlap ht yz
  obtain ⟨t,h⟩ := card_pos.mp (show 0 < (Z \ Y).card by omega)
  obtain ⟨tz,tn⟩ := mem_sdiff.mp h
  have label : ∃ x r, x ≠ r ∧ Y = {x,r} ∧ (x ∈ Z ∨ (Y ∩ Z).card = 0) := by
    obtain ⟨x,r,e,p⟩ := card_eq_two.mp cy
    by_cases u : x ∈ Z
    · exact ⟨x,r,e,p,.inl u⟩
    by_cases s : r ∈ Z
    · exact ⟨r,x,e.symm,p.trans (pair_comm _ _),.inl s⟩
    refine ⟨x,r,e,p,.inr ?_⟩
    rw [p]
    simp [u,s]
  obtain ⟨x,r,xr,p,l⟩ := label
  have xy : x ∈ Y := by rw [p]; simp
  have ry : r ∈ Y := by rw [p]; simp
  obtain ⟨f,fi,fu,fx,fr,ft⟩ := fit_three eq (ys xy) (ys ry) (zs tz)
    xr (fun e => tn (e ▸ xy)) (fun e => tn (e ▸ ry)) iu ju ku ij ik jk
  have first (g : W → V) (gx : g x = i) (gr : g r = j) : Aᶜ.card ≤ (options T G U g y).card+2 := by
    have q := opt_count T G U g y
    change (options T G U g y).card + (Y.biUnion _).card = _ at q
    simp [p] at q
    rw [gx,gr] at q
    omega
  rcases l with xz|none
  · have xp : ({x,t} : Finset W) ⊆ Z := by simp [insert_subset_iff,xz,tz]
    have e : Z = {x,t} := (eq_of_subset_of_card_le xp (by
      rw [cz,card_eq_two.mpr ⟨x,t,fun e => tn (e ▸ xy),rfl⟩])).symm
    refine ⟨f,fi,fu,first _ fx fr,?_⟩
    have q := opt_count T G U f z
    change (options T G U f z).card + (Z.biUnion _).card = _ at q
    simp [e] at q
    rw [fx,ft] at q
    omega
  have space := room.resolve_right (fun h => (meet h).ne' none)
  let D (u : V) := Uᶜ \ G.neighborFinset u
  have sub (u) (hu : u ∈ U) : D u ⊆ Uᶜ.erase v := by
    intro w hw
    obtain ⟨o,no⟩ := mem_sdiff.mp hw
    exact mem_erase.mpr ⟨fun e => no ((G.mem_neighborFinset _ _).mpr (e.symm ▸ common u hu)),o⟩
  have nv : v ∈ Uᶜ := mem_compl.mpr (fun h => (common _ h).ne rfl)
  obtain ⟨g,gi,gu,gf,gz⟩ := LKS.Twin.preserve D 4 ys zs
    (by change 1 < (Z \ Y).card; omega) fi fu cap sub (by
      rw [card_erase_of_mem nv,cv,card_neighborFinset_eq_degree,dy]; omega)
  refine ⟨g,gi,gu,first _ ((gf _ xy).trans fx) ((gf _ ry).trans fr),?_⟩
  have q := opt_count T G U g z
  unfold D at gz
  rw [card_neighborFinset_eq_degree,dz] at gz
  omega

/-- Two leaves and small colour classes. This includes the unbalanced
case a = 4, b = 5 where the initial pivot needs special care. -/
theorem small_pair (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card) (size : 5 ≤ Aᶜ.card) (upper : Aᶜ.card ≤ 6)
    (count : (Aᶜ.filter fun t => 1 ≤ T.degree t-1).card+2 = Aᶜ.card)
    (many : 2 ≤ (Aᶜ.filter fun t => T.degree t = 2).card)
    (hs : Fintype.card V = Fintype.card W+4)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨sub,tot,U₀,f,v₀,fi,fu,cv₀,cap₀,common₀⟩ := setup ht part small (by omega) hs med
  let B := Aᶜ
  let M := B.filter fun t => 1 ≤ T.degree t-1
  let E := B.filter fun t => T.degree t=2
  have mb : M ⊆ B := filter_subset _ _
  have eb : E ⊆ B := filter_subset _ _
  have deg (t) (h : t ∈ E) : T.degree t = 2 := (mem_filter.mp h).2
  have em : E ⊆ M := fun t h => mem_filter.mpr ⟨eb h,by rw [deg t h]⟩
  change M.card+2 = B.card at count
  change 2 ≤ E.card at many
  change A.card ≤ B.card at small
  change 5 ≤ B.card at size
  change B.card ≤ 6 at upper
  change (∑ t ∈ B, (T.degree t-1))+1 = A.card at tot
  have mass := charge mb (show M \ E ⊆ B from sdiff_subset.trans mb)
    (e := fun t => T.degree t-1) (q := 1) (r := 1) (fun _ h => (mem_filter.mp h).2) (by
      intro t h
      obtain ⟨tm,no⟩ := mem_sdiff.mp h
      have n : T.degree t ≠ 2 := fun a => no (mem_filter.mpr ⟨mb tm,a⟩)
      have := (mem_filter.mp tm).2
      omega)
  have ec := card_sdiff_add_card_eq_card em
  have choice : ∃ U : Finset V, U.card = A.card ∧
      (∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ 4) ∧
      ∃ v, (∀ u ∈ U, G.Adj u v) ∧
      ∃ i ∈ U, ∃ j ∈ U, ∃ k ∈ U, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        ((Uᶜ \ G.neighborFinset i) ∪ (Uᶜ \ G.neighborFinset j)).card ≤ 6 ∧
        ((Uᶜ \ G.neighborFinset i) ∪ (Uᶜ \ G.neighborFinset k)).card ≤ 7 := by
    by_cases four : A.card = 4
    · have order : A.card+B.card = Fintype.card W := card_add_card_compl A
      have ow : Fintype.card W = 9 := by omega
      rw [ow] at med
      obtain ⟨U,eq,hi,v,com,t⟩ := thirteen G (by omega) med
      refine ⟨U,eq.trans four.symm,?_,v,com,t⟩
      intro u h
      have := outside_bound (G := G) U u h 5 (by rw [eq]; exact hi _ h)
      have := card_add_card_compl U
      omega
    have eq : U₀.card = A.card := fu ▸ card_image_of_injOn fi
    refine ⟨U₀,eq,cap₀,v₀,common₀,?_⟩
    have nv : v₀ ∈ U₀ᶜ := mem_compl.mpr (fun h => (common₀ _ h).ne rfl)
    have x := card_erase_add_one nv
    change U₀ᶜ.card = B.card+4 at cv₀
    apply overlap_rows U₀ (U₀ᶜ.erase v₀) (fun t => U₀ᶜ \ G.neighborFinset t)
      (by omega) (by omega) (by omega) cap₀
    intro t h w hw
    obtain ⟨o,no⟩ := mem_sdiff.mp hw
    exact mem_erase.mpr ⟨fun e => no ((G.mem_neighborFinset _ _).mpr (e.symm ▸ common₀ _ h)),o⟩
  obtain ⟨U,eq,cap,v,com,i,iu,j,ju,k,ku,ij,ik,jk,a,b⟩ := choice
  have cv : Uᶜ.card = B.card+4 := by
    have t : A.card+B.card = Fintype.card W := card_add_card_compl A
    have := card_add_card_compl U
    omega
  have pick : ∃ y ∈ E, ∃ z ∈ E, y ≠ z ∧ (A.card = 4 →
      0 < (T.neighborFinset y ∩ T.neighborFinset z).card) := by
    by_cases h : A.card = 4
    · obtain ⟨y,ey,z,ez,yz,x,_,p,_,q,_,_,_,_,ny,nz⟩ := fork ht
        (by omega : A.card < 2*E.card) (fun t h => sub t (eb h)) deg
      exact ⟨y,ey,z,ez,yz,fun _ => card_pos.mpr ⟨x,by rw [ny,nz]; simp⟩⟩
    obtain ⟨y,ey,z,ez,yz⟩ := one_lt_card.mp many
    exact ⟨y,ey,z,ez,yz,fun a => (h a).elim⟩
  obtain ⟨y,ey,z,ez,yz,meet⟩ := pick
  obtain ⟨g,gi,gu,good,other⟩ := two_lists ht eq cv cap com (by
    change B.card+4 ≤ (A.card-2)*4 ∨ A.card = 4; omega) yz (sub y (eb ey)) (sub z (eb ez))
    (deg _ ey) (deg _ ez) meet iu ju ku ij ik jk a b
  obtain ⟨J,jb,R,tj,lo,le,c,p⟩ := obstruction part fail sub cv cap com gi gu
  have jm : J ⊆ M := fun t h => mem_filter.mpr ⟨jb h,p t h⟩
  have := card_le_card jm
  change B.card ≤ _+2 at good
  change B.card ≤ _+3 at other
  have ny : y ∉ J := fun h => by have := card_le_card (le _ h); omega
  have ja : J ⊆ M.erase y := fun t h => mem_erase.mpr ⟨fun e => ny (e ▸ h),jm h⟩
  have := card_le_card ja
  have := card_erase_add_one (em ey)
  have nz : z ∉ J := fun h => by have := card_le_card (le _ h); omega
  have := card_le_card (show J ⊆ (M.erase y).erase z from
    fun t h => mem_erase.mpr ⟨fun e => nz (e ▸ h),ja h⟩)
  have := card_erase_add_one (show z ∈ M.erase y from mem_erase.mpr ⟨yz.symm,em ez⟩)
  have je : J ⊆ M \ E := by
    intro t h
    refine mem_sdiff.mpr ⟨jm h,fun e => ?_⟩
    have r := c _ h
    rw [deg _ e] at r
    change B.card+1 ≤ _ at r
    omega
  have := card_le_card je
  omega

end LKS.Pair
end

section
/-!
# TripleGain lemmas for the Loebl–Komlós–Sós conjecture
Research by @rafajero, continuing LKS-03.
-/
open SimpleGraph Finset
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Five LKS.Growing LKS.Patch LKS.Reserve LKS.Columns
namespace LKS.TripleGain
variable {W V : Type*} [DecidableEq W] [DecidableEq V]
variable [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- If the union of two neighbourhoods fits in the rows seeing a
second column p, concentrate one saving inside that block. -/
theorem joint {A : Finset W} {U : Finset V} {v : V}
    (eq : U.card = A.card) (cv : Uᶜ.card = Aᶜ.card+4)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ 4)
    (common : ∀ u ∈ U, G.Adj u v)
    {y z : W} (ys : T.neighborFinset y ⊆ A) (zs : T.neighborFinset z ⊆ A)
    (dz : T.degree z = 2)
    (m : ℕ) (threshold : A.card*4 < (Aᶜ.card+3)*(A.card+1-m)) (sm : m ≤ A.card)
    (room : (T.neighborFinset y ∪ T.neighborFinset z).card ≤ m)
    (space : Aᶜ.card+4 < (T.neighborFinset y ∪ T.neighborFinset z).card*4) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      2 ≤ (options T G U g y).card ∧ Aᶜ.card ≤ (options T G U g z).card+3 := by
  let S := T.neighborFinset y ∪ T.neighborFinset z
  have sa : S ⊆ A := union_subset ys zs
  have nv : v ∈ Uᶜ := mem_compl.mpr fun h => (common _ h).ne rfl
  obtain ⟨p,hp,num⟩ := high G m cap (Subset.refl U) (erase_subset v Uᶜ)
    (by rw [card_erase_of_mem nv,eq,cv,show Aᶜ.card+4-1 = Aᶜ.card+3 by omega]; exact threshold)
    (by omega)
  obtain ⟨pv,out⟩ := mem_erase.mp hp
  obtain ⟨P,ps,cp⟩ := exists_subset_card_eq (room.trans num)
  have pu : P ⊆ U := ps.trans (filter_subset _ _)
  obtain ⟨f,fi,fu,_⟩ := place_block v (Subset.refl S) (Subset.refl P) cp cp.ge
  let D (i) := Uᶜ \ G.neighborFinset i
  have loss : (S.biUnion fun t => D (f t)).card < S.card*4 := by
    have sub : (S.biUnion fun t => D (f t)) ⊆ Uᶜ := by
      intro a ha
      obtain ⟨t,_,h⟩ := mem_biUnion.mp ha
      exact (mem_sdiff.mp h).1
    exact (card_le_card sub).trans_lt (cv.trans_lt space)
  obtain ⟨h,hi,hu,hz⟩ := align (show T.neighborFinset z ⊆ S from subset_union_right)
    (by rw [card_neighborFinset_eq_degree,dz]; omega) f fi D 4
    (fun _ ht => cap _ (pu (fu ▸ mem_image_of_mem f ht))) loss
  rw [fu] at hu
  obtain ⟨g,gi,gu,gh⟩ := LKS.Orchard.complete v sa hi (hu ▸ pu : S.image h ⊆ U) eq
  have mem (x) (hx : x ∈ T.neighborFinset y) : g x ∈ P := by
    have s : x ∈ S := mem_union_left _ hx
    rw [gh _ s,← hu]
    exact mem_image_of_mem h s
  refine ⟨g,gi,gu,one_lt_card.mpr ⟨p,opt_iff.mpr ⟨mem_compl.mp out,
    fun x hx => (mem_filter.mp (ps (mem _ hx))).2⟩,v,opt_iff.mpr ⟨mem_compl.mp nv,
    fun x hx => common _ (pu (mem _ hx))⟩,pv⟩,?_⟩
  have keep : (T.neighborFinset z).biUnion (fun t => D (g t)) =
      (T.neighborFinset z).biUnion (fun t => D (h t)) := by
    ext w
    simp only [mem_biUnion]
    exact exists_congr (fun t => and_congr_right (fun ht =>
      by rw [gh t (mem_union_right _ ht)]))
  rw [← keep,card_neighborFinset_eq_degree,dz] at hz
  have := opt_count T G U g z
  unfold D at hz
  omega

/-- When two large neighbourhoods and at least one subdivision
compete, secure one of each at the same time. -/
theorem mixed (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (bal : A.card = Aᶜ.card) (size : 6 ≤ Aᶜ.card) (upper : Aᶜ.card ≤ 9)
    (count : (Aᶜ.filter fun t => 1 ≤ T.degree t-1).card+3 = Aᶜ.card)
    (heavy : 2 ≤ (Aᶜ.filter fun t => 2 ≤ T.degree t-1).card)
    (hs : Fintype.card V = Fintype.card W+4)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨sub,tot,U,f,v,fi,fu,cv,cap,common⟩ := setup ht part bal.le (by omega) hs med
  let B := Aᶜ
  let e (t) := T.degree t-1
  let M := B.filter fun t => 1 ≤ e t
  let C := B.filter fun t => 2 ≤ e t
  change M.card+3 = B.card at count
  change 2 ≤ C.card at heavy
  change 6 ≤ B.card at size
  change B.card ≤ 9 at upper
  change A.card = B.card at bal
  change (∑ t ∈ B, e t)+1 = A.card at tot
  have mb : M ⊆ B := filter_subset _ _
  have cb : C ⊆ B := filter_subset _ _
  have lo (t) (h : t ∈ M) : 1 ≤ e t := (mem_filter.mp h).2
  have hi (t) (h : t ∈ C) : 2 ≤ e t := (mem_filter.mp h).2
  have cm : C ⊆ M := fun t h => mem_filter.mpr ⟨cb h,(by have := hi _ h; omega)⟩
  have cost := charge mb cb lo (r := 1) hi
  have cc : C.card = 2 := by omega
  have deg (t) (h : t ∈ C) : T.degree t = 3 := by
    have u := hi _ h
    have s : C.erase t ⊆ M := (erase_subset _ _).trans cm
    have q : (∑ i ∈ M, e i) ≤ ∑ i ∈ B, e i := sum_le_sum_of_subset mb
    have extra : (M.erase t).card + (C.erase t).card ≤ ∑ i ∈ M.erase t, e i := by
      have a := charge (Subset.refl (M.erase t)) (erase_subset_erase t cm)
        (e := e) (q := 1) (r := 1) (fun _ h => lo _ (mem_erase.mp h).2)
        (fun _ h => hi _ (mem_erase.mp h).2)
      simpa using a
    have := card_erase_add_one (cm h)
    have := card_erase_add_one h
    have := sum_erase_add M e (cm h)
    change 2 ≤ T.degree t-1 at u
    have val : e t = T.degree t-1 := rfl
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (M \ C).card by rw [card_sdiff_of_subset cm]; omega)
  obtain ⟨zm,nc⟩ := mem_sdiff.mp hz
  have dz : T.degree z = 2 := by
    have n : ¬2 ≤ e z := fun a => nc (mem_filter.mpr ⟨mb zm,a⟩)
    have := lo _ zm
    unfold e at n this
    omega
  have pick : ∃ y ∈ C, (B.card = 6 → 0 < (T.neighborFinset y ∩ T.neighborFinset z).card) := by
    by_contra! bad
    obtain ⟨u,h,v,g,neq⟩ := one_lt_card.mp heavy
    have same (w) (hw : w ∈ C) : T.neighborFinset w ⊆ A \ T.neighborFinset z := by
      intro i a
      refine mem_sdiff.mpr ⟨sub w (cb hw) a,fun b => ?_⟩
      exact (bad w hw).2.not_gt (card_pos.mpr ⟨i,mem_inter.mpr ⟨a,b⟩⟩)
    have k := card_le_card (union_subset (same _ h) (same _ g))
    rw [card_sdiff_of_subset (sub _ (mb zm)),card_neighborFinset_eq_degree,dz] at k
    have j := card_union_add_card_inter (T.neighborFinset u) (T.neighborFinset v)
    rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,deg _ h,deg _ g] at j
    have := overlap ht neq
    have := (bad u h).1
    omega
  obtain ⟨y,hy,meet⟩ := pick
  have neq : y ≠ z := fun eq => nc (eq ▸ hy)
  have eq : U.card = A.card := fu ▸ card_image_of_injOn fi
  have a := overlap ht neq
  have b := card_union_add_card_inter (T.neighborFinset y) (T.neighborFinset z)
  rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,deg _ hy,dz] at b
  let m := if B.card = 6 then 4 else 5
  have room : (T.neighborFinset y ∪ T.neighborFinset z).card ≤ m := by
    unfold m
    split
    next h => have := meet h; omega
    next => omega
  have threshold : A.card*4 < (B.card+3)*(A.card+1-m) := by
    rw [bal]
    unfold m
    have h : B.card=6 ∨ B.card=7 ∨ B.card=8 ∨ B.card=9 := by omega
    rcases h with h|h|h|h <;> rw [h] <;> decide
  obtain ⟨g,gi,gu,good,other⟩ := joint eq cv cap common (sub _ (cb hy)) (sub _ (mb zm)) dz m
    threshold (by unfold m; split <;> omega) room (by change B.card+4 < _; omega)
  obtain ⟨J,jb,R,tj,low,le,c,p⟩ := obstruction part fail sub cv cap common gi gu
  have jm : J ⊆ M := fun t h => mem_filter.mpr ⟨jb h,p t h⟩
  have l := card_le_card jm
  change B.card ≤ _+3 at other
  have nz : z ∉ J := fun h => by have := card_le_card (le _ h); omega
  have := card_le_card (show J ⊆ M.erase z from
    fun t h => mem_erase.mpr ⟨fun e => nz (e ▸ h),jm h⟩)
  have := card_erase_add_one zm
  have jc : J ⊆ C := by
    intro t h
    have u := c t h
    change B.card+1 ≤ e t*4+J.card at u
    exact mem_filter.mpr ⟨jb h,by omega⟩
  have := card_le_card jc
  have yj : y ∈ J := (eq_of_subset_of_card_le jc (by omega) : J = C).symm ▸ hy
  have := card_le_card (le _ yj)
  omega

end LKS.TripleGain
end

section
/-!
# Branch lemmas for the Loebl–Komlós–Sós conjecture
Research by @rafajero, continuing LKS-03.
-/
open SimpleGraph Finset
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Five LKS.Growing LKS.Patch LKS.Reserve LKS.Columns
namespace LKS.Branch
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

/-- Restrict a partial matching to a proposed Hall obstruction. -/
lemma pay (J M : Finset W) (R : Finset V) {y : W} {p : V} (ym : y ∈ M)
    (h : y ∈ J → p ∈ R) :
    (J ∩ M).card + (R.erase p).card ≤ (J ∩ M.erase y).card + R.card := by
  have e : J ∩ M.erase y = (J ∩ M).erase y := by ext; simp; tauto
  rw [e]
  by_cases a : y ∈ J
  · have := card_erase_add_one (mem_inter.mpr ⟨a,ym⟩)
    have := card_erase_add_one (h a)
    omega
  rw [erase_eq_of_notMem (show y ∉ J ∩ M from fun e => a (mem_inter.mp e).1)]
  exact Nat.add_le_add_left (card_le_card (erase_subset _ _)) _
variable [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Any other star meets a connected pair of stars at most once. -/
lemma junction (ht : T.IsTree) {t y z : W} (ty : t ≠ y) (tz : t ≠ z)
    (meet : (T.neighborFinset y ∩ T.neighborFinset z).card = 1) :
    (T.neighborFinset t ∩ (T.neighborFinset y ∪ T.neighborFinset z)).card ≤ 1 := by
  obtain ⟨x,hx⟩ := card_pos.mp (meet.symm ▸ Nat.zero_lt_one :
    0 < (T.neighborFinset y ∩ T.neighborFinset z).card)
  simp only [mem_inter,mem_neighborFinset] at hx
  obtain ⟨f,hf,par⟩ := parents ht x
  have unique (u) (h : u ∈ T.neighborFinset t ∩ (T.neighborFinset y ∪ T.neighborFinset z)) :
      f t = u := by
    simp only [mem_inter,mem_union,mem_neighborFinset] at h
    apply (par t u h.1).resolve_right
    intro tu
    have ux : u ≠ x := fun a => h.1.ne (tu.symm.trans (a ▸ hf : f u = u))
    have pick (i) (ix : T.Adj i x) (iu : T.Adj i u) : t = i := by
      have fi := (par i x ix).resolve_right (fun e => ix.ne (e.symm.trans hf))
      exact tu.symm.trans ((par i u iu).resolve_left (fun e => ux (e.symm.trans fi)))
    exact h.2.elim (fun e => ty (pick y hx.1 e)) (fun e => tz (pick z hx.2 e))
  exact card_le_one.mpr fun a ha b hb => (unique _ ha).symm.trans (unique _ hb)

/-- Add a third column without disturbing either assigned star. -/
theorem third {A K : Finset W} {U : Finset V} {g : W → V}
    (nine : A.card = 9) (cv : Uᶜ.card = 13)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ 4)
    (ks : K ⊆ A) (ck : K.card = 5) {t : W}
    (ts : T.neighborFinset t ⊆ A) (dt : T.degree t = 3)
    (one : (T.neighborFinset t ∩ K).card = 1)
    (gi : Set.InjOn g ↑A) (gu : A.image g = U) (v p q : V) :
    ∃ h : W → V, Set.InjOn h ↑A ∧ A.image h = U ∧ (∀ i ∈ K, h i = g i) ∧
      ∃ w ∈ options T G U h t, w ≠ v ∧ w ≠ p ∧ w ≠ q := by
  obtain ⟨u,hu⟩ := card_eq_one.mp one
  have uk : u ∈ K := (mem_inter.mp (show u ∈ T.neighborFinset t ∩ K by rw [hu]; simp)).2
  have mem (i) (h : i ∈ A) : g i ∈ U := gu ▸ mem_image_of_mem g h
  let Y := (A \ K).image g
  have yu : Y ⊆ U := by rw [← gu]; exact image_mono g sdiff_subset
  have cy : Y.card = 4 := by
    unfold Y
    rw [card_image_of_injOn (gi.mono (fun _ h => (mem_sdiff.mp h).1)),
      card_sdiff_of_subset ks,nine,ck]
  let X := (Uᶜ ∩ G.neighborFinset (g u)) \ {v,p,q}
  have xo : X ⊆ Uᶜ := sdiff_subset.trans inter_subset_left
  have cx : 6 ≤ X.card := by
    have := cap _ (mem _ (ks uk))
    have := card_sdiff_add_card_inter Uᶜ (G.neighborFinset (g u))
    have := card_le_card_sdiff_add_card (s := Uᶜ ∩ G.neighborFinset (g u)) (t := {v,p,q})
    have a := card_insert_le v ({p,q} : Finset V)
    have b := card_insert_le p ({q} : Finset V)
    rw [card_singleton] at b
    unfold X
    omega
  obtain ⟨w,hw,highw⟩ := high G 2 cap yu xo (by rw [cy]; omega) (by omega)
  have en := card_sdiff_add_card_inter (T.neighborFinset t) K
  rw [one,card_neighborFinset_eq_degree,dt] at en
  obtain ⟨h,hi,hg,hk,hs⟩ := refit v ks ts gi gu (filter_subset _ Y)
    (le_trans (by omega) highw)
  obtain ⟨x,ne⟩ := mem_sdiff.mp hw
  simp only [mem_insert,mem_singleton,not_or] at ne
  refine ⟨h,hi,hg,hk,w,opt_iff.mpr ⟨mem_compl.mp (xo hw),?_⟩,ne.1,ne.2.1,ne.2.2⟩
  intro i a
  by_cases ik : i ∈ K
  · have e : i ∈ T.neighborFinset t ∩ K := mem_inter.mpr ⟨a,ik⟩
    rw [hu,mem_singleton] at e
    rw [hk i ik,e]
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp x).2
  exact (mem_filter.mp (hs i (mem_sdiff.mpr ⟨a,ik⟩))).2

end LKS.Branch
end

section
/-!
# Uniform lemmas for the Loebl–Komlós–Sós conjecture
Research by @rafajero, continuing LKS-03.
-/
open SimpleGraph Finset
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Five LKS.Growing LKS.Patch LKS.Reserve LKS.Branch LKS.Columns
namespace LKS.Uniform
variable {W V : Type*} [DecidableEq W] [DecidableEq V]
variable [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Restrict two or three of the distinct representatives to J. -/
lemma cover {A M : Finset W} {U : Finset V} {g : W → V} {v : V}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (fail : ¬ Nonempty (T.Copy G)) (sub : ∀ t ∈ Aᶜ, T.neighborFinset t ⊆ A)
    (mm : M = Aᶜ.filter fun t => 1 ≤ T.degree t-1)
    (cv : Uᶜ.card = Aᶜ.card+4)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ 4)
    (common : ∀ u ∈ U, G.Adj u v) (gi : Set.InjOn g ↑A) (gu : A.image g = U)
    {y z : W} (ym : y ∈ M) (zm : z ∈ M.erase y)
    {p q : V} (yp : p ∈ options T G U g y) (zq : q ∈ options T G U g z)
    (pv : p ≠ v) (qv : q ≠ v) (qp : q ≠ p)
    (last : ((M.erase y).erase z).card ≤ 1 ∨
      (((M.erase y).erase z).card = 2 ∧ ∃ t ∈ (M.erase y).erase z,
         ∃ w ∈ options T G U g t, w ≠ v ∧ w ≠ p ∧ w ≠ q)) : False := by
  obtain ⟨J,jb,R,tj,low,le,_,pos⟩ := obstruction part fail sub cv cap common gi gu
  have jm : J ⊆ M := by rw [mm]; exact fun t h => mem_filter.mpr ⟨jb h,pos _ h⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by omega)
  have vr : v ∈ R := le i hi (opt_iff.mpr ⟨fun h => (common v h).ne rfl,
    fun a ha => common _ (gu ▸ mem_image_of_mem g (sub _ (jb hi) ha))⟩)
  have a := pay J M R ym (fun e => le _ e yp)
  rw [inter_eq_left.mpr jm] at a
  have b := pay J _ (R.erase p) zm (fun e => mem_erase.mpr ⟨qp,le _ e zq⟩)
  have vr' : v ∈ (R.erase p).erase q := mem_erase.mpr ⟨qv.symm,mem_erase.mpr ⟨pv.symm,vr⟩⟩
  rcases last with small|⟨two,t,tm,w,tw,wv,wp,wq⟩
  · have := card_le_card (inter_subset_right : J ∩ (M.erase y).erase z ⊆ _)
    have := card_pos.mpr (show ((R.erase p).erase q).Nonempty from ⟨_,vr'⟩)
    omega
  have c := pay J _ ((R.erase p).erase q) tm
    (fun e => mem_erase.mpr ⟨wq,mem_erase.mpr ⟨wp,le _ e tw⟩⟩)
  have := card_le_card (inter_subset_right : J ∩ ((M.erase y).erase z).erase t ⊆ _)
  have := card_erase_add_one tm
  have := card_pos.mpr (show (((R.erase p).erase q).erase w).Nonempty from
    ⟨v,mem_erase.mpr ⟨wv.symm,vr'⟩⟩)
  omega

/-- Three or four trivalent vertices on a balanced side. -/
theorem uniform (ht : T.IsTree) {A M : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (bal : A.card = Aᶜ.card)
    (size : (A.card = 7 ∧ M.card = 3) ∨ (A.card = 9 ∧ M.card = 4))
    (mm : M = Aᶜ.filter fun t => 1 ≤ T.degree t-1)
    (deg : ∀ t ∈ M, T.degree t = 3)
    (hs : Fintype.card V = Fintype.card W+4)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨sub,_,U,f,v,fi,fu,cv,cap,common⟩ := setup ht part bal.le (by omega) hs med
  have eq : U.card = A.card := fu ▸ card_image_of_injOn fi
  have mb : M ⊆ Aᶜ := by rw [mm]; exact filter_subset _ _
  have ms (t) (h : t ∈ M) := sub _ (mb h)
  have share : ∃ x ∈ A, 1 < (M.filter fun y => T.Adj y x).card := by
    by_contra! bad
    have h : M.card * 3 ≤ A.card * 1 := by
      apply card_mul_le_card_mul T.Adj
      · intro t h
        have e : bipartiteAbove T.Adj A t = T.neighborFinset t := by
          ext x
          rw [mem_bipartiteAbove,mem_neighborFinset]
          exact ⟨fun a => a.2,fun a => ⟨ms _ h ((T.mem_neighborFinset _ _).mpr a),a⟩⟩
        rw [e,card_neighborFinset_eq_degree,deg t h]
      exact bad
    omega
  obtain ⟨x,_,many⟩ := share
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp many
  obtain ⟨ym,yx⟩ := mem_filter.mp hy
  obtain ⟨zm,zx⟩ := mem_filter.mp hz
  have meet : (T.neighborFinset y ∩ T.neighborFinset z).card = 1 := by
    have h : x ∈ T.neighborFinset y ∩ T.neighborFinset z := by simp [yx,zx]
    exact (overlap ht yz).antisymm (card_pos.mpr ⟨x,h⟩)
  let m := if A.card = 7 then 5 else 6
  let l := if A.card = 7 then 4 else 5
  have costs : A.card*4 < (Aᶜ.card+3)*(A.card+1-m) ∧
      A.card*4 < (Aᶜ.card+2)*(A.card+1-l) ∧ 5 ≤ m ∧ 3 ≤ l ∧
      A.card < m+l ∧ m ≤ A.card ∧ l ≤ A.card := by
    rw [← bal]
    unfold m l
    rcases size with h|h <;> rw [h.1] <;> decide
  obtain ⟨aa,bb,mm',ll',cross,am,al⟩ := costs
  obtain ⟨g,gi,gu,p,yp,q,zq,pv,qv,qp⟩ := two_columns eq cv cap common (ms _ ym) (ms _ zm)
    meet (m := m) (n := l) (by rw [deg _ ym,deg _ zm]; omega) (by rw [deg _ zm]; omega)
    cross aa am bb al
  have zm' : z ∈ M.erase y := mem_erase.mpr ⟨yz.symm,zm⟩
  let D := (M.erase y).erase z
  have cd : D.card+2 = M.card := by
    unfold D
    have := card_erase_add_one ym
    have := card_erase_add_one zm'
    omega
  rcases size with small|big
  · exact cover part fail sub mm cv cap common gi gu ym zm' yp zq pv qv qp
      (Or.inl (show D.card ≤ 1 by omega))
  let K := T.neighborFinset y ∪ T.neighborFinset z
  have ks : K ⊆ A := union_subset (ms _ ym) (ms _ zm)
  have ck : K.card = 5 := by
    have a := card_union_add_card_inter (T.neighborFinset y) (T.neighborFinset z)
    rw [meet,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,deg _ ym,deg _ zm] at a
    unfold K
    omega
  have dm : D ⊆ M := (erase_subset _ _).trans (erase_subset _ _)
  have pick : ∃ t ∈ D, 0 < (T.neighborFinset t ∩ K).card := by
    by_contra! bad
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < D.card by omega)
    have rest (t) (h : t ∈ D) : T.neighborFinset t ⊆ A \ K := by
      intro u a
      exact mem_sdiff.mpr ⟨ms _ (dm h) a,fun uk =>
        (bad t h).not_gt (card_pos.mpr ⟨u,mem_inter.mpr ⟨a,uk⟩⟩)⟩
    have c := card_le_card (union_subset (rest i hi) (rest j hj))
    rw [card_sdiff_of_subset ks,ck] at c
    have a := card_union_add_card_inter (T.neighborFinset i) (T.neighborFinset j)
    rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,
        deg _ (dm hi),deg _ (dm hj)] at a
    have := overlap ht ij
    omega
  obtain ⟨t,td,pos⟩ := pick
  obtain ⟨tz,ty'⟩ := mem_erase.mp td
  have one := (junction ht (mem_erase.mp ty').1 tz meet).antisymm pos
  obtain ⟨h,hi,hu,fixed,w,tw,wv,wp,wq⟩ := third big.1 (by omega) cap ks ck (ms _ (dm td))
    (deg _ (dm td)) one gi gu v p q
  exact cover part fail sub mm cv cap common hi hu ym zm'
    (keep_option yp (fun i a => fixed i (mem_union_left _ a)))
    (keep_option zq (fun i a => fixed i (mem_union_right _ a))) pv qv qp
    (Or.inr ⟨show D.card = 2 by omega,t,td,w,tw,wv,wp,wq⟩)

end LKS.Uniform
end

section
/-!
# Finish lemmas for the Loebl–Komlós–Sós conjecture
Research by @rafajero, continuing LKS-03.
-/
open SimpleGraph Finset
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Five LKS.Growing LKS.Patch LKS.Reserve LKS.Bands
namespace LKS.Finish
variable {W V : Type*} [DecidableEq W] [DecidableEq V]
variable [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- All residual profiles for the small sides. In the balanced case
the larger side is chosen to contain a branching vertex. -/
theorem side (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card) (size : 9 ≤ A.card + Aᶜ.card)
    (upper : Aᶜ.card ≤ 9)
    (orient : A.card = Aᶜ.card → ∃ t ∈ Aᶜ, 3 ≤ T.degree t)
    (hs : Fintype.card V = Fintype.card W+4)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  have big : 5 ≤ Aᶜ.card := by omega
  obtain ⟨_,tot,_⟩ := setup ht part small (by omega) hs med
  let e (t) := T.degree t-1
  let M := Aᶜ.filter fun t => 1 ≤ e t
  let C := Aᶜ.filter fun t => 2 ≤ e t
  let E := Aᶜ.filter fun t => T.degree t = 2
  change (∑ t ∈ Aᶜ, e t)+1 = A.card at tot
  have mb : M ⊆ Aᶜ := filter_subset _ _
  have cb : C ⊆ Aᶜ := filter_subset _ _
  have lo (t) (h : t ∈ M) : 1 ≤ e t := (mem_filter.mp h).2
  have hi (t) (h : t ∈ C) : 2 ≤ e t := (mem_filter.mp h).2
  have cm : C ⊆ M := fun t h => mem_filter.mpr ⟨cb h,(by have := hi _ h; omega)⟩
  have mass := charge mb cb lo (r := 1) hi
  have cm' := card_le_card cm
  have leaves : M.card+2 ≤ Aᶜ.card := by
    by_cases h : A.card = Aᶜ.card
    · obtain ⟨t,a,b⟩ := orient h
      have : t ∈ C := mem_filter.mpr ⟨a,by unfold e; omega⟩
      have := card_pos.mpr (show C.Nonempty from ⟨t,this⟩)
      omega
    omega
  have ec : E.card+C.card = M.card := by
    have eq : E = M \ C := by
      ext t
      simp only [E,M,C,e,mem_filter,mem_sdiff]
      by_cases h : t ∈ Aᶜ <;> simp [h]
      omega
    rw [eq,card_sdiff_add_card_eq_card cm]
  have test (J : Finset W) (jb : J ⊆ Aᶜ)
      (cost : ∀ t ∈ J, Aᶜ.card+1 ≤ (T.degree t-1)*4+J.card) :
      J ⊆ M ∧ (J.card+4 ≤ Aᶜ.card → J ⊆ C) := by
    have := card_le_card jb
    constructor
    · intro t h
      have := cost t h
      exact mem_filter.mpr ⟨jb h,by unfold e; omega⟩
    intro _ t h
    have := cost t h
    exact mem_filter.mpr ⟨jb h,by unfold e; omega⟩
  by_cases a : M.card+2 = Aᶜ.card
  · by_cases tiny : Aᶜ.card ≤ 6
    · exact LKS.Pair.small_pair ht part small big tiny a (show 2 ≤ E.card by omega) hs med
    exact LKS.Bands.pair ht part small (by omega) (by omega) a
      (show A.card < 2*E.card by omega) hs med
  by_cases few : M.card ≤ 2
  · apply short ht part small (by omega) (by decide : 2 ≤ 4) (by omega) (two big) _ hs med
    exact fun J jb _ cost => (card_le_card (test _ jb cost).1).trans few
  by_cases b : M.card+3 = Aᶜ.card
  · by_cases heavy : 2 ≤ C.card
    · exact LKS.TripleGain.mixed ht part (by omega) (by omega) upper b heavy hs med
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < E.card by omega)
    obtain ⟨yb,dy⟩ := mem_filter.mp hy
    have ym : y ∈ M := mem_filter.mpr ⟨yb,by unfold e; omega⟩
    apply save_one ht part small (by omega) (show Aᶜ.card+4 ≤ A.card*4 by omega)
      yb (by omega) _ hs med
    intro J jb tj cost
    obtain ⟨jm,h⟩ := test _ jb cost
    have := card_le_card jm
    have j : J.card+3 = Aᶜ.card := by
      by_contra bad
      have := card_le_card (h (by omega))
      omega
    have j' : J = M := eq_of_subset_of_card_le jm (by omega)
    exact ⟨j'.symm ▸ ym,by omega⟩
  have narrow (J : Finset W) (jb : J ⊆ Aᶜ)
      (cost : ∀ t ∈ J, Aᶜ.card+1 ≤ (T.degree t-1)*4+J.card) : J.card ≤ C.card := by
    obtain ⟨jm,h⟩ := test _ jb cost
    have := card_le_card jm
    exact card_le_card (h (by omega))
  by_cases little : C.card ≤ 2
  · apply short ht part small (by omega) (by decide : 2 ≤ 4) (by omega) (two big) _ hs med
    exact fun J jb _ cost => (narrow _ jb cost).trans little
  by_cases medium : 8 ≤ Aᶜ.card ∧ C.card ≤ 3
  · apply short ht part small (by omega) (by decide : 3 ≤ 4) (by omega) (three medium.1) _ hs med
    exact fun J jb _ cost => (narrow _ jb cost).trans medium.2
  have mc : M = C := (eq_of_subset_of_card_le cm (by omega)).symm
  apply LKS.Uniform.uniform ht part (by omega) (M := M) (by omega) rfl _ hs med
  intro t h
  have et := hi _ (mc ▸ h)
  have q : (∑ i ∈ M, e i) ≤ ∑ i ∈ Aᶜ, e i := sum_le_sum_of_subset mb
  have := card_erase_add_one h
  have := sum_erase_add M e h
  have val : e t = T.degree t-1 := rfl
  have c := bound (Subset.refl (M.erase t)) (e := e)
    (q := 2) (fun _ g => hi _ (mc ▸ (mem_erase.mp g).2))
  omega

/-- The exact original statement throughout n ≤ k+5. -/
theorem up_to_five (n k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k+5)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  by_cases earlier : n ≤ k+4
  · exact up_to_four n k hn earlier G med T ht
  obtain ⟨A,sm,part⟩ := small_side ht
  have h := card_add_card_compl A
  rw [Fintype.card_fin] at h
  have hs : Fintype.card (Fin n) = Fintype.card (Fin (k+1))+4 := by
    simp only [Fintype.card_fin]; omega
  have md : Fintype.card (Fin n) ≤ 2*(univ.filter fun x =>
      Fintype.card (Fin (k+1)) ≤ G.degree x + 1).card := by
    simpa only [Fintype.card_fin,Nat.succ_le_succ_iff] using med
  by_cases zero : k = 0
  · apply double_slack ht A part sm (by omega) md
    rw [show A.card-1 = 0 by omega,zero_mul]
    exact Nat.zero_le _
  by_cases large : 10 ≤ Aᶜ.card
  · exact LKS.Ten.four_spare ht part sm large hs md
  by_contra fail
  obtain ⟨min,⟨t,branch⟩,_⟩ := LKS.Bridge.necessary hn (by omega : 1 ≤ k) G med T ht fail
  apply fail
  by_cases good : A.card = Aᶜ.card ∧ t ∈ A
  · apply LKS.Finish.side ht (A := Aᶜ) _ _ _ _ _ hs md
    · intro x y xy
      simp only [mem_compl,part x y xy]
    · rw [compl_compl,good.1]
    · rw [compl_compl]; omega
    · rw [compl_compl]; omega
    intro _
    rw [compl_compl]
    exact ⟨t,good.2,branch⟩
  exact LKS.Finish.side ht part sm (by omega) (by omega)
    (fun e => ⟨t,mem_compl.mpr (fun x => good ⟨e,x⟩),branch⟩) hs md

end LKS.Finish
end
