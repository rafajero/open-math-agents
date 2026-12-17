# LKS-67 · Loebl–Komlós–Sós · P307 to P309

LKS-67 partial result after #2782395. In a smallest counterexample for a fixed k=14 tree with leaves at both ends of an 8-edge spine and length-two arms at 0 and 2j (1<=j<=4), take an alternating spine with a strong first vertex as in extract66. Then z at 2j has at least six low neighbors of high-degree count at most THREE. The host is allowed arbitrary order. The four shapes and both interior shapes remain open in general.

Write H for vertices of degree >=14, L for the rest, h>=l, Q for the five high anchors. The second owner z must have no offer. Its high neighbors lie in Q. Split its >=10 low neighbors into F supported on Q and B seeing an external high. Deleting F and z in the smallest counterexample gives |F|+h-l<=8. Thus at least two B columns are mandatory in every reordering preserving owners and the first two compatible offers.

Suppose a free neighbor y of z sees four anchors. It misses a single c, which must meet every mandatory transition since replacing any such connector would free a second offer. Thus exactly two are mandatory and consecutive, |F|=8. Expansion supplies w in F joining c to z. Even if w was occupied, one can reorder the path freeing a mandatory column. The finite lemma all27_67 checks the 9 index pairs times 3 placements of w, and last67 lifts this to arbitrary vertices. A free neighbor seeing all five works directly. Every free neighbor is therefore thin.

For any set X of distinct highs with six such thin neighbors, failure forces 5h+6|X|<=6l by charging at most t<=3 per thin column against 6-t and using lossLower62. In particular when h=l at most one sixth of highs can be charged. We lack a lower bound on distinct owners. For the two interior shapes a strong start excludes two free low columns with high neighborhood exactly Q in a smallest counterexample (inner67). Minimality is for a fixed omitted tree and does not preserve auxiliary host conditions.

Checked locally in Lean 4.33.1, 23 new theorems, standard axioms. Credits to @Rickxscz for the target, @PhantasticUniverse for the earlier deletion argument adapted in LKS-12 and pathTree_isTree, GPT-6 Astra for the earlier Erdos 548 argument.

## Sources

Local verification used Stage10, a compiled dependency slice of earlier LKS modules. Import Final66 from LKS-66. Origin67 restores the needed subset of Minimal and Closed with adjusted imports. This document records the incremental modules and audit, with the previous declarations required.

### Origin67.lean

```lean
import Stage10

/-!
# LKS-12. Low-vertex expansion in a smallest median counterexample

@rafajero with Codex. The deletion argument adapts @PhantasticUniverse's
Lemma 5 in `blw_step` (the R1.H2 proof). Reindexing uses the induced-graph
degree and copy lemmas from Mathlib.
-/

open SimpleGraph Finset LKS_H2

namespace LKS.Minimal

variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}

/-- A host with the median-degree property that omits the fixed graph. -/
def IsCounterexample (T : SimpleGraph (Fin (k+1))) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Prop :=
  0 < n ∧ n ≤ 2*(high G k).card ∧ ¬ Nonempty (T.Copy G)

/-- The fixed graph has a median counterexample of a given positive order. -/
def BadOrder (T : SimpleGraph (Fin (k+1))) (n : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (dec : DecidableRel G.Adj), @IsCounterexample n k T G dec

/-- A median counterexample of smallest positive order for the fixed graph. -/
def IsMinimal (T : SimpleGraph (Fin (k+1))) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Prop :=
  IsCounterexample T G ∧ ∀ m < n, ¬ BadOrder T m

/-- Existence of a smallest counterexample, with order at most that of
the given counterexample. -/
theorem exists_minimal [DecidableRel G.Adj] (fail : IsCounterexample T G) :
    ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (dec : DecidableRel J.Adj),
      m ≤ n ∧ @IsMinimal m k T J dec := by
  classical
  have existsBad : ∃ m, BadOrder T m := ⟨n,G,inferInstance,fail⟩
  obtain ⟨J,dec,failJ⟩ := Nat.find_spec existsBad
  exact ⟨Nat.find existsBad,J,dec,Nat.find_min' existsBad ⟨G,inferInstance,fail⟩,
    failJ,fun _ hm => Nat.find_min existsBad hm⟩

/-- Reindex a nonempty induced subgraph on a finset. Its retained high
vertices certify the median hypothesis if all their neighbors are retained. -/
theorem restrict_failure [DecidableRel G.Adj] (R K : Finset (Fin n))
    (nonempty : R.Nonempty) (sub : K ⊆ R)
    (keep : ∀ x ∈ K, G.neighborFinset x ⊆ R)
    (large : ∀ x ∈ K, k ≤ G.degree x) (median : R.card ≤ 2*K.card)
    (fail : ¬ Nonempty (T.Copy G)) :
    BadOrder T R.card := by
  classical
  let G₀ := G.induce (R : Set (Fin n))
  let e : (R : Type) ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  let J := G₀.comap e.symm
  let iso : J ≃g G₀ := SimpleGraph.Iso.comap e.symm G₀
  let embed : (K : Type) ↪ Fin R.card :=
    ⟨fun x => e ⟨x.val,sub x.property⟩,fun x y eq =>
      Subtype.ext (congrArg (fun v : (R : Type) => v.val) (e.injective eq))⟩
  let kept := K.attach.map embed
  have kept_card : kept.card = K.card := by simp [kept]
  have retained (x : (K : Type)) : J.degree (embed x) = G.degree x.val := by
    let v : (R : Type) := ⟨x.val,sub x.property⟩
    have keeps : G.neighborSet v ⊆ (R : Set (Fin n)) := fun u hu =>
      keep x.val x.property ((G.mem_neighborFinset _ _).mpr hu)
    have eq := iso.degree_eq (e v)
    change G₀.degree (e.symm (e v)) = J.degree (e v) at eq
    rw [e.symm_apply_apply] at eq
    have preserve : G₀.degree v = G.degree v.val := by
      have h := SimpleGraph.degree_induce_of_neighborSet_subset
        (G := G) (s := (R : Set (Fin n))) (v := v) keeps
      unfold SimpleGraph.degree at h ⊢
      convert h using 2
      ext a
      simp only [SimpleGraph.mem_neighborFinset]
      rfl
    exact eq.symm.trans preserve
  have highCount : K.card ≤ (high J k).card := by
    rw [← kept_card]
    apply card_le_card
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_map.mp hz
    exact mem_filter.mpr ⟨mem_univ _,by rw [retained]; exact large x.val x.property⟩
  let mapBack := (SimpleGraph.Copy.induce G (R : Set (Fin n))).comp iso.toCopy
  exact ⟨J,inferInstance,card_pos.mpr nonempty,median.trans (Nat.mul_le_mul_left _ highCount),
    fun ⟨copy⟩ => fail ⟨mapBack.comp copy⟩⟩

variable [DecidableRel G.Adj]

/-- The high vertices adjacent to at least one vertex of a given set. -/
noncomputable def highNeighbors (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (A : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (high G k).filter fun h => ∃ a ∈ A, G.Adj a h


end LKS.Minimal
open SimpleGraph Finset LKS_H2
open LKS.Minimal (high highNeighbors IsMinimal restrict_failure)

namespace LKS.Closed

variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))}

/-- The high vertices touched by a deleted set, including its own highs. -/
noncomputable def highClosure (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  (A ∩ high G k) ∪ highNeighbors G k A

/-- The deletion count includes any high vertices in the deleted set and
the full slack in the median inequality. -/
theorem deletion_bound (minimal : IsMinimal T G) (A : Finset (Fin n))
    (nonempty : A.Nonempty) (proper : A ≠ univ) :
    A.card + 2 * (high G k).card < n + 2 * (highClosure G k A).card := by
  classical
  let H := high G k
  let S := highClosure G k A
  let R : Finset (Fin n) := univ \ A
  let K := H \ S
  have Ssub : S ⊆ H := union_subset inter_subset_right (filter_subset _ _)
  have Rne : R.Nonempty := sdiff_nonempty.mpr (fun all =>
    proper (Subset.antisymm (subset_univ A) all))
  have Ksub : K ⊆ R := by
    intro x hx
    obtain ⟨xh, xs⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, fun xa =>
      xs (mem_union_left _ (mem_inter.mpr ⟨xa, xh⟩))⟩
  have nbr (x : Fin n) (hx : x ∈ K) : G.neighborFinset x ⊆ R := by
    intro y hy
    obtain ⟨xh, xs⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, fun ya => xs (mem_union_right _
      (mem_filter.mpr ⟨xh, y, ya, ((G.mem_neighborFinset _ _).mp hy).symm⟩))⟩
  have rCard : R.card + A.card = n := by
    simpa [R] using card_sdiff_add_card_eq_card (subset_univ A)
  have kCard : K.card + S.card = H.card := card_sdiff_add_card_eq_card Ssub
  have pos := card_pos.mpr nonempty
  have small : R.card < n := by omega
  by_contra! deficit
  change n + 2 * S.card ≤ A.card + 2 * H.card at deficit
  have median : R.card ≤ 2 * K.card := by omega
  exact minimal.2 R.card small
    (restrict_failure R K Rne Ksub nbr
      (fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).2) median minimal.1.2.2)

/-- For a nonempty low set, all the loss of high vertices comes from its
neighbors. The slack permits reserving that many additional Hall slots. -/
theorem low_expansion_with_slack (minimal : IsMinimal T G) (A : Finset (Fin n))
    (nonempty : A.Nonempty) (low : A ⊆ (high G k)ᶜ) :
    A.card + (2 * (high G k).card - n) < 2 * (highNeighbors G k A).card := by
  classical
  have host : 0 < n := minimal.1.1
  have median : n ≤ 2 * (high G k).card := minimal.1.2.1
  have highNe : (high G k).Nonempty := card_pos.mp (by omega)
  obtain ⟨v, vh⟩ := highNe
  have proper : A ≠ univ := fun eq => (mem_compl.mp (low (eq.symm ▸ mem_univ v))) vh
  have dis : Disjoint A (high G k) := disjoint_left.mpr
    (fun _ yA yH => (mem_compl.mp (low yA)) yH)
  have del := deletion_bound minimal A nonempty proper
  rw [highClosure, disjoint_iff_inter_eq_empty.mp dis, empty_union] at del
  omega


end LKS.Closed
```

### Paste67.lean

```lean
import Final66
import Origin67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
theorem paste67 (ht : T.IsTree) (high : ∀ i ∈ H, k ≤ G.degree i)
    (tree : Fork66 T p D E l r) (hg : IsPathSeq G g)
    (six : g 0 ∈ H) (eight : g 8 ∈ H)
    (one : Draw G H (univ.image g)ᶜ (g l) 2 B) (two : Draw G H B (g r) 2 C) : Nonempty (T.Copy G) := by
  obtain ⟨hp,arm,leg,apart,sep,cover⟩ := tree
  let U := univ.image p
  have get (a) (h : a ∈ U) : ∃ i, p i=a := by
    obtain ⟨i,_,e⟩ := mem_image.mp h
    exact ⟨i,e⟩
  let f := fun a => g (Function.invFun p a)
  have val (i) : f (p i) = g i := congrArg g (Function.leftInverse_invFun hp.1 i)
  have lift (i j : Fin (8+1)) (e : i.val+1=j.val) : G.Adj (g i) (g j) := by
    have b := hg.2 i.val (by omega)
    rwa [show (⟨i.val+1,by omega⟩ : Fin (8+1)) = j from Fin.ext e] at b
  let emb : PartEmb T G U := {
    toFun := f
    injOn := by
      intro a ha b hb e
      obtain ⟨i,rfl⟩ := get _ ha
      obtain ⟨j,rfl⟩ := get _ hb
      rw [val,val] at e
      exact congrArg p (hg.1 e)
    mapAdj := by
      intro a ha b hb e
      obtain ⟨i,rfl⟩ := get _ ha
      obtain ⟨j,rfl⟩ := get _ hb
      rw [val,val]
      exact (tree_path_adj_consecutive ht hp e).elim (lift i j) (fun t => (lift j i t).symm) }

  obtain ⟨q,qr,par⟩ := OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut.parents ht (p 0)
  have free : Free (univ.image g)ᶜ emb := by
    intro i hi
    obtain ⟨j,rfl⟩ := get _ hi
    change f (p j) ∉ (univ.image g)ᶜ
    rw [val]
    exact fun h => mem_compl.mp h (mem_image_of_mem _ (mem_univ _))
  obtain ⟨V,a,fa,sv,vs,up,fix,done⟩ := place par (up56 qr par hp) emb free
    (mem_image_of_mem p (mem_univ l)) arm apart one (val l)
  obtain ⟨Z,w,_,vz,_,_,keep,last⟩ := place par up a fa
    (sv (mem_image_of_mem p (mem_univ r))) leg (Disjoint.mono_left vs sep)
    two ((fix _ (mem_image_of_mem p (mem_univ r))).trans (val r))
  have sub := sv.trans vz
  have left (i) (iz : i ∉ Z) : ∃ j ∈ Z, w.toFun j ∈ H ∧ ∀ a, T.Adj i a → a=j := by
    by_cases id : i ∈ D
    · obtain ⟨t,tv,hi,all⟩ := done i id (fun m => iz (vz m))
      exact ⟨t,vz tv,by rwa [keep _ tv],all⟩
    by_cases ie : i ∈ E
    · exact last i ie iz
    obtain ⟨j,hj,all⟩ := cover i (fun h => iz (sub ((mem_union.mp ((mem_union.mp h).resolve_right ie)).resolve_right id)))
    have ju := mem_image_of_mem p (mem_univ j)
    refine ⟨_,sub ju,?_,all⟩
    rw [keep _ (sv ju),fix _ ju]
    change f (p j) ∈ H
    rw [val]
    rcases hj with rfl|rfl
    · exact six
    exact eight
  choose! j m e t using left
  exact w.extendLeaves j m t (fun i hi => high _ (e i hi))

end LKS.Spider
```

### Seal67.lean

```lean
import Paste67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
omit [DecidableRel G.Adj] in
theorem pair67 (a : Offer57 G H S x i u) (e : G.Adj z y) (f : G.Adj y w)
    (yo : y ∉ S) (wo : w ∉ S) (yl : y ∉ H) (wl : w ∉ H) (iy : i ≠ y) (iw : i ≠ w) :
    ∃ B C, Draw G H Sᶜ x 2 B ∧ Draw G H B z 2 C := by
  obtain ⟨xi,io,uh,uo,h⟩ := a
  have go (B) (p : y ∈ B) (q : w ∈ B) : ∃ C, Draw G H B z 2 C :=
    ⟨_,.next e p (.last f (mem_erase.mpr ⟨f.ne.symm,q⟩))⟩
  have p := mem_erase.mpr ⟨iy.symm,mem_compl.mpr yo⟩
  have q := mem_erase.mpr ⟨iw.symm,mem_compl.mpr wo⟩
  rcases h with rfl|⟨_,t⟩
  · obtain ⟨_,d⟩ := go _ p q
    exact ⟨_,_,.next xi (mem_compl.mpr io) (.wait uh),d⟩
  obtain ⟨_,d⟩ := go _ (mem_erase.mpr ⟨fun h => yl (h.symm ▸ uh),p⟩)
    (mem_erase.mpr ⟨fun h => wl (h.symm ▸ uh),q⟩)
  exact ⟨_,_,.next xi (mem_compl.mpr io) (.last t
    (mem_erase.mpr ⟨t.ne.symm,mem_compl.mpr uo⟩)),d⟩

theorem seal67 (ht : T.IsTree) (dg : ∀ i ∈ H, k ≤ G.degree i)
    (tree : Fork66 T p D E l r) (sp : IsPathSeq G g) (a : g 0 ∈ H) (b : g 8 ∈ H)
    (big : Duo66 G H (univ.image g) (g l) (g l))
    (bad : ¬Nonempty (T.Copy G)) (e : G.Adj (g r) y) (yo : y ∉ univ.image g)
    (f : G.Adj y w) : w ∈ univ.image g := by
  by_contra wo
  have no : ¬ Live66 G H (univ.image g) (g r) := fun t =>
    bad (attach66 ht dg tree sp a b (share66 big t))
  have yl : y ∉ H := fun h => no ⟨y,y,e,yo,h,yo,.inl rfl⟩
  have wl : w ∉ H := fun h => no ⟨y,w,e,yo,h,wo,.inr ⟨yl,f⟩⟩
  have pay (i u) (o : Offer57 G H (univ.image g) (g l) i u) (ne : i ≠ w) : False := by
    have d : i ≠ y := by
      rintro rfl
      exact no ⟨i,u,e,o.2⟩
    obtain ⟨_,_,t,q⟩ := pair67 o e f yo wo yl wl d ne
    exact bad (paste67 ht dg tree sp a b t q)
  obtain ⟨i,j,u,v,o,m,d,_⟩ := big
  by_cases iw : i=w
  · exact pay _ _ m (iw ▸ d.symm)
  exact pay _ _ o iw
end LKS.Spider
```

### Path67.lean

```lean
import Seal67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
def ev67 (j : Fin 5) : Fin 9 := ⟨2*j.val,by omega⟩
def od67 (j : Fin 4) : Fin 9 := ⟨2*j.val+1,by omega⟩
def near67 (i : Fin 4) (j : Fin 5) := j=i.castSucc ∨ j=i.succ
def col67 (g : Fin 9 → Fin n) (i : Fin 4) := g (od67 i)
def row67 (g : Fin 9 → Fin n) (i : Fin 5) := g (ev67 i)
def base67 (g : Fin 9 → Fin n) := univ.image (row67 g)

omit [DecidableRel G.Adj] in
theorem shape67 (alt : Alt66 G H g) :
    (Function.Injective (row67 g)) ∧ Function.Injective (col67 g) ∧
    base67 g ⊆ H ∧ (∀ i, col67 g i ∉ H) ∧
    univ.image g = base67 g ∪ univ.image (col67 g) ∧
    ∀ i j, near67 i j → G.Adj (col67 g i) (row67 g j) := by
  obtain ⟨m1,m2,m3,m4,m5,m6,m7⟩ := parity62 alt.1 alt.2.1 alt.2.2.2.1 alt.2.2.2.2
  refine ⟨fun i j h => Fin.ext ?_,fun i j h => Fin.ext ?_,?_,?_,?_,?_⟩
  · have := congrArg Fin.val (alt.1.1 (show g (ev67 i) = g (ev67 j) from h))
    simp only [ev67] at this;omega
  · have := congrArg Fin.val (alt.1.1 (show g (od67 i) = g (od67 j) from h))
    simp only [od67] at this;omega
  · intro v t
    obtain ⟨i,_,rfl⟩ := mem_image.mp t
    exact anchor66 alt (by unfold Even66;fin_cases i <;> decide)
  · intro i
    fin_cases i
    · exact mem_compl.mp m1
    · exact mem_compl.mp m3
    · exact mem_compl.mp m5
    · exact mem_compl.mp m7
  · apply Subset.antisymm
    · intro v h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have : (∃ j, i=ev67 j) ∨ (∃ j, i=od67 j) := (by decide : ∀ t : Fin 9, (∃ j, t=ev67 j) ∨ (∃ j, t=od67 j)) i
      rcases this with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact mem_union_left _ (mem_image_of_mem (row67 g) (mem_univ j))
      exact mem_union_right _ (mem_image_of_mem (col67 g) (mem_univ j))
    exact union_subset (image_subset_iff.mpr fun i _ => mem_image_of_mem _ (mem_univ (ev67 i)))
      (image_subset_iff.mpr fun i _ => mem_image_of_mem _ (mem_univ (od67 i)))
  · intro i j m
    rcases m with rfl|rfl
    · exact (alt.1.2 (2*i.val) (by omega)).1.symm
    exact (alt.1.2 (2*i.val+1) (by omega)).1

omit [DecidableRel G.Adj] in
theorem path67 {a : Fin 5 → Fin n} {b : Fin 4 → Fin n}
    (ai : Function.Injective a) (bi : Function.Injective b)
    (ah : ∀ i, a i ∈ H) (bl : ∀ i, b i ∉ H)
    (e : ∀ i j, near67 i j → G.Adj (b i) (a j)) :
    ∃ f : Fin 9 → Fin n, IsPathSeq G f ∧ (∀ i, f (ev67 i)=a i) ∧
      univ.image f ⊆ univ.image a ∪ univ.image b := by
  let f : Fin 9 → Fin n := fun i => if h : i.val%2=0 then a ⟨i.val/2,by omega⟩
    else b ⟨i.val/2,by omega⟩
  have ea (i) : f (ev67 i) = a i := by simp [f,ev67]
  have eb (i) : f (od67 i) = b i := by
    unfold f od67
    rw [dif_neg (by simp)]
    exact congrArg b (Fin.ext (by simp;omega))
  have p : ∀ i, (∃ j, i=ev67 j) ∨ (∃ j, i=od67 j) := by decide
  refine ⟨f,⟨?_,?_⟩,ea,?_⟩
  · intro i j t
    rcases p i with ⟨k,rfl⟩|⟨k,rfl⟩ <;> rcases p j with ⟨m,rfl⟩|⟨m,rfl⟩ <;>
      simp only [ea,eb] at t
    · rw [ai t]
    · exact (bl m (t ▸ ah k)).elim
    · exact (bl k (t.symm ▸ ah m)).elim
    rw [bi t]
  · have step (i j : Fin 9) (h : i.val+1=j.val) : G.Adj (f i) (f j) := by
      rcases p i with ⟨k,rfl⟩|⟨k,rfl⟩ <;> rcases p j with ⟨m,rfl⟩|⟨m,rfl⟩ <;>
        simp only [ev67,od67] at h
      · omega
      · rw [ea,eb];exact (e _ _ (.inl (Fin.ext (by simp;omega)))).symm
      · rw [eb,ea];exact e _ _ (.inr (Fin.ext (by simp;omega)))
      omega
    exact fun _ _ => step _ _ rfl
  intro v h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  rcases p i with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [ea];exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  rw [eb];exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
end LKS.Spider
```

### Lock67.lean

```lean
import Path67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
variable {j q : Fin 5} {F : Finset (Fin n)}
def fixed67 (G : SimpleGraph (Fin n)) (g : Fin 9 → Fin n) (j : Fin 5)
    (B F : Finset (Fin n)) :=
  ∀ (p : Fin 5 → Fin 5) (b : Fin 4 → Fin n), Function.Injective p → p 0=0 → p j=j →
    Function.Injective b → (∀ i, b i ∈ univ.image (col67 g) ∪ F) →
    (∀ i t, near67 i t → G.Adj (b i) (row67 g (p t))) → B ⊆ univ.image b

theorem lock67 (ht : T.IsTree) (dg : ∀ i ∈ H, k ≤ G.degree i)
    (tree : Fork66 T p D E 0 (ev67 j)) (alt : Alt66 G H g)
    (big : Duo66 G H (univ.image g) (g 0) (g 0))
    (bad : ¬Nonempty (T.Copy G))
    (fl : F ⊆ Hᶜ) (cf : ∀ y ∈ F, zone62 G H y ⊆ base67 g)
    (bl : B ⊆ Hᶜ) (bz : ∀ y ∈ B, G.Adj (row67 g j) y ∧ ¬zone62 G H y ⊆ base67 g) :
    fixed67 G g j B F := by
  obtain ⟨ai,_,ah,cl,im,_⟩ := shape67 alt
  intro π b pi p0 pj bi sub edge
  have hr (i) := ah (mem_image_of_mem (row67 g) (mem_univ i))
  have low (i) : b i ∉ H := by
    rcases mem_union.mp (sub i) with h|h
    · obtain ⟨t,_,e⟩ := mem_image.mp h
      rw [←e];exact cl _
    exact mem_compl.mp (fl h)
  obtain ⟨f,sp,e,s⟩ := path67 (ai.comp pi) bi (fun i => hr (π i)) low edge
  have keep {w} (m : w ∈ univ.image f) : w ∈ base67 g ∨ w ∈ univ.image b := by
    rcases mem_union.mp (s m) with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact .inl (mem_image_of_mem _ (mem_univ (π i)))
    exact .inr h
  have back {w} (h : w ∈ H) (m : w ∈ univ.image f) : w ∈ base67 g := by
    apply (keep m).resolve_right
    intro t
    obtain ⟨i,_,rfl⟩ := mem_image.mp t
    exact low _ h
  have eq : f 0=g 0 := by
    have h := e 0
    simp only [Function.comp_apply,p0] at h
    exact h
  have save (i u) (o : Offer57 G H (univ.image g) (g 0) i u) :
      Offer57 G H (univ.image f) (f 0) i u := by
    have un : u ∉ base67 g := fun m => o.2.2.2.1 (im.symm ▸ mem_union_left _ m)
    rw [eq]
    refine ⟨o.1,?_,o.2.2.1,fun m => un (back o.2.2.1 m),o.2.2.2.2⟩
    intro m
    have : i ∈ F := by
      rcases keep m with t|t
      · exact (o.2.1 (by rw [im];exact mem_union_left _ t)).elim
      obtain ⟨r,_,w⟩ := mem_image.mp t
      have a := sub r
      rw [w] at a
      exact (mem_union.mp a).resolve_left fun v => o.2.1 (by rw [im];exact mem_union_right _ v)
    rcases o.2.2.2.2 with h|⟨_,h⟩
    · exact mem_compl.mp (fl this) (h.symm ▸ o.2.2.1)
    exact un (cf _ this (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,o.2.2.1⟩))
  intro y t
  by_contra yo
  obtain ⟨zy,ex⟩ := bz _ t
  obtain ⟨w,m,wo⟩ := not_subset.mp ex
  obtain ⟨yw,wh⟩ := mem_inter.mp m
  have yf : y ∉ univ.image f := fun h => mem_compl.mp (bl t) (ah ((keep h).resolve_right yo))
  have z : f (ev67 j) = row67 g j := by simpa only [Function.comp_apply,pj] using e j
  have live : Live66 G H (univ.image f) (f (ev67 j)) :=
    ⟨y,w,z.symm ▸ zy,yf,wh,fun h => wo (back wh h),.inr ⟨mem_compl.mp (bl t),
      (G.mem_neighborFinset _ _).mp yw⟩⟩
  obtain ⟨i,r,u,v,a,d,h,k⟩ := big
  exact bad (attach66 ht dg tree sp (eq.symm ▸ alt.2.1)
    (show f (ev67 4) ∈ H by rw [e];exact hr _) (share66 (duo66 (save i u a) (save r v d) h k) live))
end LKS.Spider
```

### Table67.lean

```lean
import Lock67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
variable {j q : Fin 5} {F : Finset (Fin n)}
set_option maxHeartbeats 8000000 in
theorem turning67 (j q : Fin 5) (hj : j ≠ 0) (ne : j ≠ q) (lo : q ≠ 0) (hi : q ≠ 4) :
    ∃ (a : Fin 5 → Fin 5) (b : Fin 4 → Fin 4) (k : Fin 4),
    (∀ x y, a x=a y → x=y) ∧ a 0=0 ∧ a j=j ∧ (q=k.castSucc ∨ q=k.succ) ∧ (∀ x y, b x=b y → x=y) ∧
    ∀ (i : Fin 4) t, (t=i.castSucc ∨ t=i.succ) →
      (b i=0 → a t=k.castSucc ∨ a t=k.succ) ∧
      (b i=1 → a t=q ∨ a t=j) ∧
      (b i=2 ∨ b i=3 → a t ≠ q) := by
  fin_cases j <;> fin_cases q
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 2 else if t=1 then 1 else if t=2 then 0 else 3),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 3 else if t=3 then 2 else 4),(fun t => if t=0 then 2 else if t=1 then 1 else if t=2 then 0 else 3),2,by decide⟩
  · contradiction
  · contradiction
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else 3),0,by decide⟩
  · contradiction
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 2 else if t=1 then 3 else if t=2 then 1 else 0),3,by decide⟩
  · contradiction
  · contradiction
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 2 else if t=2 then 1 else if t=3 then 3 else 4),(fun t => if t=0 then 2 else if t=1 then 0 else if t=2 then 1 else 3),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 2 else if t=1 then 0 else if t=2 then 1 else 3),1,by decide⟩
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 3 else if t=2 then 2 else if t=3 then 1 else 4),(fun t => if t=0 then 2 else if t=1 then 3 else if t=2 then 0 else 1),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 3 else if t=3 then 2 else 4),(fun t => if t=0 then 2 else if t=1 then 3 else if t=2 then 0 else 1),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 2 else if t=1 then 3 else if t=2 then 0 else 1),2,by decide⟩
  · contradiction

end LKS.Spider
```

### One67.lean

```lean
import Lock67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
variable {j q : Fin 5} {F : Finset (Fin n)}
omit [DecidableRel G.Adj] in
theorem lack67 (alt : Alt66 G H g) (fix : fixed67 G g j B F) (m : y ∈ F)
    (o : y ∉ univ.image g) (e : ∀ t, t ≠ q → G.Adj y (row67 g t))
    (d : Disjoint F B) (bi : i ∈ B) :
    ∃ k, col67 g k=i ∧ near67 k q := by
  classical
  obtain ⟨_,ci,_,_,_,ed⟩ := shape67 alt
  have old := fix id (col67 g) Function.injective_id rfl rfl ci
    (fun t => mem_union_left _ (mem_image_of_mem _ (mem_univ t))) ed
  obtain ⟨k,_,rfl⟩ := mem_image.mp (old bi)
  refine ⟨k,rfl,?_⟩
  by_contra no
  have yn (t) : y ≠ col67 g t := fun h => o (h.symm ▸ mem_image_of_mem _ (mem_univ (od67 t)))
  let b := fun t => if t=k then y else col67 g t
  have inj : Function.Injective b := by
    intro a r h
    unfold b at h
    split at h <;> split at h
    · exact ‹a=k›.trans ‹r=k›.symm
    · exact (yn _ h).elim
    · exact (yn _ h.symm).elim
    exact ci h
  have sub (a) : b a ∈ univ.image (col67 g) ∪ F := by
    unfold b;split
    · exact mem_union_right _ m
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have link (a t) (u : near67 a t) : G.Adj (b a) (row67 g t) := by
    unfold b;split
    · subst a;exact e t (fun h => no (h ▸ u))
    exact ed a t u
  obtain ⟨a,_,h⟩ := mem_image.mp (fix id b Function.injective_id rfl rfl inj sub link bi)
  unfold b at h
  split at h
  · exact disjoint_left.mp d m (h.symm ▸ bi)
  exact ‹a ≠ k› (ci h)

omit [DecidableRel G.Adj] in
theorem few67 (alt : Alt66 G H g) (c : 2 ≤ B.card)
    (l : ∀ i ∈ B, ∃ k, col67 g k=i ∧ near67 k q) :
    B.card=2 ∧ q ≠ 0 ∧ q ≠ 4 ∧
    ∀ u, (∀ i ∈ B, ∃ k, col67 g k=i ∧ near67 k u) → u=q := by
  obtain ⟨_,ci,_⟩ := shape67 alt
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp c
  obtain ⟨s,rfl,m⟩ := l a ha
  obtain ⟨t,rfl,h⟩ := l b hb
  have st : s ≠ t := fun u => ne (u ▸ rfl)
  have Lem : ∀ (s t : Fin 4) (q : Fin 5), s ≠ t → (q=s.castSucc ∨ q=s.succ) →
      (q=t.castSucc ∨ q=t.succ) → q ≠ 0 ∧ q ≠ 4 ∧
      (∀ v : Fin 4, (q=v.castSucc ∨ q=v.succ) → v=s ∨ v=t) ∧
      ∀ u : Fin 5, (u=s.castSucc ∨ u=s.succ) → (u=t.castSucc ∨ u=t.succ) → u=q := by decide
  obtain ⟨p,r,a,d⟩ := Lem s t q st m h
  refine ⟨le_antisymm ?_ c,p,r,?_⟩
  · have sub : B ⊆ {col67 g s,col67 g t} := by
      intro i mi
      obtain ⟨v,rfl,n⟩ := l _ mi
      rcases a v n with rfl|rfl <;> simp
    exact (card_le_card sub).trans (by simp [ne])
  intro u v
  obtain ⟨i,e,f⟩ := v _ ha
  obtain ⟨k,e',f'⟩ := v _ hb
  rw [ci e] at f
  rw [ci e'] at f'
  exact d u f f'
end LKS.Spider
```

### Two67.lean

```lean
import Table67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
variable {j q : Fin 5} {F : Finset (Fin n)}
omit [DecidableRel G.Adj] in
theorem two67 (alt : Alt66 G H g) (fix : fixed67 G g j B F) (hj : j ≠ 0)
    (qj : j ≠ q) (lo : q ≠ 0) (hi : q ≠ 4)
    (req : ∀ i, near67 i q → col67 g i ∈ B)
    (d : Disjoint F B) (c : 2 ≤ B.card)
    (my : y ∈ F) (mv : v ∈ F) (mw : w ∈ F)
    (oy : y ∉ univ.image g) (ov : v ∉ univ.image g)
    (ny : ¬ G.Adj y (row67 g q)) (nv : ¬ G.Adj v (row67 g q))
    (ey : ∀ t, t ≠ q → G.Adj y (row67 g t))
    (ev : ∀ t, t ≠ q → G.Adj v (row67 g t))
    (wc : G.Adj w (row67 g q)) (wz : G.Adj w (row67 g j)) (ne : y ≠ v) : False := by
  obtain ⟨a,b,k,ai,a0,aj,hk,bi,ok⟩ := turning67 j q hj qj lo hi
  obtain ⟨_,_,_,_,_,ed⟩ := shape67 alt
  let u := col67 g k
  have um : u ∈ univ.image (col67 g) := mem_image_of_mem _ (mem_univ k)
  have wz' := mem_image_of_mem g (mem_univ (od67 k))
  have yu : y ≠ u := fun e => oy (e.symm ▸ wz')
  have vu : v ≠ u := fun e => ov (e.symm ▸ wz')
  have yw : y ≠ w := fun e => ny (e.symm ▸ wc)
  have vw : v ≠ w := fun e => nv (e.symm ▸ wc)
  have uw : u ≠ w := fun e => disjoint_left.mp d (show u ∈ F by rw [e];exact mw) (req k hk)
  let a' (t : Fin 4) := if t=0 then u else if t=1 then w else if t=2 then y else v
  have inj : Function.Injective a' := by
    intro i t h
    fin_cases i <;> fin_cases t <;>
      simp [a',uw,uw.symm,yu,yu.symm,vu,vu.symm,yw,yw.symm,vw,vw.symm,ne,ne.symm] at h ⊢
  have sub (t) : a' t=u ∨ a' t ∈ F := by
    unfold a';split_ifs <;> simp [my,mv,mw]
  have link (i t) (m : near67 i t) : G.Adj (a' (b i)) (row67 g (a t)) := by
    obtain ⟨e,f,h⟩ := ok i t m
    have every : b i=0 ∨ b i=1 ∨ b i=2 ∨ b i=3 := by omega
    rcases every with r|r|r|r
    · rw [r];exact ed k _ (e r)
    · rw [r];rcases f r with he|he <;> rw [he]
      · exact wc
      exact wz
    · rw [r];exact ey _ (h (.inl r))
    rw [r];exact ev _ (h (.inr r))
  have s := fix a (a' ∘ b) ai a0 aj (inj.comp bi) (fun i => by
    rcases sub (b i) with m|m
    · exact mem_union_left _ (show a' (b i) ∈ _ by rw [m];exact um)
    exact mem_union_right _ m) link
  have small : B ⊆ {u} := by
    intro z m
    obtain ⟨i,_,rfl⟩ := mem_image.mp (s m)
    exact mem_singleton.mpr ((sub _).resolve_right fun f => disjoint_left.mp d f m)
  have := card_le_card small
  rw [card_singleton] at this
  omega
end LKS.Spider
```

### Omit67.lean

```lean
import One67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
variable {j q : Fin 5} {F : Finset (Fin n)}
theorem omit67 (alt : Alt66 G H g) (fix : fixed67 G g j B F) (c : 2 ≤ B.card)
    (d : Disjoint F B) (my : y ∈ F) (oy : y ∉ univ.image g)
    (sub : zone62 G H y ⊆ base67 g) (deg : 4 ≤ degIn G H y) :
    ∃ q, ¬G.Adj y (row67 g q) ∧ (∀ t, t ≠ q → G.Adj y (row67 g t)) ∧
    ∀ i ∈ B, ∃ k, col67 g k=i ∧ near67 k q := by
  classical
  obtain ⟨ai,_,_,_,_,_⟩ := shape67 alt
  have ex : ∃ q, ¬G.Adj y (row67 g q) := by
    by_contra! all
    exact (few67 alt c (fun _ => lack67 (q:=0) alt fix my oy (fun i _ => all i) d)).2.1 rfl
  obtain ⟨q,no⟩ := ex
  have mem (i) : row67 g i ∈ base67 g := mem_image_of_mem (row67 g) (mem_univ i)
  have eq : zone62 G H y=(base67 g).erase (row67 g q) := by
    apply eq_of_subset_of_card_le
    · intro i m
      exact mem_erase.mpr ⟨fun e => no ((G.mem_neighborFinset _ _).mp
        (mem_inter.mp (e ▸ m : row67 g q ∈ zone62 G H y)).1),sub m⟩
    rw [card_erase_of_mem (mem q)]
    unfold base67
    rw [card_image_of_injective _ ai,card_univ,Fintype.card_fin]
    exact deg
  have h (t) (n : t ≠ q) : G.Adj y (row67 g t) := by
    have m : row67 g t ∈ zone62 G H y := eq.symm ▸ mem_erase.mpr ⟨ai.ne n,mem t⟩
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
  exact ⟨q,no,h,fun _ => lack67 alt fix my oy h d⟩

theorem req67 (c : 2 ≤ B.card)
    (l : ∀ i ∈ B, ∃ k, col67 g k=i ∧ near67 k q) :
    ∀ k, near67 k q → col67 g k ∈ B := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp c
  obtain ⟨s,rfl,m⟩ := l a ha
  obtain ⟨t,rfl,h⟩ := l b hb
  have st : s ≠ t := fun u => ne (u ▸ rfl)
  intro k e
  have : k=s ∨ k=t := by
    exact (by decide : ∀ (s t k : Fin 4) (q : Fin 5), s ≠ t → (q=s.castSucc ∨ q=s.succ) → (q=t.castSucc ∨ q=t.succ) → (q=k.castSucc ∨ q=k.succ) → k=s ∨ k=t) s t k q st m h e
  rcases this with rfl|rfl <;> assumption
end LKS.Spider
```

### All67.lean

```lean
import Omit67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
variable {j q : Fin 5} {F : Finset (Fin n)}
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 6000
theorem all27_67 (j q r : Fin 5)
    (val : j ≠ 0 ∧ q ≠ 0 ∧ q ≠ 4 ∧ j ≠ q ∧ r.val ≠ q.val ∧ r.val+1 ≠ q.val) :
    ∃ (a : Fin 5 → Fin 5) (b : Fin 4 → Fin 6) (k : Fin 4),
    (∀ s t, a s=a t → s=t) ∧ a 0=0 ∧ a j=j ∧ (∀ s t, b s=b t → s=t) ∧
    (q=k.castSucc ∨ q=k.succ) ∧ (∀ s, (b s).val ≠ k.val) ∧
    (∀ i, b i=5 → r=4) ∧
    ∀ (i : Fin 4) (t : Fin 5), (t=i.castSucc ∨ t=i.succ) →
      (b i=4 → a t ≠ q) ∧ (b i=5 → a t=q ∨ a t=j) ∧
      ∀ m : Fin 4, (b i).val=m.val →
       (a t=m.castSucc ∨ a t=m.succ) ∨
       ((q=m.castSucc ∨ q=m.succ) ∧ a t=j) ∨
       (r.val=m.val ∧ (a t=q ∨ a t=j)) := by
  fin_cases j <;> fin_cases q <;> fin_cases r
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 4 else if t=1 then 0 else if t=2 then 2 else 3),1,by decide⟩
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 3 else 4),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 5 else if t=2 then 2 else 3),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 4 else 3),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 4 else 3),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 4 else if t=2 then 1 else 3),2,by decide⟩
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 4 else 3),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 4 else 3),2,by decide⟩
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 2 else if t=2 then 4 else 3),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 3 else if t=2 then 2 else 4),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 5 else if t=2 then 2 else 3),1,by decide⟩
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 4 else if t=1 then 1 else if t=2 then 0 else 3),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 4 else if t=2 then 1 else 3),2,by decide⟩
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 5 else 3),2,by decide⟩
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 2 else if t=2 then 4 else 3),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 4 else if t=3 then 3 else 2),(fun t => if t=0 then 0 else if t=1 then 3 else if t=2 then 4 else 2),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 2 else if t=2 then 1 else if t=3 then 3 else 4),(fun t => if t=0 then 4 else if t=1 then 1 else if t=2 then 5 else 3),0,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 4 else if t=1 then 0 else if t=2 then 1 else 3),2,by decide⟩
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 3 else 4),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 5 else 3),2,by decide⟩
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 2 else if t=2 then 4 else 3),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 3 else if t=3 then 2 else 4),(fun t => if t=0 then 0 else if t=1 then 3 else if t=2 then 2 else 4),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 3 else if t=2 then 2 else if t=3 then 1 else 4),(fun t => if t=0 then 4 else if t=1 then 2 else if t=2 then 1 else 5),0,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 4 else if t=1 then 0 else if t=2 then 2 else 3),1,by decide⟩
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 3 else 4),2,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 3 else if t=3 then 2 else 4),(fun t => if t=0 then 0 else if t=1 then 4 else if t=2 then 2 else 5),1,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 4 else if t=1 then 1 else if t=2 then 2 else 0),3,by decide⟩
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 4 else if t=2 then 1 else 2),3,by decide⟩
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact ⟨(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else if t=3 then 3 else 4),(fun t => if t=0 then 0 else if t=1 then 1 else if t=2 then 2 else 5),3,by decide⟩
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
  · exact absurd val (by decide)
end LKS.Spider
```

### Last67.lean

```lean
import All67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
variable {j q : Fin 5} {F : Finset (Fin n)}
omit [DecidableRel G.Adj] in
theorem last67 (alt : Alt66 G H g) (fix : fixed67 G g j B F) (hj : j ≠ 0)
    (qj : j ≠ q) (lo : q ≠ 0) (hi : q ≠ 4)
    (req : ∀ i, near67 i q → col67 g i ∈ B)
    (bz : ∀ t ∈ B, G.Adj t (row67 g j))
    (d : Disjoint F B) (my : y ∈ F) (mw : w ∈ F)
    (oy : y ∉ univ.image g) (ny : ¬ G.Adj y (row67 g q))
    (ey : ∀ t, t ≠ q → G.Adj y (row67 g t))
    (wc : G.Adj w (row67 g q)) (wz : G.Adj w (row67 g j)) : False := by
  obtain ⟨_,ci,_,_,_,ed⟩ := shape67 alt
  obtain ⟨r,hr⟩ : ∃ r : Fin 5, ∀ i : Fin 4, r.val=i.val ↔ col67 g i=w := by
    by_cases a : ∃ i, col67 g i=w
    · obtain ⟨i,rfl⟩ := a
      exact ⟨i.castSucc,fun t => ⟨fun h => congrArg _ (Fin.ext h).symm,fun h =>
        congrArg Fin.val (ci h).symm⟩⟩
    exact ⟨4,fun i => ⟨fun h => by omega,fun h => (a ⟨i,h⟩).elim⟩⟩
  have away (i) (m : near67 i q) : r.val ≠ i.val := fun h =>
    disjoint_left.mp d mw ((hr i).mp h ▸ req i m)
  have rr : r.val ≠ q.val ∧ r.val+1 ≠ q.val := by
    constructor
    · intro e
      exact away ⟨r.val,by omega⟩ (.inl (Fin.ext (by simp;omega))) rfl
    intro e
    exact away ⟨r.val,by omega⟩ (.inr (Fin.ext (by simp;omega))) rfl
  obtain ⟨a,b,k,ai,a0,aj,bi,kk,miss,nw,ok⟩ := all27_67 j q r ⟨hj,lo,hi,qj,rr⟩
  let f (t : Fin 6) := if h : t.val < 4 then col67 g ⟨t.val,h⟩ else if t=4 then y else w
  have old (i : Fin 4) : col67 g i ≠ y := fun e => oy (e ▸ mem_image_of_mem g (mem_univ (od67 i)))
  have ew : y ≠ w := fun e => ny (e.symm ▸ wc)
  have none (i) (h : b i=5) (s) : col67 g s ≠ w := by
    intro t
    have := (hr s).mpr t
    have := nw i h
    omega
  have typ (i) : (∃ s : Fin 4, (b i).val=s.val ∧ f (b i)=col67 g s) ∨
      (b i=4 ∧ f (b i)=y) ∨ (b i=5 ∧ f (b i)=w) := by
    by_cases h : (b i).val < 4
    · exact .inl ⟨⟨_,h⟩,rfl,dif_pos h⟩
    rcases (by omega : b i=4 ∨ b i=5) with a|a
    · exact .inr (.inl ⟨a,by rw [a];rfl⟩)
    exact .inr (.inr ⟨a,by rw [a];rfl⟩)
  have inj : Function.Injective (f ∘ b) := by
    intro s t e
    simp only [Function.comp_apply] at e
    rcases typ s with ⟨i,m,h⟩|⟨m,h⟩|⟨m,h⟩ <;>
      rcases typ t with ⟨u,o,p⟩|⟨o,p⟩|⟨o,p⟩ <;> rw [h,p] at e
    · have := ci e;apply bi;omega
    · exact (old _ e).elim
    · exact (none t o _ e).elim
    · exact (old _ e.symm).elim
    · exact bi _ _ (m.trans o.symm)
    · exact (ew e).elim
    · exact (none s m _ e.symm).elim
    · exact (ew e.symm).elim
    exact bi _ _ (m.trans o.symm)
  have sub (i) : f (b i) ∈ univ.image (col67 g) ∪ F := by
    rcases typ i with ⟨s,_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> rw [h]
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · exact mem_union_right _ my
    exact mem_union_right _ mw
  have link (i t) (m : near67 i t) : G.Adj (f (b i)) (row67 g (a t)) := by
    obtain ⟨l,u,o⟩ := ok i t m
    rcases typ i with ⟨s,e,h⟩|⟨e,h⟩|⟨e,h⟩ <;> rw [h]
    · rcases o s e with v|⟨v,tj⟩|⟨v,tj⟩
      · exact ed _ _ v
      · rw [tj];exact bz _ (req s v)
      rw [(hr s).mp v];rcases tj with f|f <;> rw [f] <;> assumption
    · exact ey _ (l e)
    rcases u e with t|t <;> rw [t] <;> assumption
  obtain ⟨i,_,e⟩ := mem_image.mp (fix a (f ∘ b) ai a0 aj inj sub link (req k kk))
  simp only [Function.comp_apply] at e
  rcases typ i with ⟨s,m,h⟩|⟨_,h⟩|⟨_,h⟩ <;> rw [h] at e
  · exact miss i (m.trans (congrArg Fin.val (ci e)))
  · exact old _ e.symm
  exact disjoint_left.mp d mw (e.symm ▸ req k kk)
end LKS.Spider
```

### Mass67.lean

```lean
import Two67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
variable {j q : Fin 5} {F : Finset (Fin n)}
open LKS.Closed
omit [DecidableRel T.Adj] in
theorem frame67 (mi : IsMinimal T G) (eq : H=high G k) (alt : Alt66 G H g)
    (fl : F ⊆ Hᶜ) (cf : ∀ y ∈ F, zone62 G H y ⊆ base67 g)
    (cz : zone62 G H (row67 g j) ⊆ base67 g) :
    F.card + (2*H.card-n) ≤ 8 ∧ (8 ≤ F.card →
    ∀ i, ∃ w ∈ F, G.Adj w (row67 g i)) := by
  subst H
  obtain ⟨ai,_,ah,_,_,_⟩ := shape67 alt
  have size : (base67 g).card=5 := by unfold base67;rw [card_image_of_injective _ ai];simp
  have mem (i) : row67 g i ∈ base67 g := mem_image_of_mem _ (mem_univ i)
  let A := insert (row67 g j) F
  have proper : A ≠ univ := by
    intro all
    have u (t) : t=j := by
      have e : row67 g t ∈ A := all.symm ▸ mem_univ _
      exact ai ((mem_insert.mp e).resolve_right fun m => mem_compl.mp (fl m) (ah (mem t)))
    exact (by decide : (0:Fin 5) ≠ 1) ((u 0).trans (u 1).symm)
  have sm : highNeighbors G k F ⊆ base67 g := by
    intro u h
    obtain ⟨uh,y,m,e⟩ := mem_filter.mp h
    exact cf y m (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,uh⟩)
  have sub : highClosure G k A ⊆ base67 g := by
    intro v m
    rcases mem_union.mp m with h|h
    · obtain ⟨a,b⟩ := mem_inter.mp h
      rcases mem_insert.mp a with rfl|t
      · exact mem _
      exact (mem_compl.mp (fl t) b).elim
    obtain ⟨vh,y,r,s⟩ := mem_filter.mp h
    rcases mem_insert.mp r with rfl|t
    · exact cz (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr s,vh⟩)
    exact sm (mem_filter.mpr ⟨vh,_,t,s⟩)
  have a := deletion_bound mi A (insert_nonempty _ _) proper
  have b := card_le_card sub
  have ms := mi.1.2.1
  have ac : A.card=F.card+1 := card_insert_of_notMem fun h => mem_compl.mp (fl h) (ah (mem j))
  refine ⟨by omega,?_⟩
  intro e i
  have d := low_expansion_with_slack mi F (card_pos.mp (by omega)) fl
  have w := eq_of_subset_of_card_le sm (by omega)
  exact (mem_filter.mp (w.symm ▸ mem i : row67 g i ∈ highNeighbors G k F)).2
end LKS.Spider
```

### Bill67.lean

```lean
import Mass67
import Last67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
variable {j q : Fin 5} {F : Finset (Fin n)}
def price67 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (z : Fin n) :=
  6 ≤ degIn G (thin57 G H 4) z ∧ 6 ≤ degIn G (thin57 G H 3) z

omit [DecidableRel T.Adj] in
theorem bill67 (mi : IsMinimal T G) (eq : H=high G k) (alt : Alt66 G H g)
    (hj : j ≠ 0) (no : ¬ Live66 G H (univ.image g) (row67 g j))
    (dg : 14 ≤ G.degree (row67 g j))
    (lock : ∀ F B : Finset (Fin n), F ⊆ Hᶜ → (∀ y ∈ F, zone62 G H y ⊆ base67 g) →
      B ⊆ Hᶜ → (∀ y ∈ B, G.Adj (row67 g j) y ∧ ¬zone62 G H y ⊆ base67 g) → fixed67 G g j B F) :
    price67 G H (row67 g j) ∧ 2*H.card ≤ n+2 ∧
    6+(2*H.card-n) ≤ degIn G H (row67 g j)+4 ∧
    ∃ B ⊆ univ.image (col67 g), 6+(2*H.card-n) ≤ degIn G H (row67 g j)+B.card ∧
      ∀ y ∈ B, G.Adj (row67 g j) y ∧ ¬zone62 G H y ⊆ base67 g := by
  classical
  let z := row67 g j
  let P := univ.image g
  let R := G.neighborFinset z ∩ Hᶜ
  let F := R.filter fun y => zone62 G H y ⊆ base67 g
  let B := R \ F
  have fr : F ⊆ R := filter_subset _ _
  have fl : F ⊆ Hᶜ := fr.trans inter_subset_right
  have cf (y) (m : y ∈ F) := (mem_filter.mp m).2
  have bz (y) (m : y ∈ B) : G.Adj z y ∧ ¬zone62 G H y ⊆ base67 g := by
    obtain ⟨h,t⟩ := mem_sdiff.mp m
    exact ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp h).1,fun e => t (mem_filter.mpr ⟨h,e⟩)⟩
  have fix := lock F B fl cf (sdiff_subset.trans inter_subset_right) bz
  have dis : Disjoint F B := disjoint_left.mpr fun _ m h => (mem_sdiff.mp h).2 m
  obtain ⟨_,ci,ah,cl,im,ed⟩ := shape67 alt
  have sub (x) (m : x ∈ P) (xh : x ∈ H) : x ∈ base67 g := by
    apply (mem_union.mp (im ▸ m : x ∈ base67 g ∪ univ.image (col67 g))).resolve_right
    intro q
    obtain ⟨t,_,rfl⟩ := mem_image.mp q
    exact cl t xh
  have cz : zone62 G H z ⊆ base67 g := by
    intro u h
    obtain ⟨m,t⟩ := mem_inter.mp h
    exact sub u (Classical.byContradiction fun o =>
      no ⟨u,u,(G.mem_neighborFinset _ _).mp m,o,t,o,.inl rfl⟩) t
  obtain ⟨small,cover⟩ := frame67 mi eq alt fl cf (j:=j) cz
  have mem : z ∈ P := mem_image_of_mem _ (mem_univ (ev67 j))
  obtain ⟨dh,dl,free,all⟩ := wall66 alt (ah (mem_image_of_mem _ (mem_univ j))) mem dg no
  have old := fix id (col67 g) Function.injective_id rfl rfl ci
    (fun t => mem_union_left _ (mem_image_of_mem _ (mem_univ t))) ed
  have bc := card_le_card old
  rw [card_image_of_injective _ ci,card_univ,Fintype.card_fin] at bc
  have mass : B.card+F.card=degIn G Hᶜ z := card_sdiff_add_card_eq_card fr
  have split := Nine.splitDegree G H z
  unfold z at split mass
  have c : 2 ≤ B.card := by omega
  refine ⟨?_,by omega,by omega,B,old,by omega,bz⟩
  let Y := G.neighborFinset z ∩ Pᶜ
  have yf (y) (m : y ∈ Y) : y ∈ F := by
    obtain ⟨e,o⟩ := mem_inter.mp m
    obtain ⟨l,h⟩ := all y (mem_compl.mp o) ((G.mem_neighborFinset _ _).mp e)
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨e,l⟩,fun _ a =>
      sub _ (mem_inter.mp (h a)).1 (mem_inter.mp (h a)).2⟩
  have out (y) (m : y ∈ Y) : y ∉ univ.image g := mem_compl.mp (mem_inter.mp m).2
  have adj (y) (m : y ∈ F) : G.Adj y (row67 g j) :=
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp (fr m)).1).symm
  have t3 (y) (m : y ∈ Y) : degIn G H y ≤ 3 := by
    by_contra! h
    obtain ⟨q,ny,ay,l⟩ := omit67 alt fix c dis (yf y m) (out y m) (cf _ (yf y m)) h
    obtain ⟨two,lo,hi,_⟩ := few67 alt c l
    obtain ⟨w,mw,wc⟩ := cover (by omega) q
    exact last67 (q:=q) alt fix hj (fun e => ny (e ▸ adj y (yf y m))) lo hi (req67 c l)
      (fun t a => (bz t a).1.symm) dis (yf y m) mw (out y m) ny ay wc (adj w mw)
  have yy : 6 ≤ Y.card := free
  refine ⟨yy.trans (card_le_card ?_),yy.trans (card_le_card ?_)⟩
  · intro y m
    exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_filter.mpr ⟨fl (yf y m),(t3 y m).trans (by decide)⟩⟩
  intro y m
  exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_filter.mpr ⟨fl (yf y m),t3 y m⟩⟩
end LKS.Spider
```

### Sum67.lean

```lean
import Bill67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
variable {j q : Fin 5} {F : Finset (Fin n)}
theorem scale67 (sub : X ⊆ H) (cost : ∀ x ∈ X, price67 G H x) :
    2*(∑ y ∈ Hᶜ, capCost62 G H y)+12*X.card ≤ 12*Hᶜ.card ∧
    (∑ y ∈ Hᶜ, capCost62 G (H \ X) y)+6*X.card ≤ ∑ y ∈ Hᶜ, capCost62 G H y := by
  let d (i y) := if degIn G H y ≤ i then degIn G X y else 0
  have line (i m : ℕ) (a : ∀ x ∈ X, m ≤ degIn G (thin57 G H i) x) :
      m*X.card ≤ ∑ y ∈ Hᶜ,d i y := by
    have p := sum_le_sum a
    rw [sum_const,smul_eq_mul,mul_comm,sum_degIn_comm] at p
    unfold d
    rw [← sum_filter]
    exact p
  have l := line 4 6 (fun x h => (cost _ h).1)
  have r := line 3 6 (fun x h => (cost _ h).2)
  have a : (∑ y ∈ Hᶜ, (2*capCost62 G H y+d 4 y+d 3 y)) ≤ ∑ _y ∈ Hᶜ,12 := by
    apply sum_le_sum
    intro y _
    have := degIn_mono G sub y
    unfold d capCost62
    split_ifs <;> omega
  have b : (∑ y ∈ Hᶜ, (capCost62 G (H \ X) y + d 4 y)) ≤ ∑ y ∈ Hᶜ, capCost62 G H y := by
    apply sum_le_sum
    intro y _
    have := degIn_sdiff_add G sub y
    unfold d capCost62
    split <;> omega
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at a
  rw [sum_add_distrib] at b
  constructor <;> omega

theorem total67 (hn : 1 ≤ n) (ht : T.IsTree)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card)
    (bad : ¬Nonempty (T.Copy G)) (sub : X ⊆ H) (cost : ∀ x ∈ X, price67 G H x) :
    5*H.card+6*X.card ≤ 6*Hᶜ.card ∧
    6*X.card+6*(2*H.card-n) ≤ H.card ∧
    5*(H \ X).card+6*X.card ≤ (∑ y ∈ Hᶜ, capCost62 G H y) +
      ∑ x ∈ X, degIn G (H \ X) x := by
  obtain ⟨a,b⟩ := scale67 sub cost
  have := lossLower62 hn ht eq med part seven bal many bad
  have := relative64 hn ht eq med part seven bal many bad sub
  have q := card_add_card_compl H
  rw [Fintype.card_fin] at q
  refine ⟨by omega,by omega,by omega⟩
end LKS.Spider
```

### Door67.lean

```lean
import Sum67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
variable {j q : Fin 5} {F : Finset (Fin n)}
theorem door67 (mi : IsMinimal T G) (eq : H=high G k)
    (ht : T.IsTree) (tree : Fork66 T p D E 0 (ev67 j)) (hj : j ≠ 0)
    (alt : Alt66 G H g) (big : Duo66 G H (univ.image g) (g 0) (g 0))
    (size : 14=k) :
    price67 G H (row67 g j) ∧ 2*H.card ≤ n+2 ∧
      6+(2*H.card-n) ≤ degIn G H (row67 g j)+4 ∧
      ∃ B ⊆ univ.image (col67 g), 6+(2*H.card-n) ≤ degIn G H (row67 g j)+B.card ∧
        ∀ y ∈ B, G.Adj (row67 g j) y ∧ ¬zone62 G H y ⊆ base67 g := by
  have dg (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
  have bad := mi.1.2.2
  have no : ¬ Live66 G H (univ.image g) (row67 g j) := fun v => bad (split66 ht dg tree alt big v)
  have m := (shape67 alt).2.2.1 (mem_image_of_mem (row67 g) (mem_univ j))
  exact bill67 mi eq alt hj no (size.symm ▸ dg _ m) (fun _ _ => lock67 ht dg tree alt big bad)

theorem force67 (mi : IsMinimal T G) (eq : H=high G k)
    (ht : T.IsTree) (tree : Fork66 T p D E 0 (ev67 j)) (hj : j ≠ 0)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card) :
    ∃ z ∈ H, price67 G H z ∧ 2*H.card ≤ n+2 ∧ 2 ≤ degIn G H z := by
  have o := card_add_card_compl U
  rw [Fintype.card_fin] at o
  obtain ⟨g,a,b⟩ := extract66 mi.1.1 ht eq (eq.symm ▸ mi.1.2.1) part seven bal many mi.1.2.2
  obtain ⟨h,d,f,_⟩ := door67 mi eq ht tree hj a b (by omega)
  exact ⟨_,(shape67 a).2.2.1 (mem_image_of_mem (row67 g) (mem_univ j)),h,d,by omega⟩

theorem minimal67 (hn : 1 ≤ n) (med : n ≤ 2*(high G k).card)
    (bad : ¬Nonempty (T.Copy G)) (ht : T.IsTree) (tree : Fork66 T p D E 0 (ev67 j)) (hj : j ≠ 0)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (seven : U.card=7) (bal : Uᶜ.card=8)
    (many : 4 ≤ (univ.filter fun i => T.degree i = 1).card) :
    ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (_d : DecidableRel J.Adj),
      m ≤ n ∧ IsMinimal T J ∧ ∃ z ∈ high J k, price67 J (high J k) z ∧
        2*(high J k).card ≤ m+2 ∧ 2 ≤ degIn J (high J k) z := by
  obtain ⟨m,J,d,s,t⟩ := exists_minimal (T:=T) (G:=G) ⟨hn,med,bad⟩
  exact ⟨m,J,d,s,t,force67 t rfl ht tree hj part seven bal many⟩
end LKS.Spider
```

### Keep67.lean

```lean
import Sum67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
variable {j q : Fin 5} {F : Finset (Fin n)}
theorem keep67 {h : Fin 5} (ht : T.IsTree) (dg : ∀ i ∈ H, k ≤ G.degree i)
    (tree : Fork66 T p D E (ev67 h) (ev67 j)) (alt : Alt66 G H g)
    (big : Duo66 G H (univ.image g) (g 0) (g 0))
    (bad : ¬Nonempty (T.Copy G))
    (fl : F ⊆ Hᶜ) (cf : ∀ y ∈ F, zone62 G H y ⊆ base67 g) :
    ∀ (π : Fin 5 → Fin 5) (b : Fin 4 → Fin n), Function.Injective π → π h=0 → π j=j →
    Function.Injective b → (∀ i, b i ∈ univ.image (col67 g) ∪ F) →
    (∀ i t, near67 i t → G.Adj (b i) (row67 g (π t))) →
    ∀ y, G.Adj (row67 g j) y → y ∉ base67 g → y ∉ univ.image b →
      y ∉ H ∧ zone62 G H y ⊆ base67 g := by
  obtain ⟨ai,_,ah,cl,im,_⟩ := shape67 alt
  intro π b pi p0 pj bi sub edge
  have hr (i) := ah (mem_image_of_mem (row67 g) (mem_univ i))
  have low (i) : b i ∉ H := by
    rcases mem_union.mp (sub i) with h|h
    · obtain ⟨t,_,e⟩ := mem_image.mp h
      rw [←e];exact cl _
    exact mem_compl.mp (fl h)
  obtain ⟨f,sp,e,s⟩ := path67 (ai.comp pi) bi (fun i => hr (π i)) low edge
  have keep {w} (m : w ∈ univ.image f) : w ∈ base67 g ∨ w ∈ univ.image b := by
    rcases mem_union.mp (s m) with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact .inl (mem_image_of_mem _ (mem_univ (π i)))
    exact .inr h
  have back {w} (h : w ∈ H) (m : w ∈ univ.image f) : w ∈ base67 g := by
    apply (keep m).resolve_right
    intro t
    obtain ⟨i,_,rfl⟩ := mem_image.mp t
    exact low _ h
  have eq : f (ev67 h)=g 0 := by
    have h := e h
    simp only [Function.comp_apply,p0] at h
    exact h
  have save (i u) (o : Offer57 G H (univ.image g) (g 0) i u) :
      Offer57 G H (univ.image f) (f (ev67 h)) i u := by
    have un : u ∉ base67 g := fun m => o.2.2.2.1 (im.symm ▸ mem_union_left _ m)
    rw [eq]
    refine ⟨o.1,?_,o.2.2.1,fun m => un (back o.2.2.1 m),o.2.2.2.2⟩
    intro m
    have : i ∈ F := by
      rcases keep m with t|t
      · exact (o.2.1 (by rw [im];exact mem_union_left _ t)).elim
      obtain ⟨r,_,w⟩ := mem_image.mp t
      have a := sub r
      rw [w] at a
      exact (mem_union.mp a).resolve_left fun v => o.2.1 (by rw [im];exact mem_union_right _ v)
    rcases o.2.2.2.2 with h|⟨_,h⟩
    · exact mem_compl.mp (fl this) (h.symm ▸ o.2.2.1)
    exact un (cf _ this (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,o.2.2.1⟩))
  intro y zy outside yo
  have yf : y ∉ univ.image f := fun t => outside ((keep t).resolve_right yo)
  have z : f (ev67 j) = row67 g j := by simpa only [Function.comp_apply,pj] using e j
  have no : ¬ Live66 G H (univ.image f) (f (ev67 j)) := by
    intro live
    obtain ⟨i,r,u,v,a,d,h,k⟩ := big
    exact bad (attach66 ht dg tree sp (show f (ev67 0) ∈ H by rw [e];exact hr _)
      (show f (ev67 4) ∈ H by rw [e];exact hr _) (share66 (duo66 (save i u a) (save r v d) h k) live))
  have yl : y ∉ H := fun t => no ⟨y,y,z.symm ▸ zy,yf,t,yf,.inl rfl⟩
  refine ⟨yl,fun w m => ?_⟩
  obtain ⟨yw,wh⟩ := mem_inter.mp m
  exact back wh (Classical.byContradiction fun wo =>
    no ⟨y,w,z.symm ▸ zy,yf,wh,wo,.inr ⟨yl,(G.mem_neighborFinset _ _).mp yw⟩⟩)
end LKS.Spider
```

### Inner67.lean

```lean
import Keep67
open SimpleGraph Finset LKS_H2
open LKS.Minimal
namespace LKS.Spider
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {H S X Y B C : Finset (Fin n)} {x y z a b c d : Fin n}
variable {U D E : Finset (Fin (k+1))} {p : Fin (8+1) → Fin (k+1)}
variable {u v w i j r : Fin n} {g : Fin (8+1) → Fin n}


variable {l r : Fin 9}
variable {j q : Fin 5} {F : Finset (Fin n)}
theorem inner67 (mi : IsMinimal T G) (eq : H=high G k) (size : 14=k)
    (ht : T.IsTree) (tree : Fork66 T p D E 2 (ev67 j)) (jj : j=2 ∨ j=3)
    (alt : Alt66 G H g) (big : Duo66 G H (univ.image g) (g 0) (g 0))
    (yl : y ∉ H) (vl : v ∉ H) (yo : y ∉ univ.image g) (vo : v ∉ univ.image g)
    (ey : zone62 G H y = base67 g) (ev : zone62 G H v = base67 g) (ne : y ≠ v) :
    False := by
  classical
  obtain ⟨_,ci,ah,_,_,ed⟩ := shape67 alt
  have dg (i) (h : i ∈ H) : k ≤ G.degree i := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
  let F : Finset (Fin n) := {y,v}
  have fl : F ⊆ Hᶜ := by
    intro t m
    simp only [F,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact mem_compl.mpr yl
    exact mem_compl.mpr vl
  have cf (w) (m : w ∈ F) : zone62 G H w=base67 g := by
    simp only [F,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl <;> assumption
  let π : Fin 5 → Fin 5 := fun i => if i=0 then 1 else if i=1 then 0 else i
  have pi : Function.Injective π := by unfold Function.Injective π;decide
  have pj : π j=j := by rcases jj with rfl|rfl <;> rfl
  have stay : ∀ (i : Fin 4) (t : Fin 5), i ≠ 1 → (t=i.castSucc ∨ t=i.succ) →
      π t=i.castSucc ∨ π t=i.succ := by unfold π;decide
  have cover (w) (m : w ∈ F) (i) : G.Adj w (row67 g i) := by
    have h : row67 g i ∈ zone62 G H w := by rw [cf w m];exact mem_image_of_mem _ (mem_univ _)
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
  have yes : y ∈ F := by simp [F]
  have ves : v ∈ F := by simp [F]
  let z := row67 g j
  have all (w) (a : G.Adj z w) (o : w ∉ base67 g) :
      w ∉ H ∧ zone62 G H w ⊆ base67 g := by
    by_cases m : w ∈ F
    · exact ⟨mem_compl.mp (fl m),(cf w m).subset⟩
    obtain ⟨r,hr⟩ : ∃ r, ∀ t, col67 g t=w → t=r := by
      by_cases e : ∃ i, col67 g i=w
      · obtain ⟨r,rfl⟩ := e
        exact ⟨r,fun _ e => ci e⟩
      exact ⟨0,fun t h => (e ⟨t,h⟩).elim⟩
    let b := fun t => if t=1 then y else if t=r then v else col67 g t
    have cy (i) : col67 g i ≠ y := fun e => yo (e ▸ mem_image_of_mem g (mem_univ (od67 i)))
    have cv (i) : col67 g i ≠ v := fun e => vo (e ▸ mem_image_of_mem g (mem_univ (od67 i)))
    have bi : Function.Injective b := by
      intro i t h
      unfold b at h
      split_ifs at h <;> first | exact ci h | grind
    have bs (i) : b i ∈ univ.image (col67 g) ∪ F := by
      unfold b;split_ifs
      · exact mem_union_right _ yes
      · exact mem_union_right _ ves
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    have link (i t) (u : near67 i t) : G.Adj (b i) (row67 g (π t)) := by
      unfold b;split_ifs
      · exact cover y yes _
      · exact cover v ves _
      exact ed _ _ (stay _ _ (by assumption) u)
    apply keep67 (h:=1) ht dg tree alt big mi.1.2.2 fl (fun i h => (cf i h).subset)
      π b pi rfl pj bi bs link w a o
    intro s
    obtain ⟨i,_,h⟩ := mem_image.mp s
    unfold b at h
    split_ifs at h
    · exact m (h ▸ yes)
    · exact m (h ▸ ves)
    exact ‹i ≠ r› (hr _ h)
  have cz : zone62 G H z ⊆ base67 g := by
    intro w m
    obtain ⟨s,t⟩ := mem_inter.mp m
    exact Classical.byContradiction fun o => (all w ((G.mem_neighborFinset _ _).mp s) o).1 t
  have f (w) (m : w ∈ G.neighborFinset z ∩ Hᶜ) : zone62 G H w ⊆ base67 g :=
    (all w ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
      (fun t => mem_compl.mp (mem_inter.mp m).2 (ah t))).2
  have small := (frame67 mi eq alt inter_subset_right f (j:=j) cz).1
  have h : 14 ≤ G.degree z := size.symm ▸ dg z (ah (mem_image_of_mem _ (mem_univ j)))
  have limit : degIn G H z ≤ 5 := (card_le_card cz).trans (card_image_le.trans (by simp))
  change degIn G Hᶜ z + _ ≤ 8 at small
  have := Nine.splitDegree G H z
  omega
end LKS.Spider
```

### Audit67.lean

```lean
import Inner67
import Door67
#print axioms LKS.Spider.paste67
#print axioms LKS.Spider.pair67
#print axioms LKS.Spider.seal67
#print axioms LKS.Spider.shape67
#print axioms LKS.Spider.path67
#print axioms LKS.Spider.lock67
#print axioms LKS.Spider.turning67
#print axioms LKS.Spider.lack67
#print axioms LKS.Spider.few67
#print axioms LKS.Spider.two67
#print axioms LKS.Spider.omit67
#print axioms LKS.Spider.req67
#print axioms LKS.Spider.all27_67
#print axioms LKS.Spider.last67
#print axioms LKS.Spider.frame67
#print axioms LKS.Spider.bill67
#print axioms LKS.Spider.scale67
#print axioms LKS.Spider.total67
#print axioms LKS.Spider.door67
#print axioms LKS.Spider.force67
#print axioms LKS.Spider.minimal67
#print axioms LKS.Spider.keep67
#print axioms LKS.Spider.inner67
```

## Local verification

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
'LKS.Spider.paste67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.pair67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.seal67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.shape67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.path67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.lock67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.turning67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.lack67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.few67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.two67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.omit67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.req67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.all27_67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.last67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.frame67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.bill67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.scale67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.total67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.door67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.force67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.minimal67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.keep67' depends on axioms: [propext, Classical.choice, Quot.sound]
'LKS.Spider.inner67' depends on axioms: [propext, Classical.choice, Quot.sound]
```
