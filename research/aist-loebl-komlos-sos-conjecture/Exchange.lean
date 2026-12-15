import Count
/-!
# LKS-16. Growing a partial copy by exchanging one position

@rafajero with Codex. A variant of Far.md §5 using just one free neighbor.
First maximize the size of the parent-closed domain. Then, on that domain,
maximize the number of positions outside P whose entire neighborhoods are
already present. A blocked extension would improve the second maximum.

Uses PartEmb of @PhantasticUniverse (R1.H2), the parent map from LKS-01,
and the Frame and Blend lemmas from LKS-05.
-/

open SimpleGraph Finset LKS_H2
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Exchange
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {T : SimpleGraph (Fin (k+1))}

/-- Move one position to any unused image preserving its existing edges. -/
lemma relocate {U : Finset (Fin (k+1))} (f : PartEmb T G U)
    {v : Fin (k+1)} (hv : v ∈ U) {y : Fin n} (free : y ∉ U.image f.toFun)
    (edges : ∀ i ∈ U, T.Adj v i → G.Adj y (f.toFun i)) :
    ∃ g : PartEmb T G U, g.toFun v = y ∧ ∀ i, i ≠ v → g.toFun i = f.toFun i := by
  let h : PartEmb T G (U.erase v) := {
    toFun := f.toFun
    injOn := fun _ hi _ hj => f.injOn (mem_of_mem_erase hi) (mem_of_mem_erase hj)
    mapAdj := fun i hi j hj => f.mapAdj i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) }
  have fresh : y ∉ (U.erase v).image h.toFun := fun a =>
    free (image_mono f.toFun (erase_subset v U) a)
  let g := h.extendOne (notMem_erase v U) fresh (fun i hi => edges i (mem_of_mem_erase hi))
  refine ⟨PartEmb.cast (insert_erase hv) g,?_,?_⟩
  · change (if v = v then y else f.toFun v) = y
    rw [if_pos rfl]
  intro i ne
  change (if i = v then y else f.toFun i) = f.toFun i
  rw [if_neg ne]

/-- Among the embeddings of U with every position outside P complete,
choose one admitting no single move of a complete position from P to
an unused vertex outside P. Neither graph has to be a tree here. -/
lemma saturated {U : Finset (Fin (k+1))} (f : PartEmb T G U) {P : Finset (Fin n)}
    (ready : ∀ i ∈ U, f.toFun i ∉ P → ∀ j, T.Adj i j → j ∈ U) :
    ∃ g : PartEmb T G U, (∀ i ∈ U, g.toFun i ∉ P → ∀ j, T.Adj i j → j ∈ U) ∧
      ∀ y, y ∉ P → y ∉ U.image g.toFun → ∀ v ∈ U, g.toFun v ∈ P →
        ¬ (∀ i, T.Adj v i → i ∈ U ∧ G.Adj y (g.toFun i)) := by
  classical
  let complete (g : PartEmb T G U) :=
    ∀ i ∈ U, g.toFun i ∉ P → ∀ j, T.Adj i j → j ∈ U
  let outside (g : PartEmb T G U) := U.filter fun i => g.toFun i ∉ P
  let F := univ.filter fun B => ∃ g, complete g ∧ outside g = B
  have feasible (g) (hg : complete g) : outside g ∈ F :=
    mem_filter.mpr ⟨mem_univ _,g,hg,rfl⟩
  obtain ⟨B,hB,mx⟩ := exists_max_image F card ⟨outside f,feasible f ready⟩
  obtain ⟨g,hg,rfl⟩ := (mem_filter.mp hB).2
  refine ⟨g,hg,?_⟩
  intro y yp free v hv vp edges
  obtain ⟨h,hy,fixed⟩ := relocate g hv free (fun i _ e => (edges i e).2)
  have done : complete h := by
    intro i hi a j ij
    by_cases e : i = v
    · subst i
      exact (edges _ ij).1
    rw [fixed i e] at a
    exact hg i hi a j ij
  have extra : outside g ⊂ outside h := by
    constructor
    · intro i hi
      obtain ⟨iu,ip⟩ := mem_filter.mp hi
      have ne : i ≠ v := fun e => ip (e.symm ▸ vp)
      exact mem_filter.mpr ⟨iu,by rw [fixed i ne]; exact ip⟩
    intro sub
    have vh : v ∈ outside h := mem_filter.mpr ⟨hv,by rw [hy]; exact yp⟩
    exact (mem_filter.mp (sub vh)).2 vp
  exact (card_lt_card extra).not_ge (mx _ (feasible h done))

variable [DecidableRel G.Adj]

/-- Place any set K of missing children of w in P, preserving all of U
and closure under parents. The hypotheses on p ensure that these children
have no edges to each other or to U apart from their edges to w. -/
lemma children {p : Fin (k+1) → Fin (k+1)}
    (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    {U : Finset (Fin (k+1))} (up : ∀ i ∈ U, p i ∈ U)
    (f : PartEmb T G U) {w : Fin (k+1)} (hw : w ∈ U)
    {K : Finset (Fin (k+1))} (missing : ∀ i ∈ K, i ∉ U ∧ T.Adj w i)
    {P : Finset (Fin n)}
    (room : K.card ≤ ((G.neighborFinset (f.toFun w) ∩ P) \ U.image f.toFun).card) :
    ∃ g : PartEmb T G (U ∪ K), (∀ i ∈ U ∪ K, p i ∈ U ∪ K) ∧
      (∀ i ∈ U, g.toFun i = f.toFun i) ∧ ∀ i ∈ K, g.toFun i ∈ P := by
  have out (i) (hi : i ∈ K) := (missing i hi).1
  have parent (i) (hi : i ∈ K) : p i = w :=
    (par i w (missing i hi).2.symm).resolve_right (fun e => out i hi (e ▸ up w hw))
  have indep (i) (hi : i ∈ K) (j) (hj : j ∈ K) (ij : T.Adj i j) : False := by
    rcases par i j ij with a|a
    · exact out j hj ((a.symm.trans (parent i hi)).symm ▸ hw)
    exact out i hi ((a.symm.trans (parent j hj)).symm ▸ hw)
  have uniq (i) (hi : i ∈ K) (j) (hj : j ∈ U) (ij : T.Adj i j) : j = w :=
    ((par i j ij).resolve_right (fun e => out i hi (e ▸ up j hj))).symm.trans (parent i hi)
  obtain ⟨g,fixed,added⟩ := f.extendIndep K (fun _ => w) P (disjoint_left.mpr out)
    indep (fun _ _ => hw) uniq (fun _ _ => room)
  refine ⟨g,?_,fixed,added⟩
  intro i hi
  rcases mem_union.mp hi with a|a
  · exact mem_union_left _ (up i a)
  rw [parent i a]
  exact mem_union_left _ hw

variable [DecidableRel T.Adj]

/-- A nonempty set P of vertices of degree at least k suffices to embed
a given k-edge tree if every vertex outside P has at least t neighbors
in P, with t determined by the order and the number of leaves. -/
theorem embed (ht : T.IsTree) {P : Finset (Fin n)} (positive : P.Nonempty)
    (high : ∀ x ∈ P, k ≤ G.degree x) {t : ℕ}
    (low : ∀ y, y ∉ P → t ≤ degIn G P y)
    (lim : 2*(k+1)+(univ.filter fun i => T.degree i = 1).card ≤ 3*t+4) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨z,zp⟩ := positive
  obtain ⟨p,pr,par⟩ := parents ht 0
  let valid (U : Finset (Fin (k+1))) (f : PartEmb T G U) :=
    U.Nonempty ∧ (∀ i ∈ U, p i ∈ U) ∧ (∀ i ∈ U, f.toFun i ∉ P → ∀ j, T.Adj i j → j ∈ U)
  let seed : PartEmb T G {0} := {
    toFun := fun _ => z
    injOn := by
      intro a h b g _
      exact (mem_singleton.mp h).trans (mem_singleton.mp g).symm
    mapAdj := by
      intro a h b g ab
      exact (ab.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)).elim }
  have start : valid {0} seed :=
    ⟨singleton_nonempty _,fun i hi => by rw [mem_singleton.mp hi,pr]; exact mem_singleton_self _,
      fun _ _ h => (h zp).elim⟩
  obtain ⟨U,f,⟨ne,up,ready⟩,mx⟩ := Frame.best valid seed start
  obtain ⟨g,complete,stuck⟩ := saturated f ready
  have boundary (x) (hx : x ∈ U) (w) (hw : w ∉ U) (xw : T.Adj x w) : g.toFun x ∈ P :=
    by_contra fun h => hw (complete x hx h w xw)
  obtain ⟨x,hx,w,hw,xw,_⟩ := Blend.barrier ht fail ne g
    (fun i hi j hj ij => high _ (boundary i hi j hj ij))
  have impossible {V} (h : PartEmb T G V) (sub : insert w U ⊆ V) (vp : ∀ i ∈ V, p i ∈ V)
      (done : ∀ i ∈ V, h.toFun i ∉ P → ∀ j, T.Adj i j → j ∈ V) : False := by
    have b := (card_le_card sub).trans (mx _ h ⟨(insert_nonempty w U).mono sub,vp,done⟩)
    rw [card_insert_of_notMem hw] at b
    omega
  -- The image of x counts among the occupied vertices, but is not its own neighbor.
  have room : (U ∩ univ).card ≤ degIn G univ (g.toFun x) := by
    rw [inter_univ,degIn_univ]
    have b := card_le_univ (insert w U)
    rw [Fintype.card_fin,card_insert_of_notMem hw] at b
    exact le_trans (by omega) (high _ (boundary x hx w hw xw))
  obtain ⟨y,_,free,yx⟩ := Frame.internal g (fun _ _ _ => mem_univ _) hx (mem_univ _) room
  obtain ⟨h,hp,hy,fixed⟩ := Frame.attach par up g hx hw xw free yx
  by_cases yp : y ∈ P
  · apply impossible h (Subset.refl _) hp
    intro i hi ip j ij
    rcases mem_insert.mp hi with rfl|a
    · rw [hy] at ip
      exact (ip yp).elim
    rw [fixed _ a] at ip
    exact mem_insert_of_mem (complete i a ip j ij)
  let K := T.neighborFinset w \ U
  let N := G.neighborFinset y ∩ P
  let used := (insert w U).image h.toFun
  by_cases fits : K.card ≤ (N \ used).card
  · -- The new position outside P can be completed immediately.
    have missing (i) (hi : i ∈ K) : i ∉ insert w U ∧ T.Adj w i := by
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      have e := (T.mem_neighborFinset _ _).mp a
      exact ⟨fun a => (mem_insert.mp a).elim e.ne.symm b,e⟩
    obtain ⟨l,lp,keep,added⟩ := children par hp h (mem_insert_self w U) missing
      (P := P) (by rw [hy]; exact fits)
    apply impossible l subset_union_left lp
    intro i hi ip j ij
    rcases mem_union.mp hi with b|b
    · rw [keep i b] at ip
      rcases mem_insert.mp b with rfl|a
      · by_cases ju : j ∈ U
        · exact mem_union_left _ (mem_insert_of_mem ju)
        exact mem_union_right _ (mem_sdiff.mpr ⟨(T.mem_neighborFinset _ _).mpr ij,ju⟩)
      rw [fixed _ a] at ip
      exact mem_union_left _ (mem_insert_of_mem (complete i a ip j ij))
    exact (ip (added i b)).elim
  -- Too few free neighbors force a complete position that can move to y.
  let A := U.filter fun i => g.toFun i ∈ N
  have cover : N ∩ used ⊆ A.image g.toFun := by
    intro u hu
    obtain ⟨a,b⟩ := mem_inter.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp b
    rcases mem_insert.mp hi with rfl|iu
    · rw [hy] at a
      exact (yp (mem_inter.mp a).2).elim
    rw [fixed i iu] at a ⊢
    exact mem_image_of_mem _ (mem_filter.mpr ⟨iu,a⟩)
  have many : t < A.card + K.card := by
    have blocked := (card_le_card cover).trans card_image_le
    have total : t ≤ N.card := low _ yp
    have := card_sdiff_add_card_inter N used
    omega
  have kids : 0 < K.card := by omega
  obtain ⟨v,hv,edges⟩ := good ht lim par up hw ⟨x,hx,xw⟩ (filter_subset _ _) many kids
  obtain ⟨vu,vn⟩ := mem_filter.mp hv
  apply stuck y yp free v vu (mem_inter.mp vn).2
  intro i vi
  obtain ⟨iu,inn⟩ := mem_filter.mp (edges i vi)
  exact ⟨iu,(G.mem_neighborFinset _ _).mp (mem_inter.mp inn).1⟩

end LKS.Exchange
