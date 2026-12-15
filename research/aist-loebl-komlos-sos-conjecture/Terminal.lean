import PairGrow
/-!
# High neighbors or assigned pairs
LKS-21. Terminal pairs in Spider.md §1, @rafajero with Codex.
The set H can be any pool of high vertices. An edge from a parent into H
can replace a low column and its assigned high vertex. Only neighbors in
H or in the assigned set Y count towards the local capacity.
-/
open SimpleGraph Finset LKS_H2 LKS.Frame LKS.MatchCut LKS.PairGrow
namespace LKS.Terminal

variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}
variable [DecidableRel T.Adj] [DecidableRel G.Adj]
variable {K U S D : Finset (Fin (k+1))} {H X Y E F : Finset (Fin n)}
variable {m : Fin n → Fin n} {p : Fin (k+1) → Fin (k+1)}

/-- One step. At most |F ∩ H| - 1 used high neighbors can meet x.
An occupied column whose owner is still free is charged to E. -/
theorem choice (own : Owner G H Y m) (x : Fin n) (xH : x ∈ H) (xf : x ∈ F)
    (covered : ∀ y ∈ F ∩ Y, m y ∈ (F ∩ H) ∪ E)
    (room : 2*(F ∩ H).card + E.card ≤ degIn G H x + degIn G Y x) :
    (∃ z ∈ H, z ∉ F ∧ G.Adj z x) ∨
      (∃ y ∈ Y, y ∉ F ∧ G.Adj y x ∧ m y ∈ H ∧ m y ∉ F ∧ G.Adj (m y) y) := by
  by_cases yes : ∃ z ∈ H, z ∉ F ∧ G.Adj z x
  · exact Or.inl yes
  have sub : G.neighborFinset x ∩ H ⊆ (F ∩ H).erase x := by
    intro z hz
    obtain ⟨adj,zh⟩ := mem_inter.mp hz
    have xz := (G.mem_neighborFinset _ _).mp adj
    exact mem_erase.mpr ⟨xz.ne.symm,mem_inter.mpr
      ⟨by by_contra h; exact yes ⟨z,zh,h,xz.symm⟩,zh⟩⟩
  have few : degIn G H x < (F ∩ H).card :=
    (card_le_card sub).trans_lt (card_erase_lt_of_mem (mem_inter.mpr ⟨xf,xH⟩))
  obtain ⟨y,yy,xy,ny,mh,free,ym⟩ :=
    freshPair own (F ∩ H) (F ∩ Y) E covered (x := x) (by omega)
  exact Or.inr ⟨y,yy,fun h => ny (mem_inter.mpr ⟨h,yy⟩),xy.symm,mh,
    fun h => free (mem_union_left _ (mem_inter.mpr ⟨h,mh⟩)),ym.symm⟩

/-- A low position is already settled and each occupied assigned column
has either a used owner or an exception. -/
def Safe (H Y E : Finset (Fin n)) (m : Fin n → Fin n) (f : PartEmb T G U) : Prop :=
  (∀ i ∈ U, f.toFun i ∈ H ∨ T.neighborFinset i ⊆ U) ∧
  ∀ y ∈ U.image f.toFun ∩ Y, m y ∈ (U.image f.toFun ∩ H) ∪ E

omit [DecidableRel G.Adj] in
/-- Adding a high position, with or without a new low column, preserves
the terminal invariant if the new column is settled and its owner used. -/
theorem keep {V : Finset (Fin (k+1))} {f : PartEmb T G U} {g : PartEmb T G V}
    (dis : Disjoint H Y) (safe : Safe H Y E m f)
    (sub : U ⊆ V) (agr : ∀ i ∈ U, g.toFun i = f.toFun i)
    {z : Fin n} (zh : z ∈ H) (hit : z ∈ V.image g.toFun)
    (add : ∀ i ∈ V, i ∉ U → g.toFun i = z ∨
      (g.toFun i ∈ Y ∧ m (g.toFun i) = z ∧ T.neighborFinset i ⊆ V)) :
    Safe H Y E m g ∧ (V.image g.toFun ∩ H).card ≤ (U.image f.toFun ∩ H).card + 1 := by
  have inc : U.image f.toFun ⊆ V.image g.toFun := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨i,sub hi,agr i hi⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i iv
    by_cases iu : i ∈ U
    · rw [agr _ iu]
      exact (safe.1 _ iu).imp_right fun h => h.trans sub
    rcases add _ iv iu with eq|h
    · rw [eq]; exact .inl zh
    exact .inr h.2.2
  · intro y hy
    obtain ⟨image,yy⟩ := mem_inter.mp hy
    obtain ⟨i,iv,rfl⟩ := mem_image.mp image
    by_cases iu : i ∈ U
    · rw [agr _ iu] at yy ⊢
      have a := safe.2 _ (mem_inter.mpr ⟨mem_image_of_mem _ iu,yy⟩)
      exact union_subset_union (inter_subset_inter inc (Subset.refl _)) (Subset.refl _) a
    have b := (add i iv iu).resolve_left fun h =>
      disjoint_left.mp dis zh (h ▸ yy)
    rw [b.2.1]
    exact mem_union_left _ (mem_inter.mpr ⟨hit,zh⟩)
  · apply le_trans _ (card_insert_le z (U.image f.toFun ∩ H))
    apply card_le_card
    intro v hv
    obtain ⟨image,vh⟩ := mem_inter.mp hv
    obtain ⟨i,iv,rfl⟩ := mem_image.mp image
    by_cases iu : i ∈ U
    · exact mem_insert_of_mem (mem_inter.mpr
        ⟨mem_image.mpr ⟨i,iu,(agr i iu).symm⟩,vh⟩)
    exact mem_insert.mpr (.inl ((add i iv iu).resolve_right fun h =>
      disjoint_left.mp dis vh h.1))


/-- Extend by a degree-two position at the frontier. Either use one high
image and defer the leaf, or insert the low position and its high child. -/
theorem step (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    (closed : ∀ i ∈ U, p i ∈ U) (f : PartEmb T G U) (safe : Safe H Y E m f)
    (dis : Disjoint H Y) (own : Owner G H Y m)
    {i j : Fin (k+1)} (iu : i ∈ U) (ju : j ∉ U) (ij : T.Adj i j)
    (two : T.degree j = 2)
    (room : 2*(U.image f.toFun ∩ H).card + E.card ≤
      degIn G H (f.toFun i) + degIn G Y (f.toFun i)) :
    ∃ V, ∃ g : PartEmb T G V, U ⊆ V ∧ j ∈ V ∧
      (∀ i ∈ V, p i ∈ V) ∧ (∀ i ∈ U, g.toFun i = f.toFun i) ∧
      Safe H Y E m g ∧ (V.image g.toFun ∩ H).card ≤ (U.image f.toFun ∩ H).card + 1 := by
  have ih := (safe.1 i iu).resolve_right fun h => ju (h ((T.mem_neighborFinset _ _).mpr ij))
  rcases choice own _ ih (mem_image_of_mem _ iu) safe.2 room with high|low
  · obtain ⟨z,zh,fresh,adj⟩ := high
    obtain ⟨g,gp,gj,agr⟩ := attach par closed f iu ju ij fresh adj
    have sub : U ⊆ insert j U := subset_insert _ _
    have hit : z ∈ (insert j U).image g.toFun := mem_image.mpr ⟨_,mem_insert_self _ _,gj⟩
    refine ⟨_,g,sub,mem_insert_self _ _,gp,agr,keep dis safe sub agr zh hit ?_⟩
    intro a ha au
    rw [(mem_insert.mp ha).resolve_right au]
    exact .inl gj
  obtain ⟨y,yy,fresh,adj,mh,mfree,my⟩ := low
  obtain ⟨l,_,lu,jl,nbr⟩ := other par (subset_univ U) closed iu ju ij (by rw [degIn_univ,two])
  rw [inter_univ] at nbr
  obtain ⟨h,hp,hj,agr⟩ := attach par closed f iu ju ij fresh adj
  have ln : l ∉ insert j U := fun a => lu ((mem_insert.mp a).resolve_left jl.ne.symm)
  have fr : m y ∉ (insert j U).image h.toFun := by
    intro hit
    obtain ⟨a,ha,e⟩ := mem_image.mp hit
    rcases mem_insert.mp ha with rfl|au
    · rw [hj] at e
      exact disjoint_left.mp dis mh (e ▸ yy)
    rw [agr a au] at e
    exact mfree (mem_image.mpr ⟨a,au,e⟩)
  obtain ⟨g,gp,gl,agree⟩ := attach par hp h (mem_insert_self j U) ln jl fr
    (by rw [hj]; exact my)
  have sub : U ⊆ insert l (insert j U) := fun _ a => mem_insert_of_mem (mem_insert_of_mem a)
  have same (a) (au : a ∈ U) : g.toFun a = f.toFun a :=
    (agree a (mem_insert_of_mem au)).trans (agr a au)
  have hit : m y ∈ (insert l (insert j U)).image g.toFun :=
    mem_image.mpr ⟨_,mem_insert_self _ _,gl⟩
  refine ⟨_,g,sub,mem_insert_of_mem (mem_insert_self _ _),gp,same,keep dis safe sub same mh hit ?_⟩
  intro a ha au
  rcases mem_insert.mp ha with rfl|h'
  · exact .inl gl
  rw [(mem_insert.mp h').resolve_right au,agree _ (mem_insert_self _ _),hj]
  exact .inr ⟨yy,rfl,nbr.trans (insert_subset_insert l (subset_insert _ _))⟩


/-- Complete a core K. D contains every remaining nonleaf. No shape
restriction on K itself is needed. A remaining position either has a known
parent in K with enough capacity or may use any reached high image.
The latter option also allows paths to continue beyond the first pair. -/
theorem finish (ht : T.IsTree) (kn : K.Nonempty)
    (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    (closed : ∀ i ∈ K, p i ∈ K)
    (dis : Disjoint H Y) (high : ∀ x ∈ H, k ≤ G.degree x)
    (own : Owner G H Y m) (f : PartEmb T G K) (safe : Safe H Y E m f)
    {a : ℕ} (cap : (K.image f.toFun ∩ H).card + (D \ K).card ≤ a)
    (remaining : ∀ j ∉ K, 2 ≤ T.degree j → j ∈ D ∧ T.degree j = 2 ∧
      ((∃ i ∈ K, T.Adj i j ∧ 2*a + E.card ≤ degIn G H (f.toFun i) + degIn G Y (f.toFun i) + 2) ∨
       (∀ x ∈ H, 2*a + E.card ≤ degIn G H x + degIn G Y x + 2))) :
    Nonempty (T.Copy G) := by
  by_contra fail
  let P (U : Finset (Fin (k+1))) (g : PartEmb T G U) :=
    K ⊆ U ∧ (∀ i ∈ U, p i ∈ U) ∧ (∀ i ∈ K, g.toFun i = f.toFun i) ∧
      Safe H Y E m g ∧ (U.image g.toFun ∩ H).card + (D \ U).card ≤ a
  obtain ⟨U,g,⟨ku,up,fixed,safety,pay⟩,bestU⟩ :=
    best P f ⟨Subset.refl _,closed,fun _ _ => rfl,safe,cap⟩
  have border (i) (iu : i ∈ U) (j) (ju : j ∉ U) (ij : T.Adj i j) : g.toFun i ∈ H :=
    (safety.1 i iu).resolve_right fun h => ju (h ((T.mem_neighborFinset _ _).mpr ij))
  obtain ⟨i,iu,j,ju,ij,dj⟩ := Blend.barrier ht fail (kn.mono ku) g
    (fun i hi j hj h => high _ (border i hi j hj h))
  obtain ⟨jd,two,localCap⟩ := remaining j (fun h => ju (ku h)) dj
  have room : 2*a + E.card ≤ degIn G H (g.toFun i) + degIn G Y (g.toFun i) + 2 := by
    rcases localCap with ⟨w,wk,wj,bound⟩|all
    · have pj := (par _ _ ij.symm).resolve_right fun e => ju (e ▸ up _ iu)
      have pj' := (par _ _ wj.symm).resolve_right fun e => ju (e ▸ up _ (ku wk))
      rw [pj.symm.trans pj',fixed w wk]
      exact bound
    · exact all _ (border i iu j ju ij)
  have pos := card_pos.mpr (show (D \ U).Nonempty from ⟨j,mem_sdiff.mpr ⟨jd,ju⟩⟩)
  obtain ⟨V,h,uv,jv,vp,agree,sv,price⟩ :=
    step par up g safety dis own iu ju ij two (by omega)
  have shrink : (D \ V).card < (D \ U).card :=
    card_lt_card ⟨sdiff_subset_sdiff (Subset.refl _) uv,
      fun z => (mem_sdiff.mp (z (mem_sdiff.mpr ⟨jd,ju⟩))).2 jv⟩
  have grow : U.card < V.card := card_lt_card ⟨uv,fun z => ju (z jv)⟩
  apply grow.not_ge
  exact bestU _ h ⟨ku.trans uv,vp,fun i hi => (agree i (ku hi)).trans (fixed i hi),sv,by omega⟩


/-- A planted core in a matched cut can finish the entire tree.
No hypothesis on edges among the unused host vertices is needed. -/
theorem planted (ht : T.IsTree) (kn : K.Nonempty)
    (par : ∀ i j, T.Adj i j → p i = j ∨ p j = i)
    (closed : ∀ i ∈ K, p i ∈ K)
    (settled : ∀ i ∈ K, i ∈ S → T.neighborFinset i ⊆ K)
    (dis : Disjoint H Y) (high : ∀ x ∈ H, k ≤ G.degree x)
    (sub : X ⊆ H) (own : Owner G X Y m)
    (f : PartEmb T G K) (placed : Placed S X Y E m f)
    {a : ℕ} (cap : (K \ S).card + (D \ K).card ≤ a)
    (remaining : ∀ j ∉ K, 2 ≤ T.degree j → j ∈ D ∧ T.degree j = 2 ∧ ∃ i ∈ K, T.Adj i j)
    (room : ∀ x ∈ X, 2*a + E.card ≤ degIn G H x + degIn G Y x + 2) :
    Nonempty (T.Copy G) := by
  have inside : K.image f.toFun ∩ H ⊆ (K \ S).image f.toFun := by
    intro y hy
    obtain ⟨hit,yh⟩ := mem_inter.mp hy
    obtain ⟨i,ik,rfl⟩ := mem_image.mp hit
    have ns := (placed i ik).resolve_right fun h => disjoint_left.mp dis yh h.2.1
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨ik,ns.1⟩)
  have safe : Safe H Y E m f := by
    constructor
    · intro i ik
      exact (placed i ik).imp (fun h => sub h.2) (fun h => settled _ ik h.1)
    intro y hy
    obtain ⟨hit,yy⟩ := mem_inter.mp hy
    obtain ⟨i,ik,rfl⟩ := mem_image.mp hit
    have z := (placed i ik).resolve_left fun h => disjoint_left.mp dis (sub h.2) yy
    exact mem_union.mpr (z.2.2.imp_left fun h => mem_inter.mpr ⟨h,sub (own.2 _ yy).1⟩)
  have lift : Owner G H Y m :=
    ⟨own.1,fun y hy => ⟨sub (own.2 y hy).1,(own.2 y hy).2⟩⟩
  have pay := (card_le_card inside).trans card_image_le
  apply finish ht kn par closed dis high lift f safe (a := a) (D := D) (by omega)
  intro j jk hj
  obtain ⟨jd,two,i,ik,ij⟩ := remaining j jk hj
  have ix := (placed _ ik).resolve_right fun h =>
    jk (settled _ ik h.1 ((T.mem_neighborFinset _ _).mpr ij))
  exact ⟨jd,two,.inl ⟨i,ik,ij,room _ ix.2⟩⟩

end LKS.Terminal
