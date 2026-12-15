import Extract

/-!
# LKS-11. Few exits at the parent of the distinguished leaf

@rafajero with Codex. This formalizes the simultaneous replacements
used in §3 of the written linear-bound argument.
-/

open SimpleGraph Finset LKS_H2
open LKS.Extract

namespace LKS.Parent

variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}

/-- Replace the images of independent positions by distinct vertices
outside the old image, preserving the other images and freeing all the old ones. -/
theorem move_independent {P S : Finset (Fin (k+1))} (g : PartEmb T G P)
    (sub : S ⊆ P) (independent : ∀ i ∈ S, ∀ j ∈ S, ¬ T.Adj i j)
    (z : Fin (k+1) → Fin n) (inj : Set.InjOn z (S : Set (Fin (k+1))))
    (fresh : ∀ i ∈ S, z i ∉ P.image g.toFun)
    (legal : ∀ i ∈ S, ∀ j ∈ P, T.Adj i j → G.Adj (z i) (g.toFun j)) :
    ∃ h : PartEmb T G P, (∀ i ∈ S, h.toFun i = z i) ∧
      (∀ i ∉ S, h.toFun i = g.toFun i) ∧
      P.image h.toFun = (P \ S).image g.toFun ∪ S.image z ∧
      Disjoint (S.image g.toFun) (P.image h.toFun) := by
  let f (i : Fin (k+1)) := if i ∈ S then z i else g.toFun i
  have moved (i) (hi : i ∈ S) : f i = z i := if_pos hi
  have kept (i) (hi : i ∉ S) : f i = g.toFun i := if_neg hi
  have mapped (i j) (hi : i ∈ S) (jp : j ∈ P) (ij : T.Adj i j) : G.Adj (f i) (f j) := by
    have notMoved : j ∉ S := fun hj => independent i hi j hj ij
    rw [moved i hi, kept j notMoved]
    exact legal i hi j jp ij
  let h : PartEmb T G P :=
    { toFun := f
      injOn := by
        intro i ip j jp eq
        by_cases is : i ∈ S <;> by_cases js : j ∈ S
        · rw [moved i is,moved j js] at eq
          exact inj is js eq
        · rw [moved i is,kept j js] at eq
          exact (fresh i is (mem_image.mpr ⟨j,jp,eq.symm⟩)).elim
        · rw [kept i is,moved j js] at eq
          exact (fresh j js (mem_image.mpr ⟨i,ip,eq⟩)).elim
        · rw [kept i is,kept j js] at eq
          exact g.injOn ip jp eq
      mapAdj := by
        intro i ip j jp ij
        by_cases is : i ∈ S
        · exact mapped i j is jp ij
        by_cases js : j ∈ S
        · exact (mapped j i js ip ij.symm).symm
        rw [kept i is,kept j js]
        exact g.mapAdj i ip j jp ij }
  have image : P.image h.toFun = (P \ S).image g.toFun ∪ S.image z := by
    ext u
    constructor
    · intro hu
      obtain ⟨i,ip,eq⟩ := mem_image.mp hu
      by_cases is : i ∈ S
      · exact mem_union_right _ (mem_image.mpr ⟨i,is,(moved i is).symm.trans eq⟩)
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨ip,is⟩,(kept i is).symm.trans eq⟩)
    · intro hu
      rcases mem_union.mp hu with hu | hu
      · obtain ⟨i,hi,eq⟩ := mem_image.mp hu
        obtain ⟨ip,is⟩ := mem_sdiff.mp hi
        exact mem_image.mpr ⟨i,ip,(kept i is).trans eq⟩
      obtain ⟨i,is,eq⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨i,sub is,(moved i is).trans eq⟩
  refine ⟨h,moved,kept,image,?_⟩
  rw [image,Finset.disjoint_left]
  intro u hu hu'
  obtain ⟨i,is,rfl⟩ := mem_image.mp hu
  rcases mem_union.mp hu' with hu' | hu'
  · obtain ⟨j,hj,eq⟩ := mem_image.mp hu'
    obtain ⟨jp,js⟩ := mem_sdiff.mp hj
    exact js (g.injOn jp (sub is) eq ▸ is)
  obtain ⟨j,js,eq⟩ := mem_image.mp hu'
  exact fresh j js (mem_image.mpr ⟨i,sub is,eq.symm⟩)

/-- Old images of moved positions become external neighbors of any
unmoved position that was adjacent to all those images. -/
theorem exits_of_moves [DecidableRel G.Adj] {P S : Finset (Fin (k+1))} (g : PartEmb T G P)
    (sub : S ⊆ P) (independent : ∀ i ∈ S, ∀ j ∈ S, ¬ T.Adj i j)
    {X : Finset (Fin n)} (inside : P.image g.toFun ⊆ X)
    (z : Fin (k+1) → Fin n) (inj : Set.InjOn z (S : Set (Fin (k+1))))
    (fresh : ∀ i ∈ S, z i ∈ X \ P.image g.toFun)
    (legal : ∀ i ∈ S, ∀ j ∈ P, T.Adj i j → G.Adj (z i) (g.toFun j))
    {v : Fin (k+1)} (vs : v ∉ S) (adjacent : ∀ i ∈ S, G.Adj (g.toFun v) (g.toFun i)) :
    ∃ h : PartEmb T G P, P.image h.toFun ⊆ X ∧
      S.card ≤ degIn G (X \ P.image h.toFun) (h.toFun v) := by
  obtain ⟨h,_,keep,image,dis⟩ := move_independent g sub independent z inj
    (fun i hi => (mem_sdiff.mp (fresh i hi)).2) legal
  refine ⟨h,?_,?_⟩
  · rw [image]
    exact union_subset ((image_mono g.toFun sdiff_subset).trans inside) (by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact (mem_sdiff.mp (fresh i hi)).1)
  rw [← card_image_of_injOn (g.injOn.mono (fun _ hi => sub hi)),degIn_eq_filter]
  apply card_le_card
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨inside (mem_image_of_mem _ (sub hi)),
    Finset.disjoint_left.mp dis (mem_image_of_mem _ hi)⟩,by rw [keep v vs]; exact adjacent i hi⟩

/-- Replacing the leaf by a single external neighbor of the parent
bounds that external neighbor's nonadjacencies to the surviving old images. -/
theorem external_missed [DecidableRel G.Adj] {P : Finset (Fin (k+1))}
    (g : PartEmb T G P) {v w : Fin (k+1)} (hv : v ∈ P)
    (leaf : ∀ i ∈ P, T.Adj v i → i = w)
    {X : Finset (Fin n)} (inside : P.image g.toFun ⊆ X) (b d : ℕ)
    (minimum : ∀ z ∈ X, P.card+b-1-d ≤ degIn G X z)
    (leafExits : ∀ h : PartEmb T G P, P.image h.toFun ⊆ X →
      degIn G (X \ P.image h.toFun) (h.toFun v) < b)
    {z : Fin n} (fresh : z ∈ X \ P.image g.toFun) (zw : G.Adj z (g.toFun w)) :
    (((P.image g.toFun).erase (g.toFun v)).filter fun u => ¬ G.Adj z u).card ≤ d-1 := by
  have indep (i : Fin (k+1)) (hi : i ∈ ({v} : Finset _)) (j) (hj : j ∈ ({v} : Finset _)) :
      ¬ T.Adj i j := by
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    exact T.loopless.irrefl _
  have inj : Set.InjOn (fun _ => z) (↑({v} : Finset (Fin (k+1))) : Set (Fin (k+1))) :=
    fun _ hi _ hj _ => (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm
  obtain ⟨h,moved,kept,image,_⟩ := move_independent g (singleton_subset_iff.mpr hv) indep
    (fun _ => z) inj (fun _ _ => (mem_sdiff.mp fresh).2)
    (fun i hi j jp ij => by rwa [leaf j jp (mem_singleton.mp hi ▸ ij)])
  have hx : P.image h.toFun ⊆ X := by
    rw [image]
    exact union_subset ((image_mono g.toFun sdiff_subset).trans inside) (by simpa using (mem_sdiff.mp fresh).1)
  have hz : h.toFun v = z := moved v (mem_singleton_self _)
  have zH : z ∈ P.image h.toFun := mem_image.mpr ⟨v,hv,hz⟩
  have few := missed_of_few_exits hx zH b d
    (by rw [card_image_of_injOn h.injOn]; exact minimum z (mem_sdiff.mp fresh).1)
    (by simpa only [hz] using leafExits h hx)
  refine (card_le_card ?_).trans few
  intro u hu
  obtain ⟨hu,noAdj⟩ := mem_filter.mp hu
  obtain ⟨uv,uF⟩ := mem_erase.mp hu
  obtain ⟨i,ip,rfl⟩ := mem_image.mp uF
  have iv : i ∉ ({v} : Finset _) := fun hi => uv (congrArg g.toFun (mem_singleton.mp hi))
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => (mem_sdiff.mp fresh).2
    (mem_image.mpr ⟨i,ip,e⟩),mem_image.mpr ⟨i,ip,kept i iv⟩⟩,noAdj⟩

/-- Choose one low-degree position per list, avoiding all the previously
chosen positions and their neighbors. -/
theorem select_independent [DecidableRel T.Adj] (P : Finset (Fin (k+1)))
    (Z : Finset (Fin n)) (C : Fin n → Finset (Fin (k+1)))
    (sub : ∀ z ∈ Z, C z ⊆ P) (small : ∀ z ∈ Z, ∀ i ∈ C z, degIn T P i ≤ 2)
    (room : ∀ z ∈ Z, 3*(Z.card-1) < (C z).card) :
    ∃ y : Fin n → Fin (k+1), (∀ z ∈ Z, y z ∈ C z) ∧ Set.InjOn y (Z : Set (Fin n)) ∧
      ∀ a ∈ Z, ∀ b ∈ Z, ¬ T.Adj (y a) (y b) := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp [Set.InjOn],by simp⟩
  | @insert z Z zNot ih =>
    have includeZ : Z ⊆ insert z Z := subset_insert _ _
    have sizeZ : (insert z Z).card = Z.card+1 := card_insert_of_notMem zNot
    obtain ⟨old,oco,oinj,oind⟩ := ih
      (fun a ha => sub a (includeZ ha))
      (fun a ha => small a (includeZ ha))
      (fun a ha => by
        have := room a (includeZ ha)
        omega)
    let B := Z.biUnion fun a => insert (old a) (T.neighborFinset (old a) ∩ P)
    have bCard : B.card ≤ 3*Z.card := by
      refine card_biUnion_le.trans ?_
      calc
        (∑ a ∈ Z, (insert (old a) (T.neighborFinset (old a) ∩ P)).card) ≤ ∑ _ ∈ Z, 3 := by
          apply sum_le_sum
          intro a ha
          have h := card_insert_le (old a) (T.neighborFinset (old a) ∩ P)
          have deg := small a (includeZ ha) (old a) (oco a ha)
          change (T.neighborFinset (old a) ∩ P).card ≤ 2 at deg
          omega
        _ = 3*Z.card := by simp [Nat.mul_comm]
    have available : B.card < (C z).card := by
      have := room z (mem_insert_self _ _)
      omega
    obtain ⟨p,pc,pb⟩ := exists_mem_notMem_of_card_lt_card available
    have pp := sub z (mem_insert_self _ _) pc
    have away (a) (ha : a ∈ Z) : p ≠ old a ∧ ¬ T.Adj p (old a) := by
      constructor
      · intro eq
        exact pb (mem_biUnion.mpr ⟨a,ha,mem_insert.mpr (.inl eq)⟩)
      · intro h
        exact pb (mem_biUnion.mpr ⟨a,ha,mem_insert_of_mem (mem_inter.mpr
          ⟨(T.mem_neighborFinset _ _).mpr h.symm,pp⟩)⟩)
    let y := Function.update old z p
    have new : y z = p := Function.update_self _ _ _
    have keep (a) (ha : a ∈ Z) : y a = old a := by
      have ne : a ≠ z := fun eq => zNot (eq ▸ ha)
      exact Function.update_of_ne ne p old
    refine ⟨y,?_,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with az | aZ
      · subst a
        rwa [new]
      rw [keep a aZ]
      exact oco a aZ
    · intro a ha b hb eq
      rcases mem_insert.mp ha with az | aZ <;> rcases mem_insert.mp hb with bz | bZ
      · exact az.trans bz.symm
      · subst a
        rw [new,keep b bZ] at eq
        exact ((away b bZ).1 eq).elim
      · subst b
        rw [keep a aZ,new] at eq
        exact ((away a aZ).1 eq.symm).elim
      · rw [keep a aZ,keep b bZ] at eq
        exact oinj aZ bZ eq
    · intro a ha b hb adj
      rcases mem_insert.mp ha with az | aZ <;> rcases mem_insert.mp hb with bz | bZ
      · subst a
        subst b
        exact T.loopless.irrefl _ adj
      · subst a
        rw [new,keep b bZ] at adj
        exact (away b bZ).2 adj
      · subst b
        rw [keep a aZ,new] at adj
        exact (away a aZ).2 adj.symm
      · rw [keep a aZ,keep b bZ] at adj
        exact oind a aZ b bZ adj

variable [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- Positions eligible to move to the external image `z`. -/
noncomputable def candidates {P : Finset (Fin (k+1))} (g : PartEmb T G P)
    (v w : Fin (k+1)) (z : Fin n) : Finset (Fin (k+1)) := by
  classical
  exact P.filter fun y => y ≠ v ∧ y ≠ w ∧ degIn T P y ≤ 2 ∧
    G.Adj (g.toFun v) (g.toFun y) ∧ ∀ i ∈ P, T.Adj y i → G.Adj z (g.toFun i)

/-- Membership conditions for a position eligible for replacement. -/
theorem mem_candidates_iff {P : Finset (Fin (k+1))} (g : PartEmb T G P)
    (v w y : Fin (k+1)) (z : Fin n) :
    y ∈ candidates g v w z ↔ y ∈ P ∧ y ≠ v ∧ y ≠ w ∧ degIn T P y ≤ 2 ∧
      G.Adj (g.toFun v) (g.toFun y) ∧ ∀ i ∈ P, T.Adj y i → G.Adj z (g.toFun i) := by
  unfold candidates
  exact mem_filter

/-- The four exclusions cost two distinguished positions, branching
positions, missed neighbors of the old leaf image, and neighbors of
positions whose images the proposed replacement misses. -/
theorem candidate_card {P : Finset (Fin (k+1))} (g : PartEmb T G P)
    {v w : Fin (k+1)} (hv : v ∈ P) (leaf : ∀ i ∈ P, T.Adj v i → i = w)
    (z : Fin n) (d leaves : ℕ)
    (oldMiss : (missed G (P.image g.toFun) (g.toFun v)).card ≤ d-1)
    (newMiss : (((P.image g.toFun).erase (g.toFun v)).filter fun u => ¬ G.Adj z u).card ≤ d-1)
    (degreeSum : ∀ Y ⊆ P, (∑ i ∈ Y, degIn T P i)+2 ≤ 2*Y.card+leaves) :
    P.card-(candidates g v w z).card ≤ 3*(d-1)+2*leaves-2 := by
  classical
  let F := P.image g.toFun
  let B := P.filter fun i => 2 < degIn T P i
  let U := P.filter fun i => g.toFun i ∈ missed G F (g.toFun v)
  let V := P.filter fun i => g.toFun i ∈ (F.erase (g.toFun v)).filter (fun u => ¬ G.Adj z u)
  let N := V.biUnion fun i => T.neighborFinset i ∩ P
  have cB : B.card + 2 ≤ leaves := by
    have degB : 3*B.card ≤ ∑ i ∈ B, degIn T P i := by
      have s := sum_le_sum (s := B) (f := fun _ => 3) (g := fun i => degIn T P i)
        (fun _ hi => (mem_filter.mp hi).2)
      simpa [Nat.mul_comm] using s
    have := degreeSum B (filter_subset _ _)
    omega
  have cU : U.card ≤ d-1 := (preimage_card_le g _).trans oldMiss
  have cV : V.card ≤ d-1 := (preimage_card_le g _).trans newMiss
  have cN : N.card+2 ≤ 2*V.card+leaves :=
    (Nat.add_le_add_right card_biUnion_le 2).trans (degreeSum V (filter_subset _ _))
  have blocked : P \ candidates g v w z ⊆ ({v,w} ∪ B) ∪ (U ∪ N) := by
    intro y hy
    obtain ⟨yp,notGood⟩ := mem_sdiff.mp hy
    by_contra outside
    have blank : y ∉ ({v,w} : Finset _) := fun h => outside (mem_union_left _ (mem_union_left _ h))
    have yv : y ≠ v := fun e => blank (mem_insert.mpr (.inl e))
    have yw : y ≠ w := fun e => blank (mem_insert.mpr (.inr (mem_singleton.mpr e)))
    have small : degIn T P y ≤ 2 := by
      by_contra! h
      exact outside (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yp,h⟩)))
    have adj : G.Adj (g.toFun v) (g.toFun y) := by
      by_contra h
      have yu : y ∈ U := mem_filter.mpr ⟨yp,mem_filter.mpr ⟨mem_erase.mpr
        ⟨fun e => yv (g.injOn yp hv e),mem_image_of_mem _ yp⟩,h⟩⟩
      exact outside (mem_union_right _ (mem_union_left _ yu))
    have good (i) (ip : i ∈ P) (yi : T.Adj y i) : G.Adj z (g.toFun i) := by
      by_contra h
      have iv : i ≠ v := fun e => yw (leaf y yp (e ▸ yi).symm)
      have iV : i ∈ V :=
        mem_filter.mpr ⟨ip,mem_filter.mpr ⟨mem_erase.mpr
          ⟨fun e => iv (g.injOn ip hv e),mem_image_of_mem _ ip⟩,h⟩⟩
      have yn : y ∈ N := mem_biUnion.mpr ⟨i,iV,mem_inter.mpr
        ⟨(T.mem_neighborFinset _ _).mpr yi.symm,yp⟩⟩
      exact outside (mem_union_right _ (mem_union_right _ yn))
    exact notGood (mem_filter.mpr ⟨yp,yv,yw,small,adj,good⟩)
  have bound := (card_le_card blocked).trans (card_union_le _ _)
  have first := card_union_le ({v,w} : Finset (Fin (k+1))) B
  have second := card_union_le U N
  have two := card_le_two (a := v) (b := w)
  have sub : candidates g v w z ⊆ P := filter_subset _ _
  rw [← card_sdiff_of_subset sub]
  omega

/-- Too many exits at the parent would let us move independent
positions and free enough neighbors of the original leaf image. -/
theorem few_parent_exits {P : Finset (Fin (k+1))} (g : PartEmb T G P)
    {v w : Fin (k+1)} (hv : v ∈ P) (leaf : ∀ i ∈ P, T.Adj v i → i = w)
    {X : Finset (Fin n)} (inside : P.image g.toFun ⊆ X) (b d leaves : ℕ)
    (minimum : ∀ z ∈ X, P.card+b-1-d ≤ degIn G X z)
    (leafExits : ∀ h : PartEmb T G P, P.image h.toFun ⊆ X →
      degIn G (X \ P.image h.toFun) (h.toFun v) < b)
    (degreeSum : ∀ Y ⊆ P, (∑ i ∈ Y, degIn T P i)+2 ≤ 2*Y.card+leaves)
    (room : 3*(d-1)+2*leaves-2+3*(b-1) < P.card) :
    degIn G (X \ P.image g.toFun) (g.toFun w) < b := by
  classical
  by_contra no
  have enough : b ≤ degIn G (X \ P.image g.toFun) (g.toFun w) := Nat.le_of_not_gt no
  let D := (X \ P.image g.toFun).filter (G.Adj (g.toFun w))
  have many : b ≤ D.card := by
    rw [← degIn_eq_filter G]
    exact enough
  obtain ⟨Z,zSub,zCard⟩ := exists_subset_card_eq many
  have outside (z) (hz : z ∈ Z) : z ∈ X \ P.image g.toFun := (mem_filter.mp (zSub hz)).1
  have adj (z) (hz : z ∈ Z) : G.Adj z (g.toFun w) := (mem_filter.mp (zSub hz)).2.symm
  have vF : g.toFun v ∈ P.image g.toFun := mem_image_of_mem _ hv
  have oldMiss := missed_of_few_exits inside vF b d
    (by rw [card_image_of_injOn g.injOn]; exact minimum _ (inside vF)) (leafExits g inside)
  have roomZ (z) (hz : z ∈ Z) : 3*(Z.card-1) < (candidates g v w z).card := by
    have newMiss := external_missed g hv leaf inside b d minimum leafExits (outside z hz) (adj z hz)
    have count := candidate_card g hv leaf z d leaves oldMiss newMiss degreeSum
    rw [zCard]
    clear * - count room
    omega
  obtain ⟨y,chosen,injective,separate⟩ := select_independent P Z (candidates g v w)
    (fun z _ i hi => ((mem_candidates_iff g v w i z).mp hi).1)
    (fun z _ i hi => ((mem_candidates_iff g v w i z).mp hi).2.2.2.1) roomZ
  have eligible (z) (hz : z ∈ Z) :
      y z ∈ P ∧ y z ≠ v ∧ G.Adj (g.toFun v) (g.toFun (y z)) ∧
        ∀ i ∈ P, T.Adj (y z) i → G.Adj z (g.toFun i) := by
    obtain ⟨yp,yv,_,_,ya,legal⟩ := (mem_candidates_iff g v w _ z).mp (chosen z hz)
    exact ⟨yp,yv,ya,legal⟩
  let S := Z.image y
  have : Nonempty (Fin n) := ⟨g.toFun v⟩
  let target := Function.invFunOn y (Z : Set (Fin n))
  have lookup (i) (hi : i ∈ S) : target i ∈ Z ∧ y (target i) = i :=
    Function.invFunOn_pos (mem_image.mp hi)
  have sub : S ⊆ P := fun i hi => (lookup i hi).2 ▸ (eligible _ (lookup i hi).1).1
  have independent (i) (hi : i ∈ S) (j) (hj : j ∈ S) : ¬ T.Adj i j := by
    rw [← (lookup i hi).2, ← (lookup j hj).2]
    exact separate _ (lookup i hi).1 _ (lookup j hj).1
  have inj : Set.InjOn target (S : Set (Fin (k+1))) := by
    intro i hi j hj eq
    exact (lookup i hi).2.symm.trans ((congrArg y eq).trans (lookup j hj).2)
  have fresh (i) (hi : i ∈ S) : target i ∈ X \ P.image g.toFun := outside _ (lookup i hi).1
  have legal (i) (hi : i ∈ S) (j) (jp : j ∈ P) (ij : T.Adj i j) :
      G.Adj (target i) (g.toFun j) :=
    (eligible _ (lookup i hi).1).2.2.2 j jp ((lookup i hi).2.symm ▸ ij)
  have vs : v ∉ S := fun h => (eligible _ (lookup v h).1).2.1 (lookup v h).2
  have adjacent (i) (hi : i ∈ S) : G.Adj (g.toFun v) (g.toFun i) :=
    (lookup i hi).2 ▸ (eligible _ (lookup i hi).1).2.2.1
  obtain ⟨h,hX,exits⟩ :=
    exits_of_moves g sub independent inside target inj fresh legal vs adjacent
  have sCard : S.card = b := (card_image_of_injOn injective).trans zCard
  exact (leafExits h hX).not_ge (sCard ▸ exits)

/-- Dense extraction with the parent bound deduced from the leaf
bound and enough room for independent replacements. -/
theorem dense_subset_without_parent {P : Finset (Fin (k+1))}
    (g : PartEmb T G P) {v w : Fin (k+1)} (hv : v ∈ P) (hw : w ∈ P)
    (vw : T.Adj v w) (leaf : ∀ i ∈ P, T.Adj v i → i = w)
    {X : Finset (Fin n)} (inside : P.image g.toFun ⊆ X) (b d leaves : ℕ)
    (minimum : ∀ z ∈ X, P.card+b-1-d ≤ degIn G X z)
    (leafExits : ∀ h : PartEmb T G P, P.image h.toFun ⊆ X →
      degIn G (X \ P.image h.toFun) (h.toFun v) < b)
    (degreeSum : ∀ Y ⊆ P, (∑ i ∈ Y, degIn T P i)+2 ≤ 2*Y.card+leaves)
    (room : 3*(d-1)+2*leaves-2+3*(b-1) < P.card) :
    ∃ E ⊆ P.image g.toFun, g.toFun v ∈ E ∧ g.toFun w ∈ E ∧
      P.card-E.card ≤ 3*(d-1)+leaves-2 ∧
      ∀ z ∈ E, (missed G (P.image g.toFun) z).card ≤ d-1 :=
  dense_subset g hv hw vw leaf inside b d leaves minimum leafExits
    (few_parent_exits g hv leaf inside b d leaves minimum leafExits degreeSum room) degreeSum

end LKS.Parent
