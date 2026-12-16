import CYBundle
/- Burr P5, CZ. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Retaining compulsory parents by Hall extension. Partial contact in both zones. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
set_option maxHeartbeats 3000000

variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {c t k n m d s r b l h p : ℕ}

variable {a : Fin t → Fin c} {u : Fin 0 → Fin c} {w : Fin t → Fin t}
  {H X P F K M N : Finset V} {q : Fin c → V}

variable {v : V} {J : Finset (Fin t)} {p₀ l₀ : Fin t → V} {G I D S : Finset V} {e : ℕ}

/- Hall for the compulsory parents and full rank in the enlarged pool
    are jointly necessary and sufficient. No uniform contact is assumed. -/
omit [Fintype V] in
theorem retainIff (P D S : Finset V) (total : P.card+r=S.card) :
    (∃ Y ⊆ D, Y.card=r ∧ Disjoint P Y ∧ Safe A (P ∪ Y) S) ↔
    HallOn (out A S) P ∧ S.card ≤ Dual (out A S) (P ∪ D) := by
  constructor
  · rintro ⟨Y,yd,ct,dis,ok⟩
    have sz : (P ∪ Y).card=S.card := by rw [card_union_of_disjoint dis,ct,total]
    have good := siteHall A _ _ ok sz.le
    exact ⟨fun B bp => good B (bp.trans subset_union_left),
      sz ▸ independentBound (out A S) (P ∪ D) (P ∪ Y) (union_subset_union Subset.rfl yd) good⟩
  rintro ⟨ok,high⟩
  obtain ⟨C,cd,pc,hall,eq⟩ := fullRank (out A S) (P ∪ D) P subset_union_left ok
  have ct := card_sdiff_add_card_eq_card pc
  obtain ⟨Y,yc,cy⟩ := exists_subset_card_eq (show r≤(C \ P).card by omega)
  have dis : Disjoint P Y := Finset.disjoint_right.mpr fun _ hy => (mem_sdiff.mp (yc hy)).2
  have sz : (P ∪ Y).card=S.card := by rw [card_union_of_disjoint dis,cy,total]
  refine ⟨Y,fun _ hy => (mem_union.mp (cd (mem_sdiff.mp (yc hy)).1)).resolve_left
    (mem_sdiff.mp (yc hy)).2,cy,dis,?_⟩
  apply (profile A _ _).mpr
  intro B sub _
  have h := hall B (sub.trans (union_subset pc (yc.trans sdiff_subset)))
  have dec := card_sdiff_add_card_inter S (B.biUnion (out A S))
  have inc : B.biUnion (out A S) ⊆ S := by
    intro x hx
    obtain ⟨_,_,hz⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hz).1
  rw [inter_eq_right.mpr inc] at dec
  omega

/- Robust on the retained side only. Every matching of the new parents
    into S leaves enough admissible sites for the old parents. -/
omit [Fintype V] in
theorem reserveHall (P D S : Finset V) (dis : Disjoint P D)
    (ct : P.card+D.card=S.card) (good : Safe A P S) (ok : HallOn (out A S) D) :
    Safe A (P ∪ D) S := by
  rw [profile,card_union_of_disjoint dis]
  intro B sub ne
  by_cases bp : (B ∩ P).Nonempty
  · have bound := (profile A P S).mp good _ inter_subset_right bp
    have le := card_le_card (sdiff_subset_sdiff (Subset.rfl : S ⊆ S)
      (biUnion_subset_biUnion_of_subset_left (out A S) (show B ∩ P ⊆ B from inter_subset_left)))
    have tail : B \ P ⊆ D := fun _ h =>
      (mem_union.mp (sub (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
    have := card_le_card tail
    have := card_sdiff_add_card_inter B P
    omega
  have bd : B ⊆ D := fun _ h => (mem_union.mp (sub h)).resolve_left fun hp =>
    bp ⟨_,mem_inter.mpr ⟨h,hp⟩⟩
  have inc : B.biUnion (out A S) ⊆ S := by
    intro x hx
    obtain ⟨_,_,hz⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hz).1
  have := ok B bd
  have := card_sdiff_add_card_eq_card inc
  omega

omit [Fintype V] in
theorem stableFromRows (P G : Finset V) (witness : N ⊆ P) (all : Covers A N G)
    (rows : ∀ x∈P, x∉N → (G.filter fun y => ¬A x y).card ≤ N.card) :
    Safe A P G := by
  intro B bp I' ig small off
  by_cases live : I'.Nonempty
  · have bn : Disjoint B N := by
      obtain ⟨v,hv⟩ := live
      exact Finset.disjoint_left.mpr fun x hx xn => off x hx v hv (all x xn v (ig hv))
    by_cases ne : B.Nonempty
    · obtain ⟨x,hx⟩ := ne
      have hit := rows x (bp hx) (Finset.disjoint_left.mp bn hx)
      have lim := card_le_card (show I' ⊆ G.filter fun y => ¬A x y from
        fun y hy => mem_filter.mpr ⟨ig hy,off x hx y hy⟩)
      have sum := card_le_card (union_subset bp witness)
      rw [card_union_of_disjoint bn] at sum
      omega
    simpa [not_nonempty_iff_eq_empty.mp ne] using small
  simpa [not_nonempty_iff_eq_empty.mp live] using card_le_card bp

include ori in
theorem Level.joint (st : Level A a u w H X s) (hm : 5≤X.card)
    (thin : Caps A H X (d+1)) (cash : d+3+r≤2*X.card) (px : P ⊆ X) (pr : P.card+r=X.card)
    (pairs : StartPairs A a w X q F J p₀ l₀)
    (inside : univ.image q ⊆ H)
    (selection : ∃ Y ⊆ LightPool A q F P J p₀ l₀ r, Y.card=r ∧ Disjoint P Y ∧
      Safe A (P ∪ Y) (LeftSites a q J)) :
    Placed A a u w := by
  have base := pairs.toBase
  let S := LeftSites a q J
  let Z := Room q F P
  obtain ⟨D,cd,ct,dp,safe⟩ := selection
  let Y := (Repairs J l₀ D).image p₀
  have df (x) (hx : x∈D) (xf : x∈F) : x∈Loose A q F P J p₀ l₀ r :=
    (mem_union.mp (cd hx)).resolve_left (fun z =>
      (mem_sdiff.mp (mem_filter.mp z).1).2 (mem_union_left _ (mem_union_right _ xf)))
  have repair (i) (hi : i∈Repairs J l₀ D) :
      Mobile A q F P r (p₀ i) ∧ Mobile A q F P r (l₀ i) := by
    obtain ⟨ij,ld⟩ := mem_filter.mp hi
    have lf : l₀ i∈F := pairs.exactF.symm ▸ mem_union_right _ (mem_image_of_mem _ ij)
    obtain ⟨j,hj,eq⟩ := mem_image.mp (df _ ld lf)
    have := pairs.li (mem_filter.mp hj).1 ij eq
    subst j
    exact (mem_filter.mp hj).2
  have sub : (Repairs J l₀ D).image l₀ ⊆ D \ Z := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨ij,ld⟩ := mem_filter.mp hi
    have lf : l₀ i∈F := pairs.exactF.symm ▸ mem_union_right _ (mem_image_of_mem _ ij)
    exact mem_sdiff.mpr ⟨ld,fun hit => (mem_sdiff.mp hit).2
      (mem_union_left _ (mem_union_right _ lf))⟩
  have cnt : (D ∩ Z).card + Y.card ≤ r := by
    have cmp := card_le_card sub
    rw [card_image_of_injOn (pairs.li.mono (show (↑(Repairs J l₀ D) : Set (Fin t)) ⊆ ↑J
      from fun _ hi => (mem_filter.mp hi).1))] at cmp
    have bound : Y.card ≤ (Repairs J l₀ D).card := card_image_le
    have := card_sdiff_add_card_inter D Z
    omega
  have use (v) (hv : v∈D) : v∈Z ∨ v∈F := by
    rcases mem_union.mp (cd hv) with a'|l
    · exact Or.inl (mem_filter.mp a').1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp l
    exact Or.inr (pairs.exactF.symm ▸ mem_union_right _ (mem_image_of_mem _ (mem_filter.mp hi).1))
  have size : (P ∪ D).card=X.card := by rw [card_union_of_disjoint dp,ct,pr]
  have old (x) (hx : x∈P) : P.card+2*r ≤ (out A Z x).card := by
    have need := Level.markRange A ori st thin px base.path base.cost (px hx)
    have := st.bill
    have := st.mt
    unfold Z
    omega
  have leaves : HallOn (out A (Z \ D)) ((P ∪ D) ∪ Y) := by
    apply sharpHall A ori cnt ct old
    intro x hx
    rcases mem_union.mp hx with d'|y
    · rcases mem_union.mp (cd d') with z|l
      · exact Or.inr ⟨mem_inter.mpr ⟨d',(mem_filter.mp z).1⟩,(mem_filter.mp z).2⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp l
      exact Or.inl (mem_filter.mp hi).2.2
    obtain ⟨i,hi,rfl⟩ := mem_image.mp y
    exact Or.inl (repair i hi).1
  obtain ⟨f,fi,edges⟩ := assign _ _ leaves (q ⟨0,by have := st.hc;omega⟩)
  have ed (v) (hv : v∈P ∪ D) := edges v (mem_union_left Y hv)
  obtain ⟨W,subW,off,repaired⟩ := StartPairs.rebuild A pairs st.onto px D
    (fun x hx xf => by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (df _ hx xf)
      exact mem_image_of_mem _ (mem_filter.mp hi).1) f fi
    (fun x hx => mem_filter.mp (edges x hx))
  have loc (x) (hx : x∈P ∪ D) := mem_sdiff.mp (mem_filter.mp (ed x hx)).1
  have valid : Fleet A (P ∪ D) f := by
    refine ⟨fi.mono (show (↑(P ∪ D) : Set V) ⊆ ↑((P ∪ D) ∪ Y) from fun _ h => mem_union_left _ h),Finset.disjoint_left.mpr ?_,fun x hx => (mem_filter.mp (ed x hx)).2⟩
    intro y hy hit
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hit
    exact (mem_sdiff.mp (loc x hx).1).2
      (mem_union_right _ ((mem_union.mp hy).resolve_right (loc x hx).2))
  let g : Fin 0 → V := Fin.elim0
  have plain : Ends A q u g := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have add := restrictedRoute A _ _ f valid safe (q ∘ a) (base.path.1.comp st.inj)
    (univ \ J) (fun _ hi => mem_image_of_mem _ hi)
    (by rw [size,base.size]) (q ⟨0,by have := st.hc;omega⟩)
  rw [←show Duties w = (fun _ => 1) from ones w st.onto] at add
  have free : Support (P ∪ D) f ⊆ Rest q g := by
    intro v hv
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
    rcases mem_union.mp h with onq|bad
    · rcases mem_union.mp hv with par|leaf
      · rcases mem_union.mp par with hp|hd
        · exact Finset.disjoint_left.mp st.paid.1 (px hp) (inside onq)
        rcases use _ hd with z|vf
        · exact (mem_sdiff.mp z).2 (mem_union_left _ (mem_union_left _ onq))
        exact (mem_sdiff.mp (mem_sdiff.mp (base.sub vf)).1).2 (mem_union_left _ onq)
      obtain ⟨x,hx,rfl⟩ := mem_image.mp leaf
      exact (mem_sdiff.mp (loc x hx).1).2 (mem_union_left _ (mem_union_left _ onq))
    obtain ⟨i,_,_⟩ := mem_image.mp bad
    exact Fin.elim0 i
  exact realize A q base.path a u w g plain (combine A _ _ _ _ _ J (univ \ J)
    repaired add subW free off (by ext;simp))

include ori in
theorem Level.byRank (st : Level A a u w H X s) (hm : 5≤X.card)
    (thin : Caps A H X (d+1)) (cash : d+3+r≤2*X.card) (px : P ⊆ X) (pr : P.card+r=X.card)
    (pairs : StartPairs A a w X q F J p₀ l₀)
    (inside : univ.image q ⊆ H)
    (kept : HallOn (out A (LeftSites a q J)) P)
    (high : X.card ≤ Dual (out A (LeftSites a q J)) (P ∪ LightPool A q F P J p₀ l₀ r)) :
    Placed A a u w := by
  have sz : (LeftSites a q J).card=X.card :=
    (card_image_of_injective _ (pairs.path.1.comp st.inj)).trans pairs.size
  exact Level.joint A ori st hm thin cash px pr pairs inside
    ((retainIff A _ _ _ (pr.trans sz.symm)).mpr ⟨kept,sz.le.trans high⟩)

include ori in
theorem Level.robust (st : Level A a u w H X s) (hm : 5≤X.card)
    (thin : Caps A H X (d+1)) (cash : d+3+r≤2*X.card) (px : P ⊆ X) (pr : P.card+r=X.card)
    (pairs : StartPairs A a w X q F J p₀ l₀)
    (inside : univ.image q ⊆ H) (good : Safe A P (LeftSites a q J))
    (high : r ≤ Dual (out A (LeftSites a q J)) (LightPool A q F P J p₀ l₀ r)) :
    Placed A a u w := by
  have base := pairs.toBase
  let S := LeftSites a q J
  let Z := Room q F P
  obtain ⟨C,cd,_,ok,eq⟩ := fullRank (out A S) (LightPool A q F P J p₀ l₀ r) ∅ (empty_subset _)
    (by intro B sub; simp [subset_empty.mp sub])
  obtain ⟨D,dc,ct⟩ := exists_subset_card_eq (high.trans eq.ge)
  have dp : Disjoint P D := by
    refine Finset.disjoint_left.mpr ?_
    intro x xp xd
    rcases mem_union.mp (cd (dc xd)) with h|h
    · exact (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_union_right _ xp)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have used : l₀ i∈F := pairs.exactF.symm ▸ mem_union_right _ (mem_image_of_mem _ (mem_filter.mp hi).1)
    exact (mem_sdiff.mp (base.sub used)).2 (px xp)
  have ss : S.card=X.card := (card_image_of_injective _ (base.path.1.comp st.inj)).trans base.size
  apply Level.joint A ori st hm thin cash px pr pairs inside
  exact ⟨D,dc.trans cd,ct,dp,reserveHall A P D S dp (by omega) good (fun B bc => ok B (bc.trans dc))⟩

/-- Actual residual sites. The donor set depends on the chosen path and support. -/
noncomputable def OpenZone (a : Fin t → Fin c) (w : Fin t → Fin t)
    (H X P : Finset V) (r : ℕ) :=
  H.filter fun y =>
    ∃ (q : Fin c → V) (F : Finset V) (J : Finset (Fin t)) (p l : Fin t → V), StartPairs A a w X q F J p l ∧
      univ.image q ⊆ H ∧ y∈LeftSites a q J ∧
      (Incoming A (LightPool A q F P J p l r) y).card < r

include ori in
theorem Level.openBlock (st : Level A a u w H X s)
    (thin : Caps A H X (d+1)) (cash : d+3+r≤2*X.card) (no : ¬Placed A a u w) (g : BlockSet X M r)
    (pairs : StartPairs A a w X q F J p₀ l₀) (inside : univ.image q ⊆ G) (gh : G ⊆ H) (good : Safe A (X \ M) G) :
    ∃ B ⊆ LeftSites a q J, B ⊆ OpenZone A a w G X (X \ M) r ∧
      (X \ M).card+(Feed A (LightPool A q F (X \ M) J p₀ l₀ r) B).card < B.card := by
  have base := pairs.toBase
  let P := X \ M
  let D := LightPool A q F P J p₀ l₀ r
  have safe : Safe A (X \ M) (LeftSites a q J) := by
    intro B bx T ts
    apply good B bx T
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp (ts hv)
    exact inside (mem_image_of_mem q (mem_univ (a i)))
  have low : Dual (out A (LeftSites a q J)) D < r :=
    lt_of_not_ge fun hi => no (Level.robust A ori st g.big thin cash sdiff_subset g.count pairs (inside.trans gh) safe hi)
  obtain ⟨U,_,T,ts,lim,hit⟩ := Duo.cut A _ _ low
  let B := LeftSites a q J \ T
  have seen (v) (hv : v∈B) : Incoming A D v ⊆ U := by
    intro x hx
    obtain ⟨xd,ed⟩ := mem_filter.mp hx
    obtain ⟨vs,vt⟩ := mem_sdiff.mp hv
    exact (hit x xd v vs ed).resolve_right vt
  have funion : Feed A D B ⊆ U := by
    intro x hx
    obtain ⟨xd,v,hv,ed⟩ := mem_filter.mp hx
    exact seen v hv (mem_filter.mpr ⟨xd,ed⟩)
  have sz : B.card+T.card=X.card :=
    (card_sdiff_add_card_eq_card ts).trans
      ((card_image_of_injective _ (base.path.1.comp st.inj)).trans base.size)
  refine ⟨B,sdiff_subset,?_,by have := card_le_card funion;have := g.count;unfold D P at *;omega⟩
  intro v hv
  have vs := (mem_sdiff.mp hv).1
  have on : v∈univ.image q := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp vs
    exact mem_image_of_mem q (mem_univ _)
  exact mem_filter.mpr ⟨inside on,q,F,J,p₀,l₀,pairs,inside,vs,
    (card_le_card (seen v hv)).trans_lt (by omega)⟩

/- In the range calculation, v itself is already in the palette
   of its non-neighbours. This saves the sixth colour. -/
include ori in
theorem Level.openRange (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+2*r+2*NeedRow r≤3*X.card) (g : BlockSet X M r) (hv : v∈OpenZone A a w G X (X \ M) r) :
    c+2*(t-X.card)+2*r ≤ (out A univ v).card := by
  obtain ⟨_,q,F,J,p,l,pairs,_,vs,low⟩ := mem_filter.mp hv
  have base := pairs.toBase
  let P := X \ M
  let K := Room q F P
  let D := LightField A q F P r
  let T := K.filter fun z => (out A K z).card < NeedRow r
  have pos := g.pos
  have npos : 0<NeedRow r := by unfold NeedRow;omega
  have deg (x) (hx : x∈T) : (out A T x).card < NeedRow r :=
    lt_of_le_of_lt (card_le_card (filter_subset_filter _ (show T ⊆ K from filter_subset _ _)))
      (mem_filter.mp hx).2
  have sparse := colorCost A T (sparseContact A ori T (m:=NeedRow r) npos deg)
    (fun x e => ori x x e e)
  have vq : v∈univ.image q := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp vs
    exact mem_image_of_mem q (mem_univ _)
  have vk : v∉K := fun h => (mem_sdiff.mp h).2 (mem_union_left _ (mem_union_left _ vq))
  let L := univ.image q ∪ F ∪ P
  have vl : v∈L := mem_union_left _ (mem_union_left _ vq)
  have fee := paintUnion A _ _ (paintUnion A _ _ (paySet A ori (L.erase v)) sparse)
    (paintUnion A _ _ (share A K v (thin v K vk) (fun e => ori _ _ e e)) (paintUnion A _ _ (paySet A ori (Incoming A D v))
      (paySet A ori (out A univ v))))
  have cover : univ ⊆ (L.erase v ∪ T) ∪ (insert v (Blank A K v) ∪ (Incoming A D v ∪ out A univ v)) := by
    intro z hz
    by_cases zv : z=v
    · subst z;exact mem_union_right _ (mem_union_left _ (mem_insert_self _ _))
    by_cases zl : z∈L
    · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨zv,zl⟩))
    have zk : z∈K := mem_sdiff.mpr ⟨hz,zl⟩
    by_cases zt : z∈T
    · exact mem_union_left _ (mem_union_right _ zt)
    apply mem_union_right
    by_cases ed : A v z
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,ed⟩))
    by_cases rev : A z v
    · have zd : z∈D := mem_filter.mpr ⟨zk,le_of_not_gt fun h => zt (mem_filter.mpr ⟨zk,h⟩)⟩
      exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨zd,rev⟩))
    exact mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨zk,ed,rev⟩))
  have lc : L.card ≤ c+2*(t-X.card)+P.card := by
    have := card_union_le (univ.image q) F
    have eq : (univ.image q).card=c := by rw [card_image_of_injective _ base.path.1];simp
    have := base.cost
    apply (card_union_le _ _).trans
    omega
  have inc : Incoming A D v ⊆ Incoming A (LightPool A q F P J p l r) v :=
    filter_subset_filter _ subset_union_left
  have limit := (card_le_card inc).trans_lt low
  have ct : P.card+r=X.card := g.count
  have := st.mt
  have := card_erase_add_one vl
  by_contra! few
  exact impossible A (paySubset A _ _ cover fee le_rfl) (by omega) st.chi

include ori in
theorem Level.openOmit (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (g : BlockSet X M r) (base : Base A a w X q F J)
    (inside : univ.image q ⊆ H) :
    M ⊆ LightField A q F (X \ M) r := by
  intro x hx
  have hx' := g.sub hx
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩
  · intro hit
    rcases mem_union.mp hit with h|h
    · rcases mem_union.mp h with onq|used
      · exact Finset.disjoint_left.mp st.paid.1 hx' (inside onq)
      exact (mem_sdiff.mp (base.sub used)).2 hx'
    exact (mem_sdiff.mp h).2 hx
  have := Level.markRange A ori st (Level.localCaps A st thin)
    (P:=X \ M) sdiff_subset base.path base.cost hx'
  have := st.bill
  have := st.mt
  have := g.half
  have := g.big
  unfold NeedRow
  omega

include ori in
theorem Level.openMiss (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (g : BlockSet X M r) (gh : G ⊆ H) (hv : v∈OpenZone A a w G X (X \ M) r) :
    ∃ x∈M, ¬A x v := by
  obtain ⟨_,q,F,J,p,l,pairs,inside,_,low⟩ := mem_filter.mp hv
  have sub := Level.openOmit A ori st thin cash g pairs.toBase (inside.trans gh)
  by_contra! all
  have sm := card_le_card (show M ⊆ Incoming A (LightPool A q F (X \ M) J p l r) v from
    fun x hx => mem_filter.mpr ⟨mem_union_left _ (sub hx),all x hx⟩)
  exact low.not_ge (g.size ▸ sm)

include ori in
theorem Level.openMove (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+2*r+2*NeedRow r≤3*X.card) (h : BlockSet X N r)
    (ih : I ⊆ H) (apart : Disjoint G (OpenZone A a w I X (X \ N) r))
    (base : Base A a w X q F J)
    (inside : univ.image q ⊆ G)
    {y : V} (hot : y∈OpenZone A a w I X (X \ N) r) :
    y∉univ.image q ∧ y∉X \ M ∧ Mobile A q F (X \ M) r y := by
  have yh := ih (mem_filter.mp hot).1
  have away : y∉univ.image q := fun yq => Finset.disjoint_left.mp apart (inside yq) hot
  let P := X \ M
  refine ⟨away,fun xp => Finset.disjoint_left.mp st.paid.1 (mem_sdiff.mp xp).1 yh,?_⟩
  have lim := Level.openRange A ori st thin slack h hot
  have diff := countOut A (Z:=univ) (T:=univ.image q ∪ F ∪ P) (x:=y)
  have inc : out A univ y ∩ (univ.image q ∪ F ∪ P) ⊆ univ.image q ∪ F := by
    intro z hz
    obtain ⟨ed,occ⟩ := mem_inter.mp hz
    exact (mem_union.mp occ).resolve_right fun xp =>
      st.back z (mem_sdiff.mp xp).1 y yh (mem_filter.mp ed).2
  have := card_le_card inc
  have := card_union_le (univ.image q) F
  have := base.cost
  have eq : (univ.image q).card=c := by rw [card_image_of_injective _ base.path.1];simp
  unfold Mobile Room
  unfold P at *
  omega

/- An incoming donor and an incoming omitted mark cannot be the same vertex. -/
include ori in
theorem Level.openIn (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card) (g : BlockSet X M r) (h : BlockSet X N r)
    (gh : G ⊆ H) (ih : I ⊆ H) (sep : Disjoint G (OpenZone A a w I X (X \ N) r))
    (hv : v∈OpenZone A a w G X (X \ M) r) :
    (Incoming A (OpenZone A a w I X (X \ N) r) v).card + (Incoming A M v).card
      < r+(t-X.card) := by
  obtain ⟨_,q,F,J,p,l,pairs,inside,_,low⟩ := mem_filter.mp hv
  let P := X \ M
  let L := OpenZone A a w I X (X \ N) r
  let D := LightPool A q F P J p l r
  let loss := fun i => if p i∈L then p i else l i
  have mobile (y) (hy : y∈L) := Level.openMove A ori (M:=M) st thin slack h ih sep pairs.toBase inside hy
  have across (y) (hy : y∈L) (avoid : y∉J.image loss) : y∈D := by
    by_cases yf : y∈F
    · apply mem_union_right
      rw [pairs.exactF] at yf
      rcases mem_union.mp yf with par|leaf
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp par
        exact (avoid (mem_image.mpr ⟨i,hi,by simp [loss,hy]⟩)).elim
      obtain ⟨i,hi,rfl⟩ := mem_image.mp leaf
      have live : p i∈L := by
        by_contra out
        exact avoid (mem_image.mpr ⟨i,hi,by simp [loss,out]⟩)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(mobile _ live).2.2,(mobile _ hy).2.2⟩,rfl⟩
    have all := mobile _ hy
    apply mem_union_left
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun hit =>
      (mem_union.mp hit).elim (fun occ => (mem_union.mp occ).elim all.1 yf) all.2.1⟩,
        (show NeedRow r ≤ 2*r by unfold NeedRow;omega).trans all.2.2⟩
  have sub := Level.openOmit A ori st thin cash g pairs.toBase (inside.trans gh)
  let U := Incoming A (OpenZone A a w I X (X \ N) r) v
  let W := Incoming A M v
  have apart : Disjoint U W := Finset.disjoint_left.mpr fun x hx xm =>
    Finset.disjoint_left.mp st.paid.1 (g.sub (mem_filter.mp xm).1)
      (ih (mem_filter.mp (mem_filter.mp hx).1).1)
  have inc : U ∪ W ⊆ Incoming A D v ∪ J.image loss := by
    intro y hy
    by_cases yf : y∈J.image loss
    · exact mem_union_right _ yf
    apply mem_union_left
    rcases mem_union.mp hy with u'|w'
    · exact mem_filter.mpr ⟨across _ (mem_filter.mp u').1 yf,(mem_filter.mp u').2⟩
    exact mem_filter.mpr ⟨mem_union_left _ (sub (mem_filter.mp w').1),(mem_filter.mp w').2⟩
  have cmp := (card_le_card inc).trans (card_union_le _ _)
  rw [card_union_of_disjoint apart] at cmp
  have cnt := card_sdiff_add_card_eq_card (subset_univ J)
  rw [pairs.size,card_univ,Fintype.card_fin] at cnt
  have fee : (J.image loss).card ≤ t-X.card := card_image_le.trans (by omega)
  exact cmp.trans_lt (Nat.add_lt_add_of_lt_of_le low fee)

/- The cover need not include all of the hot zone. A deficient set
   has strictly more vertices than the number of retained marks. -/
include ori in
theorem Level.openCut (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (no : ¬Placed A a u w) (g : BlockSet X M r)
    (gh : G ⊆ H) (good : Safe A (X \ M) G) (rows : Paint A ((X \ M) ∪ (H \ G)) e)
    {E : Finset V} (skip : Skip A M E (X \ M).card)
    (zone : Paint A (M ∪ (OpenZone A a w G X (X \ M) r \ E)) n) :
    2*(c+2*t)-2 < c+(s-X.card)+e+n := by
  obtain ⟨_,j,cap,bill⟩ := st.paid
  have all := paintUnion A _ _ (paintUnion A _ _ bill rows) zone
  by_contra! small
  obtain ⟨p,path,off⟩ := freshPath A ori _ all st.hc
    (le_trans (by exact_mod_cast (show c+(j+e+n)≤2*(c+2*t)-2 by omega))
      st.chi)
  have inside : univ.image p ⊆ G := by
    intro v hv
    have safe := Finset.disjoint_left.mp off hv
    have vm : v∉M := fun h => safe (mem_union_right _ (mem_union_left _ h))
    have vh : v∈H := by
      by_contra out
      apply safe
      apply mem_union_left
      by_cases vx : v∈X
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨vx,vm⟩))
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,out⟩,vx⟩)
    by_contra absent
    exact safe (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨vh,absent⟩))))
  obtain ⟨J,ct,F,sub,fc,old⟩ := trimFirst A st.onto st.mt st.ready path X rfl
  have base : Base A a w X p F J := ⟨path,ct,sub,fc,old⟩
  obtain ⟨p₁,l₁,pairs⟩ := Base.name A base st.onto
  obtain ⟨B,bs,bz,more⟩ := Level.openBlock A ori st (Level.localCaps A st thin) cash no g
    pairs inside gh good
  suffices sub : B ⊆ E by
    have om := Level.openOmit A ori st thin cash g base (inside.trans gh)
    have inc : Feed A M B ⊆ Feed A (LightPool A p F (X \ M) J p₁ l₁ r) B := by
      intro x hx
      exact mem_filter.mpr ⟨mem_union_left _ (om (mem_filter.mp hx).1),(mem_filter.mp hx).2⟩
    have := skip _ sub
    have := card_le_card inc
    omega
  intro v hv
  by_contra miss
  obtain ⟨i,_,eq⟩ := mem_image.mp (bs hv)
  have on : v∈univ.image p := mem_image.mpr ⟨_,mem_univ (a i),eq⟩
  exact Finset.disjoint_left.mp off on (mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨bz hv,miss⟩)))


/- The charge of an admissible region can be supplied independently of
   the omitted parents. Only actual donor collisions have to be excluded. -/
structure Window (H X M G : Finset V) (e : ℕ) : Prop where
  sub : G ⊆ H
  safe : Safe A (X \ M) G
  cost : Paint A ((X \ M) ∪ (H \ G)) e

def Enough (d t m r e : ℕ) :=
  let L := r+(t-m)-1
  e+max r L+(d+1)+(L-(m-r))+2 ≤ 2*t+2*m

include ori in
theorem Level.openCompare (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card)
    (g : BlockSet X M r) (h : BlockSet X N r)
    (g₁ : Window A H X M G e) (g₂ : Window A H X N I e)
    (sep : Disjoint G (OpenZone A a w I X (X \ N) r))
    (revsep : Disjoint I (OpenZone A a w G X (X \ M) r)) (fit : Enough d t X.card r e)
    (size : (OpenZone A a w I X (X \ N) r).card ≤ (OpenZone A a w G X (X \ M) r).card) :
    Placed A a u w := by
  by_contra no
  let U := OpenZone A a w G X (X \ M) r
  let W := OpenZone A a w I X (X \ N) r
  let L := r+(t-X.card)-1
  have hm := g.big
  have bill := st.bill
  have mt := st.mt
  simp only [Enough] at fit
  have sub (y) (hy : y∈W) := g₂.sub (mem_filter.mp hy).1
  have live : U.Nonempty := by
    by_contra empty
    have col : Paint A (M ∪ (U \ ∅)) r := by
      rw [not_nonempty_iff_eq_empty.mp empty,sdiff_empty,union_empty,←g.size]
      exact paySet A ori M
    have cost := Level.openCut A ori st thin cash no g g₁.sub g₁.safe g₁.cost (E:=∅) (smallSkip A (by simp)) col
    omega
  obtain ⟨v,hv,num,col⟩ := tintRow A ori U W N live size
    (fun x hx y hy => st.back x (h.sub hx) y (sub y hy))
    (l:=max r L) (h.size.le.trans (le_max_left _ _)) (by
      intro y hy
      have inc := Level.openIn A ori st thin cash slack h g g₂.sub g₁.sub revsep hy
      exact le_trans (Nat.le_sub_one_of_lt inc) (le_max_right _ _))
  have blank := thin v W (fun vw => Finset.disjoint_left.mp sep (mem_filter.mp hv).1 vw)
  have inc := Level.openIn A ori st thin cash slack g h g₁.sub g₂.sub sep hv
  obtain ⟨E,skip,pay⟩ := trimRow A ori W N v (X \ N).card (Nat.zero_le _) col blank
  have cost := Level.openCut A ori st thin cash no h g₂.sub g₂.safe g₂.cost skip pay
  rw [card_sdiff_of_subset h.sub,h.size] at cost
  unfold L W at cost
  omega

include ori in
theorem Level.windows (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card)
    (g : BlockSet X M r) (h : BlockSet X N r)
    (g₁ : Window A H X M G e) (g₂ : Window A H X N I e)
    (sep : Disjoint G (OpenZone A a w I X (X \ N) r))
    (revsep : Disjoint I (OpenZone A a w G X (X \ M) r))
    (fit : Enough d t X.card r e) : Placed A a u w := by
  rcases le_total (OpenZone A a w I X (X \ N) r).card (OpenZone A a w G X (X \ M) r).card with sz|sz
  · exact Level.openCompare A ori st thin cash slack g h g₁ g₂ sep revsep fit sz
  exact Level.openCompare A ori st thin cash slack h g g₂ g₁ revsep sep fit sz

include ori in
theorem Level.crossWindow (st : Level A a u w H X s) (thin : LocalCap A d)
    (g : BlockSet X M r) (j : BlockSet X N r) (mn : Disjoint M N)
    (rows : ∀ x∈X \ M, x∉N → (Blank A (Sends A H N) x).card ≤ r) :
    Window A H X M (Sends A H N) ((d+1)*r+(X.card-2*r)) := by
  have inP : N ⊆ X \ M := fun _ hx => mem_sdiff.mpr ⟨j.sub hx,Finset.disjoint_right.mp mn hx⟩
  refine ⟨filter_subset _ _,stableFromRows A _ _ inP (fun x hx _ hy => (mem_filter.mp hy).2 x hx) ?_,?_⟩
  · intro x xp xn
    rw [j.size]
    refine le_trans (card_le_card ?_) (rows x xp xn)
    intro y hy
    obtain ⟨hs,miss⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hs,miss,st.back x (mem_sdiff.mp xp).1 _ (mem_filter.mp hs).1⟩
  have bill := sharedUnion A ori H N (e:=d) (fun x hx => Level.localCaps A st thin x (j.sub hx))
  rw [j.size] at bill
  have sz := card_sdiff_add_card_eq_card inP
  have := g.count
  have := j.size
  refine paySubset A _ _ ?_ (paintUnion A _ _ bill (paySet A ori ((X \ M) \ N))) (by omega)
  intro v hv
  rcases mem_union.mp hv with xp|off
  · by_cases vn : v∈N
    · exact mem_union_left _ (mem_biUnion.mpr ⟨v,vn,mem_insert_self _ _⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨xp,vn⟩)
  obtain ⟨vh,absent⟩ := mem_sdiff.mp off
  have some : ¬ ∀ x∈N,A x v := fun hit => absent (mem_filter.mpr ⟨vh,hit⟩)
  push Not at some
  obtain ⟨x,hx,lost⟩ := some
  exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_insert_of_mem
    (mem_filter.mpr ⟨vh,lost,st.back x (j.sub hx) v vh⟩)⟩)

include ori in
theorem Level.separate (st : Level A a u w H X s) (thin : LocalCap A d)
    (cash : d+3+r≤2*X.card) (g : BlockSet X M r) (ih : I ⊆ H) :
    Disjoint (Sends A H M) (OpenZone A a w I X (X \ M) r) := by
  refine Finset.disjoint_left.mpr ?_
  intro y hy hot
  obtain ⟨x,hx,miss⟩ := Level.openMiss A ori st thin cash g ih hot
  exact miss ((mem_filter.mp hy).2 x hx)

include ori in
theorem Level.rebate (st : Level A a u w H X s) (thin : LocalCap A d)
    (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card)
    (g : BlockSet X M r) (j : BlockSet X N r) (mn : Disjoint M N)
    (rows : ∀ x∈X, x∉M → x∉N →
      (Blank A (Sends A H M) x).card ≤ r ∧ (Blank A (Sends A H N) x).card ≤ r)
    (fit : Enough d t X.card r ((d+1)*r+(X.card-2*r))) : Placed A a u w := by
  have first := Level.crossWindow A ori st thin g j mn
    (fun x hx xn => (rows x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 xn).2)
  have second := Level.crossWindow A ori st thin j g mn.symm
    (fun x hx xm => (rows x (mem_sdiff.mp hx).1 xm (mem_sdiff.mp hx).2).1)
  exact Level.windows A ori st thin cash slack g j first second
    (Level.separate A ori st thin cash j second.sub)
    (Level.separate A ori st thin cash g first.sub) fit

include ori in
theorem Level.shortRows (st : Level A a u w H X s) (thin : LocalCap A d)
    (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card)
    (hm : 5≤X.card) (pos : 0<r) (half : 2*r≤X.card)
    (many : X.card-2*r ≤ (X.filter fun x => (Blank A H x).card ≤ r).card)
    (fit : Enough d t X.card r ((d+1)*r+(X.card-2*r))) : Placed A a u w := by
  obtain ⟨T,ts,ct⟩ := exists_subset_card_eq many
  have tx := ts.trans (filter_subset _ _)
  have := card_sdiff_add_card_eq_card tx
  obtain ⟨M,mx,cm⟩ := exists_subset_card_eq (show r≤(X \ T).card by omega)
  let N := (X \ T) \ M
  have mn : Disjoint M N := Finset.disjoint_right.mpr fun _ hx => (mem_sdiff.mp hx).2
  have cn : N.card=r := by unfold N;rw [card_sdiff_of_subset mx];omega
  have g : BlockSet X M r := ⟨mx.trans sdiff_subset,cm,pos,half,hm⟩
  have j : BlockSet X N r := ⟨sdiff_subset.trans sdiff_subset,cn,pos,half,hm⟩
  refine Level.rebate A ori st thin cash slack g j mn ?_ fit
  intro x hx xm xn
  have xt : x∈T := by
    by_contra outside
    exact xn (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,outside⟩,xm⟩)
  have le (L : Finset V) : (Blank A (Sends A H L) x).card ≤ r :=
    le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) (mem_filter.mp (ts xt)).2
  exact ⟨le M,le N⟩

/- For either parity only three or four short rows are needed.
   In particular b=0 is allowed. -/
include ori in
theorem Level.sevenRebate (st : Level A a u w H X s) (thin : LocalCap A 6)
    (big : 9≤X.card)
    (many : X.card-2*((X.card-3)/2) ≤ (X.filter fun x => (Blank A H x).card ≤ (X.card-3)/2).card) :
    Placed A a u w := by
  have := st.mt
  apply Level.shortRows A ori st thin (r:=(X.card-3)/2) _ _ _ _ _ many <;>
    (try simp only [Enough]) <;> (try unfold NeedRow) <;> omega

/- A common pool can be formed before the set of retained parents is
   chosen. It need not contain the unused marks. -/
theorem poolMono (px : P ⊆ X) :
    LightPool A q F X J p₀ l₀ r ⊆ LightPool A q F P J p₀ l₀ r := by
  have sub : Room q F X ⊆ Room q F P :=
    sdiff_subset_sdiff Subset.rfl (union_subset_union Subset.rfl px)
  have cmp (v) := card_le_card (filter_subset_filter (A v) sub)
  intro v hv
  rcases mem_union.mp hv with light|loose
  · obtain ⟨z,hi⟩ := mem_filter.mp light
    exact mem_union_left _ (mem_filter.mpr ⟨sub z,hi.trans (cmp v)⟩)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp loose
  obtain ⟨ij,p,l⟩ := mem_filter.mp hi
  exact mem_union_right _ (mem_image.mpr
    ⟨i,mem_filter.mpr ⟨ij,le_trans p (cmp _),le_trans l (cmp _)⟩,rfl⟩)

include ori in
theorem Level.adaptive (st : Level A a u w H X s) (hm : 5≤X.card)
    (thin : Caps A H X (d+1)) (cash : d+3+r≤2*X.card) (lim : r≤X.card)
    (pairs : StartPairs A a w X q F J p₀ l₀) (inside : univ.image q ⊆ H)
    (kept : X.card-r ≤ Dual (out A (LeftSites a q J)) X)
    (high : X.card ≤ Dual (out A (LeftSites a q J)) (X ∪ LightPool A q F X J p₀ l₀ r)) :
    Placed A a u w := by
  let S := LeftSites a q J
  let L := LightPool A q F X J p₀ l₀ r
  obtain ⟨C,cx,_,ok,eq⟩ := fullRank (out A S) X ∅ (empty_subset _)
    (by intro B sub; simp [subset_empty.mp sub])
  obtain ⟨P,pc,ct⟩ := exists_subset_card_eq (kept.trans eq.ge)
  have px := pc.trans cx
  have pr : P.card+r=X.card := by omega
  refine Level.byRank A ori st hm thin cash px pr pairs inside (fun B bp => ok B (bp.trans pc)) ?_
  have inc : X ∪ L ⊆ P ∪ LightPool A q F P J p₀ l₀ r := by
    intro v hv
    rcases mem_union.mp hv with vx|vl
    · by_cases vp : v∈P
      · exact mem_union_left _ vp
      apply mem_union_right
      apply mem_union_left
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩
      · intro hit
        rcases mem_union.mp hit with rest|par
        · rcases mem_union.mp rest with onq|used
          · exact Finset.disjoint_left.mp st.paid.1 vx (inside onq)
          exact (mem_sdiff.mp (pairs.sub used)).2 vx
        exact vp par
      have := Level.markRange A ori st thin px pairs.path pairs.cost vx
      have := st.bill
      have := st.mt
      unfold NeedRow
      omega
    exact mem_union_right _ (poolMono A px vl)
  obtain ⟨W,wl,_,hall,sz⟩ := fullRank (out A S) (X ∪ L) ∅ (empty_subset _)
    (by intro B sub; simp [subset_empty.mp sub])
  exact le_trans (high.trans sz.ge) (independentBound _ _ W (wl.trans inc) hall)

/- In the first case m=t we need just an arbitrary path in H. -/
include ori in
theorem Level.emptyStart (st : Level A a u w H X s) (hm : 5≤X.card) (empty : X.card=t)
    (thin : Caps A H X (d+1)) (cash : d+3+r≤2*X.card) (lim : r≤X.card)
    (path : Path A q) (inside : univ.image q ⊆ H)
    (kept : t-r ≤ Dual (out A (Sites a q)) X)
    (high : t ≤ Dual (out A (Sites a q)) (X ∪ LightField A q ∅ X r)) :
    Placed A a u w := by
  obtain ⟨J,ct,F,sub,fc,old⟩ := trimFirst A st.onto st.mt st.ready path X rfl
  have jf := card_sdiff_add_card_eq_card (subset_univ J)
  rw [ct,card_univ,Fintype.card_fin] at jf
  have zj : J=∅ := card_eq_zero.mp (by omega)
  have zf : F=∅ := card_eq_zero.mp (by omega)
  subst J F
  have base : Base A a w X q ∅ ∅ := ⟨path,ct,sub,fc,old⟩
  obtain ⟨p₁,l₁,pairs⟩ := Base.name A base st.onto
  apply Level.adaptive A ori st hm thin cash lim pairs inside
  · simpa [LeftSites,Sites,empty] using kept
  simpa [LeftSites,Sites,LightPool,Loose,empty] using high

/- Necessary size of the residual exceptional set under a cap of seven. -/
include ori in
theorem sevenMany (hc : 1<c) (ht : 39≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A 6) (no : ¬Placed A a u w) :
    ∃ H X s, Level A a u w H X s ∧ t-X.card≤15 ∧
      (Even X.card → t-X.card≤11) ∧
      t-17 ≤ (X.filter fun x => (t-18)/2 < (Blank A H x).card).card := by
  obtain ⟨H,X,s,st,bd,par⟩ := sevenShort A ori hc ht inj onto chi thin no
  refine ⟨H,X,s,st,bd,par,?_⟩
  have fail : (X.filter fun x => (Blank A H x).card ≤ (X.card-3)/2).card < X.card-2*((X.card-3)/2) :=
    lt_of_not_ge fun ok => no (Level.sevenRebate A ori st thin (by omega) ok)
  have sum := card_filter_add_card_filter_not (s:=X) (fun x => (Blank A H x).card ≤ (X.card-3)/2)
  have sub : (X.filter fun x => ¬ (Blank A H x).card ≤ (X.card-3)/2) ⊆
      X.filter fun x => (t-18)/2 < (Blank A H x).card := by
    intro x hx
    obtain ⟨xx,large⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xx,by omega⟩
  have := card_le_card sub
  by_cases e : Even X.card
  · have := par e
    omega
  have odd : X.card%2=1 := by
    by_contra aux
    exact e ⟨X.card/2,by omega⟩
  omega

theorem sevenHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 39≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) 7)
    (few : (univ.filter fun x => (t-18)/2 < (Remote D x).card).card ≤ t-18) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨_,_,sz,_⟩ := sizes T shape (by omega)
  obtain ⟨iso,a',u',w',inj,onto,arcs⟩ := shape
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a' (inj rfl)
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have es (x y) (edge : E.Adj x y) : D.Adj y x := sub _ _ edge
  rw [mirror D] at eq
  rw [←eq,show k=c+2*t by omega] at chi
  have remote (x) (K : Finset V) (off : x∉K) : Blank E.Adj K x ⊆ Remote D x := by
    intro y hy
    obtain ⟨yk,b1,b2⟩ := mem_filter.mp hy
    have ne : x≠y := fun e' => off (e'.symm ▸ yk)
    have hole : ¬(fromRel D.Adj).Adj x y := by
      rw [←eq,fromRel_adj];exact fun h' => h'.2.elim b1 b2
    rw [fromRel_adj] at hole
    exact mem_filter.mpr ⟨mem_univ _,ne.symm,fun g => hole ⟨ne,.inl g⟩,
      fun g => hole ⟨ne,.inr g⟩⟩
  have thin : LocalCap E.Adj 6 := by
    intro x K off
    have color := reversePaint E.Adj es (fun v e' => asym v v e' e') _ (small x)
    exact paySubset E.Adj _ _ (remote x K off) color le_rfl
  have yes : Placed E.Adj a' u' w' := by
    by_contra no
    obtain ⟨H,X,s,st,_,_,many⟩ :=
      sevenMany E.Adj asym (by omega) ht (inj rfl) onto chi thin no
    have upper : (X.filter fun x => (t-18)/2 < (Blank E.Adj H x).card) ⊆
        univ.filter fun x => (t-18)/2 < (Remote D x).card := by
      intro x hx
      obtain ⟨xx,more⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _,more.trans_le
        (card_le_card (remote x H (Finset.disjoint_left.mp st.paid.1 xx)))⟩
    have := card_le_card upper
    omega
  obtain ⟨g,gi,ga⟩ := yes
  exact ⟨g ∘ iso,gi.comp iso.injective,fun x y edge => es _ _ (ga _ _ (arcs _ _ edge))⟩

/- Certificates for the failure of the adaptive strategy on a given path. -/
omit [Fintype V] in
theorem rankWitness (D S : Finset V) (small : Dual (out A S) D < S.card-r) :
    ∃ B ⊆ S, r + (Feed A D B).card < B.card := by
  obtain ⟨U,_,T,ts,lim,hit⟩ := Duo.cut A D S small
  have inc : Feed A D (S \ T) ⊆ U := by
    intro x hx
    obtain ⟨xd,v,hv,ed⟩ := mem_filter.mp hx
    obtain ⟨vs,vt⟩ := mem_sdiff.mp hv
    exact (hit x xd v vs ed).resolve_right vt
  have := card_le_card inc
  have := card_sdiff_add_card_eq_card ts
  exact ⟨S \ T,sdiff_subset,by omega⟩

include ori in
theorem Level.emptyCut (st : Level A a u w H X s) (hm : 5≤X.card) (empty : X.card=t)
    (thin : Caps A H X (d+1)) (cash : d+3+r≤2*X.card) (lim : r≤X.card)
    (path : Path A q) (inside : univ.image q ⊆ H) (no : ¬Placed A a u w) :
    (∃ B ⊆ Sites a q, r+(Feed A X B).card < B.card) ∨
    (∃ B ⊆ Sites a q, (Feed A (X ∪ LightField A q ∅ X r) B).card < B.card) := by
  have ct : (Sites a q).card=t := by
    unfold Sites
    rw [card_image_of_injective _ (path.1.comp st.inj)]
    simp
  by_cases good : t-r ≤ Dual (out A (Sites a q)) X
  · have small : Dual (out A (Sites a q)) (X ∪ LightField A q ∅ X r) < t :=
      lt_of_not_ge fun high => no (Level.emptyStart A ori st hm empty thin cash lim path inside good high)
    right
    have h := rankWitness A (X ∪ LightField A q ∅ X r) (Sites a q) (r:=0) (by simpa [ct] using small)
    simpa using h
  exact Or.inl (rankWitness A _ _ (by rw [ct];exact lt_of_not_ge good))

#print axioms retainIff
#print axioms reserveHall
#print axioms stableFromRows
#print axioms Level.joint
#print axioms Level.byRank
#print axioms Level.robust
#print axioms Level.openBlock
#print axioms Level.openRange
#print axioms Level.openOmit
#print axioms Level.openMiss
#print axioms Level.openMove
#print axioms Level.openIn
#print axioms Level.openCut
#print axioms Level.openCompare
#print axioms Level.windows
#print axioms Level.crossWindow
#print axioms Level.separate
#print axioms Level.rebate
#print axioms Level.shortRows
#print axioms Level.sevenRebate
#print axioms poolMono
#print axioms Level.adaptive
#print axioms Level.emptyStart
#print axioms sevenMany
#print axioms sevenHost
#print axioms rankWitness
#print axioms Level.emptyCut
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
