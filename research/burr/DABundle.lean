import CZBundle
/- Burr P5, DA. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Overlapping lists of missing arcs and comparison of six groups. -/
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
variable {Y U W : Finset V}

/- Pay six colours for each additional mark whose old colour is repeated.
   Any shared absences have already been excluded by the earlier rows. -/
def Charge (H Y : Finset V) := Y ∪ (H \ Sends A H Y)

theorem Level.ordinaryFee (st : Level A a u w H X s) (thin : LocalCap A 6)
    (yx : Y ⊆ X) (asym : ∀ x y, A x y → ¬A y x) :
    Paint A (Charge A H Y) (7*Y.card) := by
  have cost := sharedUnion A asym H Y (e:=6) (fun x hx => Level.localCaps A st thin x (yx hx))
  refine paySubset A _ _ ?_ cost le_rfl
  intro v hv
  rcases mem_union.mp hv with vy|miss
  · exact mem_biUnion.mpr ⟨v,vy,mem_insert_self _ _⟩
  obtain ⟨vh,off⟩ := mem_sdiff.mp miss
  have some : ¬ ∀ x∈Y, A x v := fun hit => off (mem_filter.mpr ⟨vh,hit⟩)
  push Not at some
  obtain ⟨x,hx,lost⟩ := some
  exact mem_biUnion.mpr ⟨x,hx,mem_insert_of_mem (mem_filter.mpr ⟨vh,lost,st.back x (yx hx) v vh⟩)⟩

theorem chargeSplit (H Y U : Finset V) :
    Charge A H (Y ∪ U) ⊆ Charge A H Y ∪ Charge A H U := by
  intro v hv
  rcases mem_union.mp hv with vu|vg
  · exact (mem_union.mp vu).elim (fun h => mem_union_left _ (mem_union_left _ h))
      (fun h => mem_union_right _ (mem_union_left _ h))
  obtain ⟨vh,off⟩ := mem_sdiff.mp vg
  by_cases left : v∈Sends A H Y
  · apply mem_union_right
    apply mem_union_right
    refine mem_sdiff.mpr ⟨vh,fun right => off (mem_filter.mpr ⟨vh,?_⟩)⟩
    intro x hx
    exact (mem_union.mp hx).elim ((mem_filter.mp left).2 x) ((mem_filter.mp right).2 x)
  exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨vh,left⟩))

include ori in
theorem Level.sixFee (st : Level A a u w H X s) (thin : LocalCap A 6)
    (yx : Y ⊆ X) (cheap : Paint A Y n) :
    Paint A (Charge A H Y) (6*Y.card+n) := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases short : Y.card≤n
    · exact paySubset A _ _ Subset.rfl (Level.ordinaryFee A st thin yx ori) (by omega)
    obtain ⟨f,lim,proper⟩ := cheap
    have dup : ¬ Set.InjOn f ↑Y := by
      intro inj
      have bound := card_le_card_of_injOn (s:=Y) (t:=range n) f
        (fun x hx => mem_range.mpr (lim x hx)) inj
      rw [card_range] at bound
      omega
    unfold Set.InjOn at dup
    push Not at dup
    obtain ⟨x,hx,y,hy,same,ne⟩ := dup
    have xx : x∈Y := hx
    have yy : y∈Y := hy
    let Z := Y.erase x
    have sub : Z ⊆ Y := erase_subset _ _
    have yz : y∈Z := mem_erase.mpr ⟨Ne.symm ne,yy⟩
    let G := Sends A H Z
    have xh : x∉H := Finset.disjoint_left.mp st.paid.1 (yx xx)
    have old := ih Z (erase_ssubset xx) (sub.trans yx)
      (paySubset A _ _ sub (show Paint A Y n from ⟨f,lim,proper⟩) le_rfl)
    have off : x∉insert y G := fun h => (mem_insert.mp h).elim ne (fun hit => xh (mem_filter.mp hit).1)
    have part : Paint A (Blank A G x) 6 := by
      refine dropColour A (Blank A G x) y ?_ (fun v hv => (mem_filter.mp (show v∈Sends A H Z from (mem_filter.mp hv).1)).2 y yz)
      refine paySubset A _ _ ?_ (thin x _ off) le_rfl
      intro v hv
      rcases mem_insert.mp hv with rfl|lost
      · exact mem_filter.mpr ⟨mem_insert_self _ _,fun ed => proper x hx _ hy ed same,
          fun ed => proper _ hy x hx ed same.symm⟩
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp lost).1,(mem_filter.mp lost).2⟩
    have extra := share A G x (e:=5) part (fun ed => ori _ _ ed ed)
    have count : Z.card+1=Y.card := card_erase_add_one xx
    refine paySubset A _ _ ?_ (paintUnion A _ _ old extra) (by omega)
    intro v hv
    rcases mem_union.mp hv with vy|bad
    · by_cases ve : v=x
      · exact mem_union_right _ (mem_insert.mpr (.inl ve))
      exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨ve,vy⟩))
    obtain ⟨vh,outside⟩ := mem_sdiff.mp bad
    by_cases vg : v∈G
    · have lost : ¬ A x v := by
        intro ed
        apply outside
        refine mem_filter.mpr ⟨vh,fun z hz => ?_⟩
        by_cases eq : z=x
        · exact eq.symm ▸ ed
        exact (mem_filter.mp vg).2 z (mem_erase.mpr ⟨eq,hz⟩)
      exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨vg,lost,st.back x (yx xx) _ vh⟩))
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨vh,vg⟩))

include ori in
theorem Level.discount (st : Level A a u w H X s) (thin : LocalCap A 6)
    (px : P ⊆ X) (yp : Y ⊆ P) (cheap : Paint A Y n) (save : n+h≤Y.card) :
    Paint A (Charge A H P) (7*P.card-h) := by
  have split := chargeSplit A H Y (P \ Y)
  rw [union_sdiff_of_subset yp] at split
  have := card_sdiff_add_card_eq_card yp
  exact paySubset A _ _ split (paintUnion A _ _ (Level.sixFee A ori st thin (yp.trans px) cheap)
    (Level.ordinaryFee A st thin (sdiff_subset.trans px) ori)) (by omega)


variable {j : ℕ}

include ori in
theorem Level.billedCut (st : Level A a u w H X s) (thin : LocalCap A d)
    (cash : d+3+r≤2*X.card) (no : ¬Placed A a u w) (g : BlockSet X M r)
    (fee : Paint A (Charge A H (X \ M)) e)
    {E : Finset V} (skip : Skip A M E (X \ M).card)
    (zone : Paint A (M ∪ (LightZone A a w H X (X \ M) r \ E)) n) :
    2*(c+2*t)-2 < c+(s-X.card)+e+n := by
  exact Level.openCut A ori st thin cash no g (G:=Sends A H (X \ M))
    (filter_subset _ _) (stableFromRows A _ _ Subset.rfl
      (fun x hx _ hy => (mem_filter.mp hy).2 x hx) (fun _ hx off => (off hx).elim)) fee skip zone

def BillFits (d t m r j e : ℕ) :=
  let L := r+(t-m)-1
  let p := m-r
  j≤r ∧ e+max r L+d+(L-p-j)+2≤2*t+2*m ∧
    (0<j → e+(max r (d+1)+(j-1))+d+(max r L-p)+2≤2*t+2*m)
include ori in
theorem Level.billCompare (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card)
    (g : BlockSet X M r) (h : BlockSet X N r) (mn : Disjoint M N)
    (first : Paint A (Charge A H (X \ M)) e)
    (second : Paint A (Charge A H (X \ N)) e)
    (fit : BillFits d t X.card r j e)
    (size : (LightZone A a w H X (X \ N) r).card ≤ (LightZone A a w H X (X \ M) r).card) :
    Placed A a u w := by
  by_contra no
  let U := LightZone A a w H X (X \ M) r
  let W := LightZone A a w H X (X \ N) r
  let L := r+(t-X.card)-1
  have hm := g.big
  have bill := st.bill
  have mt := st.mt
  obtain ⟨limit,fit,strong⟩ := fit
  have sub (y) (hy : y∈W) := (mem_filter.mp (mem_filter.mp hy).1).1
  have live : U.Nonempty := by
    by_contra empty
    have col : Paint A (M ∪ (U \ ∅)) r := by
      rw [not_nonempty_iff_eq_empty.mp empty,sdiff_empty,union_empty,←g.size]
      exact paySet A ori M
    have cost := Level.billedCut A ori st thin cash no g first (E:=∅) (smallSkip A (by simp)) col
    omega
  obtain ⟨v,hv,num,col⟩ := tintRow A ori U W N live size
    (fun x hx y hy => st.back x (h.sub hx) y (sub y hy))
    (l:=max r L) (h.size.le.trans (le_max_left _ _)) (by
      intro y hy
      have inc := Level.inCap A ori st thin cash slack h g mn.symm hy
      exact le_trans (Nat.le_sub_one_of_lt inc) (le_max_right _ _))
  have blank := Level.freeColour A ori st thin cash g mn hv
  have inc := Level.inCap A ori st thin cash slack g h mn hv
  by_cases high : j ≤ Dual (out A (Incoming A W v)) N
  · obtain ⟨E,skip,pay⟩ := trimRow A ori W N v (X \ N).card high col blank
    have cost := Level.billedCut A ori st thin cash no h second skip pay
    rw [card_sdiff_of_subset h.sub,h.size] at cost
    unfold L W at cost
    omega
  have off : Disjoint N (Incoming A W v) := Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp st.paid.1 (h.sub hx) (sub _ (mem_filter.mp hy).1)
  have cheap := sparseJoin A ori _ _ thin off
    (fun x hx y hy => st.back x (h.sub hx) y (sub _ (mem_filter.mp hy).1))
    (limit.trans h.size.ge) (lt_of_not_ge high)
  obtain ⟨E,skip,pay⟩ := flipRow A ori W N v (X \ N).card cheap blank
  have cost := Level.billedCut A ori st thin cash no h second skip pay
  rw [card_sdiff_of_subset h.sub,h.size] at cost
  have := strong (by omega)
  unfold L at num
  omega

include ori in
theorem Level.savedPair {idx : ℕ} (st : Level A a u w H X s) (thin : LocalCap A 6)
    (g : BlockSet X M r) (j : BlockSet X N r) (mn : Disjoint M N)
    (cash : 9+r≤2*X.card) (slack : 6+2*r+2*NeedRow r≤3*X.card)
    (um : U ⊆ M) (wn : W ⊆ N) (uc : Paint A U n) (wc : Paint A W n)
    (su : n+h≤U.card) (sw : n+h≤W.card)
    (fit : BillFits 6 t X.card r idx (7*(X.card-r)-h)) : Placed A a u w := by
  have win (B Y : Finset V) (z : BlockSet X B r) (yp : Y ⊆ X \ B)
      (yc : Paint A Y n) (size : n+h≤Y.card) :
      Paint A (Charge A H (X \ B)) (7*(X.card-r)-h) := by
    have fee := Level.discount A ori st thin sdiff_subset yp yc size
    rw [card_sdiff_of_subset z.sub,z.size] at fee
    exact fee
  have wm := win M W g (fun _ hx => mem_sdiff.mpr ⟨j.sub (wn hx),Finset.disjoint_right.mp mn (wn hx)⟩) wc sw
  have un := win N U j (fun _ hx => mem_sdiff.mpr ⟨g.sub (um hx),Finset.disjoint_left.mp mn (um hx)⟩) uc su
  rcases le_total (LightZone A a w H X (X \ N) r).card (LightZone A a w H X (X \ M) r).card with sz|sz
  · exact Level.billCompare A ori st thin cash slack g j mn wm un fit sz
  exact Level.billCompare A ori st thin cash slack j g mn.symm un wm fit sz

include ori in
theorem Level.largeOverlap (st : Level A a u w H X s) (thin : LocalCap A 6)
    (hm : 2*n≤X.card) (uy : U ⊆ X) (wy : W ⊆ X) (off : Disjoint U W)
    (uc : Paint A U 7) (wc : Paint A W 7) (su : U.card=n) (sw : W.card=n)
    (big : 38≤X.card) (lim : 7+h≤n)
    (fit : BillFits 6 t X.card (X.card/2) j (7*(X.card-X.card/2)-h)) :
    Placed A a u w := by
  let r := X.card/2
  have sub : U ⊆ X \ W := fun _ hu => mem_sdiff.mpr ⟨uy hu,Finset.disjoint_left.mp off hu⟩
  have := card_sdiff_add_card_eq_card wy
  obtain ⟨M,um,my,cm⟩ := exists_subsuperset_card_eq sub (show U.card≤r by unfold r;omega)
    (by unfold r;omega)
  have mx := my.trans sdiff_subset
  have := card_sdiff_add_card_eq_card mx
  have sub' : W ⊆ X \ M := fun _ hw => mem_sdiff.mpr ⟨wy hw,fun hx => (mem_sdiff.mp (my hx)).2 hw⟩
  obtain ⟨N,wn,ny,cn⟩ := exists_subsuperset_card_eq sub' (show W.card≤r by unfold r;omega)
    (by unfold r;omega)
  have mn : Disjoint M N := Finset.disjoint_right.mpr fun _ hn => (mem_sdiff.mp (ny hn)).2
  have g : BlockSet X M r := ⟨mx,cm,by unfold r;omega,by unfold r;omega,by omega⟩
  have other : BlockSet X N r := ⟨ny.trans sdiff_subset,cn,g.pos,g.half,g.big⟩
  apply Level.savedPair A ori st thin g other mn _ _ um wn uc wc _ _ fit <;>
    (try unfold NeedRow) <;> (try unfold r) <;> omega

include ori in
theorem Level.commonRange (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (_pos : 0<r) (hv : v∈OpenZone A a w G X X r) :
    c+2*(t-X.card)+2*r ≤ (out A univ v).card := by
  obtain ⟨_,q,F,J,p,l,pairs,_,vs,low⟩ := mem_filter.mp hv
  have base := pairs.toBase
  let P := X
  let K := Room q F P
  let D := LightField A q F P r
  let T := K.filter fun z => (out A K z).card < NeedRow r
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
  have ct : P.card=X.card := rfl
  have := st.mt
  have := card_erase_add_one vl
  by_contra! few
  exact impossible A (paySubset A _ _ cover fee le_rfl) (by omega) st.chi

include ori in
theorem Level.commonMove (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (ih : I ⊆ H) 
    (base : Base A a w X q F J)
    (inside : univ.image q ⊆ G)
    {y : V} (hot : y∈OpenZone A a w I X X r) (separate : y∉G) :
    y∉univ.image q ∧ y∉X ∧ Mobile A q F X r y := by
  have yh := ih (mem_filter.mp hot).1
  have away : y∉univ.image q := fun yq => separate (inside yq)
  let P := X
  refine ⟨away,fun xp => Finset.disjoint_left.mp st.paid.1 xp yh,?_⟩
  have lim := Level.commonRange A ori st thin slack pos hot
  have diff := countOut A (Z:=univ) (T:=univ.image q ∪ F ∪ P) (x:=y)
  have inc : out A univ y ∩ (univ.image q ∪ F ∪ P) ⊆ univ.image q ∪ F := by
    intro z hz
    obtain ⟨ed,occ⟩ := mem_inter.mp hz
    exact (mem_union.mp occ).resolve_right fun xp =>
      st.back z xp y yh (mem_filter.mp ed).2
  have := card_le_card inc
  have := card_union_le (univ.image q) F
  have := base.cost
  have eq : (univ.image q).card=c := by rw [card_image_of_injective _ base.path.1];simp
  unfold Mobile Room
  unfold P at *
  omega


include ori in
theorem Level.commonIn (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (ih : I ⊆ H) (sub : W ⊆ OpenZone A a w I X X r) (sep : Disjoint G W)
    (hv : v∈OpenZone A a w G X X r) :
    (Incoming A W v).card < r+(t-X.card) := by
  obtain ⟨_,q,F,J,p,l,pairs,inside,_,low⟩ := mem_filter.mp hv
  let P := X
  let L := W
  let D := LightPool A q F P J p l r
  let loss := fun i => if p i∈L then p i else l i
  have mobile (y) (hy : y∈L) := Level.commonMove A ori st thin slack pos ih pairs.toBase inside (sub hy) (Finset.disjoint_right.mp sep hy)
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
  have inc : Incoming A W v ⊆ Incoming A D v ∪ J.image loss := by
    intro y hy
    by_cases yf : y∈J.image loss
    · exact mem_union_right _ yf
    exact mem_union_left _ (mem_filter.mpr ⟨across _ (mem_filter.mp hy).1 yf,(mem_filter.mp hy).2⟩)
  have cmp := (card_le_card inc).trans (card_union_le _ _)
  have cnt := card_sdiff_add_card_eq_card (subset_univ J)
  rw [pairs.size,card_univ,Fintype.card_fin] at cnt
  have fee : (J.image loss).card ≤ t-X.card := card_image_le.trans (by omega)
  exact cmp.trans_lt (Nat.add_lt_add_of_lt_of_le low fee)


/- Moving from a smaller region to a larger region preserves witnesses. -/
theorem zoneMono (sub : G ⊆ I) :
    OpenZone A a w G X X r ⊆ OpenZone A a w I X X r := by
  intro v hv
  obtain ⟨vg,q,F,J,p,l,pairs,inside,vs,low⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨sub vg,q,F,J,p,l,pairs,inside.trans sub,vs,low⟩

/- All vertices except a bounded number fit the given palette. -/
def Almost (A : V → V → Prop) (W : Finset V) (n l : ℕ) :=
  ∃ T : Finset V, Paint A T n ∧ (W \ T).card ≤ l

include ori in
theorem Level.crossPrice (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (gh : G ⊆ H) (ih : I ⊆ H)
    (ug : U ⊆ OpenZone A a w G X X r) (wi : W ⊆ OpenZone A a w I X X r)
    (sg : Disjoint G W) (si : Disjoint I U) (size : W.card ≤ U.card) :
    Almost A W (d+1) (2*(r+(t-X.card)-1)) := by
  let L := r+(t-X.card)-1
  by_cases live : U.Nonempty
  · obtain ⟨v,hv,num,_⟩ := tintRow A ori U W ∅ live size (by simp) (l:=L) (by simp) (by
      intro y hy
      have e := Level.commonIn A ori st thin slack pos gh ug si (wi hy)
      have nil : Incoming A ∅ y=∅ := by simp [Incoming]
      rw [nil,card_empty,add_zero]
      exact Nat.le_sub_one_of_lt e)
    have low := Level.commonIn A ori st thin slack pos ih wi sg (ug hv)
    have off : v∉W := Finset.disjoint_left.mp sg (mem_filter.mp (ug hv)).1
    refine ⟨Blank A W v,thin v W off,?_⟩
    have sub : W \ Blank A W v ⊆ out A W v ∪ Incoming A W v := by
      intro z hz
      obtain ⟨zw,miss⟩ := mem_sdiff.mp hz
      by_cases ed : A v z
      · exact mem_union_left _ (mem_filter.mpr ⟨zw,ed⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨zw,Classical.byContradiction fun no =>
        miss (mem_filter.mpr ⟨zw,ed,no⟩)⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    unfold L at num
    omega
  rw [not_nonempty_iff_eq_empty.mp live,card_empty] at size
  exact ⟨∅,paySubset A _ _ Subset.rfl (nilPaint A) (Nat.zero_le _),
    (card_le_card sdiff_subset).trans (size.trans (Nat.zero_le _))⟩

noncomputable def Strip (a : Fin t → Fin c) (w : Fin t → Fin t)
    (H X P M : Finset V) (r : ℕ) :=
  OpenZone A a w (Sends A H P) X X r \ Sends A H M

include ori in
theorem Level.orient (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (P M : Finset V) :
    Almost A (Strip A a w H X P M r) (d+1) (2*(r+(t-X.card)-1)) ∨
    Almost A (Strip A a w H X M P r) (d+1) (2*(r+(t-X.card)-1)) := by
  have sep (B C : Finset V) : Disjoint (Sends A H B) (Strip A a w H X C B r) :=
    Finset.disjoint_right.mpr fun _ hx => (mem_sdiff.mp hx).2
  rcases le_total (Strip A a w H X P M r).card (Strip A a w H X M P r).card with le|le
  · exact Or.inl (Level.crossPrice A ori st thin slack pos (filter_subset _ _) (filter_subset _ _)
      sdiff_subset sdiff_subset (sep M P) (sep P M) le)
  exact Or.inr (Level.crossPrice A ori st thin slack pos (filter_subset _ _) (filter_subset _ _)
    sdiff_subset sdiff_subset (sep P M) (sep M P) le)

/- A semicomplete relation on six points has a dominating pair.
   In a row of maximum size at most two points are missed. -/
theorem dominateSix (R : Fin 6 → Fin 6 → Prop) (total : ∀ i j, R i j ∨ R j i) :
    ∃ i j, i≠j ∧ ∀ k, k≠i → k≠j → R i k ∨ R j k := by
  classical
  let d (i : Fin 6) := (univ.filter (R i)).card
  have card : (univ : Finset (Fin 6)).card=6 := by simp
  have large : ∃ i, 4 ≤ d i := by
    by_contra! small
    have upper := sum_le_card_nsmul univ d 3 (fun i _ => Nat.le_of_lt_succ (small i))
    rw [card,smul_eq_mul] at upper
    let f (i j : Fin 6) : ℕ := if R i j then 1 else 0
    have df (i) : d i=∑ j, f i j := card_filter _ _
    have bound (i : Fin 6) : 7 ≤ ∑ j, (f i j+f j i) := by
      calc
        7 = ∑ j : Fin 6, (1 + (if j=i then 1 else 0) : ℕ) := by
          simp [sum_add_distrib]
        _ ≤ _ := by
          apply sum_le_sum
          intro j _
          by_cases eq : j=i
          · subst j
            have on := (total i i).elim id id
            simp [f,on]
          rcases total i j with left|right
          · simp [f,eq,left]
          · simp [f,eq,right]
    have h := sum_le_sum (s:=univ) (fun i _ => bound i)
    simp only [sum_add_distrib,sum_const,card,smul_eq_mul] at h
    rw [sum_comm (f:=fun i j => f j i)] at h
    simp only [df] at upper
    omega
  obtain ⟨i,hi⟩ := large
  let O := univ \ (univ.filter (R i))
  have miss (x : Fin 6) : x∈O ↔ ¬R i x := by simp [O]
  have sz : O.card≤2 := by
    have := card_sdiff_add_card_eq_card (filter_subset (R i) univ)
    unfold d at hi
    unfold O
    omega
  have ii : R i i := (total i i).elim id id
  have off (x) (hx : x∈O) : i≠x := by rintro rfl;exact (miss _).mp hx ii
  by_cases pair : O.card=2
  · obtain ⟨x,y,_,eq⟩ := card_eq_two.mp pair
    have pick (z u : Fin 6) (both : O={z,u}) (win : R z u) :
        i≠z ∧ ∀ k, k≠i → k≠z → R i k ∨ R z k := by
      refine ⟨off z (by rw [both];simp),fun k _ kz => ?_⟩
      by_cases edge : R i k
      · exact Or.inl edge
      have kin := (miss k).mpr edge
      rw [both,mem_insert,mem_singleton] at kin
      exact Or.inr ((kin.resolve_left kz).symm ▸ win)
    rcases total x y with xy|yx
    · exact ⟨i,x,pick x y eq xy⟩
    exact ⟨i,y,pick y x (by rw [eq,pair_comm]) yx⟩
  by_cases non : O.Nonempty
  · obtain ⟨j,hj⟩ := non
    refine ⟨i,j,off j hj,fun k _ kj => Or.inl (Classical.byContradiction fun no => ?_)⟩
    exact kj ((card_le_one.mp (show O.card≤1 by omega)) k ((miss k).mpr no) j hj)
  obtain ⟨j,ji⟩ := exists_ne i
  refine ⟨i,j,Ne.symm ji,fun k _ _ => Or.inl ?_⟩
  exact Classical.byContradiction fun no => non ⟨k,(miss k).mpr no⟩

omit [Fintype V] in
theorem smallBlocks (L : Finset (Fin 6)) (X : Finset V) (k : ℕ)
    (room : X.card≤L.card*k) :
    ∃ f : Fin 6 → Finset V, (∀ i∈L, f i ⊆ X ∧ (f i).card≤k) ∧ X ⊆ L.biUnion f := by
  induction L using Finset.induction_on generalizing X with
  | empty =>
    have ez : X=∅ := card_eq_zero.mp (by simpa using room)
    exact ⟨fun _ => ∅,by simp,by simp [ez]⟩
  | @insert i L off ih =>
    rw [card_insert_of_notMem off,Nat.add_mul,one_mul] at room
    obtain ⟨B,bx,sz⟩ := exists_subset_card_eq (min_le_left X.card k)
    have := card_sdiff_add_card_eq_card bx
    obtain ⟨f,small,cover⟩ := ih (X \ B) (by omega)
    refine ⟨fun j => if j=i then B else f j,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|jL
      · simpa using (show B ⊆ X ∧ B.card≤k from ⟨bx,by omega⟩)
      simp only [if_neg (show j≠i from fun eq => off (eq ▸ jL))]
      exact ⟨(small j jL).1.trans sdiff_subset,(small j jL).2⟩
    intro x hx
    by_cases xb : x∈B
    · exact mem_biUnion.mpr ⟨i,mem_insert_self _ _,by simpa using xb⟩
    obtain ⟨j,hj,ok⟩ := mem_biUnion.mp (cover (mem_sdiff.mpr ⟨hx,xb⟩))
    exact mem_biUnion.mpr ⟨j,mem_insert_of_mem hj,by
      rw [if_neg (show j≠i from fun eq => off (eq ▸ hj))];exact ok⟩

omit [Fintype V] [DecidableRel A] in
theorem paintGroups (L : Finset (Fin 6)) (f : Fin 6 → Finset V) (small : ∀ i∈L, Paint A (f i) n) :
    Paint A (L.biUnion f) (L.card*n) := by
  induction L using Finset.induction_on with
  | empty => simpa using nilPaint A
  | @insert i L off ih =>
    rw [biUnion_insert,card_insert_of_notMem off,Nat.add_mul,one_mul,add_comm]
    exact paintUnion A _ _ (small i (mem_insert_self _ _)) (ih (fun j hj => small _ (mem_insert_of_mem hj)))

/- Exclude two of six blocks. Every remaining obstruction lies in one
   of the four cheap strips. No bound on the sizes of missed lists. -/
include ori in
theorem Level.selectPair (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (yx : Y ⊆ X) (room : (X \ Y).card ≤ 6*k) :
    ∃ P ⊆ X, Y ⊆ P ∧ P.card≤Y.card+2*k ∧
      ∃ T : Finset V, Paint A T (4*(d+1)) ∧
        ∀ x∈X, (Strip A a w H X P {x} r \ T).card ≤ 2*(r+(t-X.card)-1) := by
  classical
  let l := 2*(r+(t-X.card)-1)
  obtain ⟨f,small,cover⟩ := smallBlocks univ (X \ Y) k (by simpa using room)
  let R (i j : Fin 6) := Almost A (Strip A a w H X (f i) (f j) r) (d+1) l
  obtain ⟨i,j,ij,dom⟩ := dominateSix R (fun i j => Level.orient A ori st thin slack pos _ _)
  let P := Y ∪ (f i ∪ f j)
  have fi := small i (mem_univ _)
  have fj := small j (mem_univ _)
  have ip : f i ⊆ P := subset_union_left.trans subset_union_right
  have jp : f j ⊆ P := subset_union_right.trans subset_union_right
  have px : P ⊆ X := union_subset yx (union_subset (fi.1.trans sdiff_subset) (fj.1.trans sdiff_subset))
  refine ⟨P,px,subset_union_left,?_,?_⟩
  · have := card_union_le Y (f i ∪ f j)
    have := card_union_le (f i) (f j)
    unfold P
    omega
  let L := (univ.erase i).erase j
  have sz : L.card=4 := by
    unfold L
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ij,mem_univ j⟩),card_erase_of_mem (mem_univ i)]
    simp
  let B (z : Fin 6) := Strip A a w H X P (f z) r
  have use (z g : Fin 6) (gp : f g ⊆ P) (good : R g z) : Almost A (B z) (d+1) l := by
    have sub : Sends A H P ⊆ Sends A H (f g) := by
      intro v hv
      obtain ⟨vh,hit⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨vh,fun x hx => hit _ (gp hx)⟩
    obtain ⟨T,paid,small'⟩ := good
    have inc : B z ⊆ Strip A a w H X (f g) (f z) r :=
      sdiff_subset_sdiff (zoneMono A sub) Subset.rfl
    exact ⟨T,paid,(card_le_card (sdiff_subset_sdiff inc Subset.rfl)).trans small'⟩
  have choose (z : Fin 6) : ∃ T : Finset V, Paint A T (d+1) ∧ (z∈L → (B z \ T).card ≤ l) := by
    by_cases hz : z∈L
    · obtain ⟨zj,rest⟩ := mem_erase.mp hz
      obtain ⟨T,col,ct⟩ := (dom z (mem_erase.mp rest).1 zj).elim (use z i ip) (use z j jp)
      exact ⟨T,col,fun _ => ct⟩
    exact ⟨∅,paySubset A _ _ Subset.rfl (nilPaint A) (Nat.zero_le _),fun h => (hz h).elim⟩
  choose T col ct using choose
  have paid := paintGroups A L T (fun z _ => col z)
  rw [sz] at paid
  refine ⟨L.biUnion T,paid,?_⟩
  intro x hx
  have sub (v) (hv : v∈Strip A a w H X P {x} r) : ¬ A x v := by
    obtain ⟨hot,miss⟩ := mem_sdiff.mp hv
    have vh := (mem_filter.mp (mem_filter.mp hot).1).1
    exact fun ed => miss (mem_filter.mpr ⟨vh,by simpa using ed⟩)
  by_cases xp : x∈P
  · have ez : Strip A a w H X P {x} r=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact sub v hv ((mem_filter.mp (mem_filter.mp (mem_sdiff.mp hv).1).1).2 x xp)
    simp [ez]
  obtain ⟨z,_,xz⟩ := mem_biUnion.mp (cover (mem_sdiff.mpr ⟨hx,fun h => xp (mem_union_left _ h)⟩))
  have zi : z≠i := fun eq => xp (ip (eq ▸ xz))
  have zj : z≠j := fun eq => xp (jp (eq ▸ xz))
  have zl : z∈L := mem_erase.mpr ⟨zj,mem_erase.mpr ⟨zi,mem_univ _⟩⟩
  refine le_trans (card_le_card ?_) (ct z zl)
  intro v hv
  obtain ⟨hot,outside⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hot).1,fun h =>
    sub v hot ((mem_filter.mp h).2 x xz)⟩,fun pos' => outside (mem_biUnion.mpr ⟨z,zl,pos'⟩)⟩

omit [Fintype V] in
theorem rankFromColumns (S X : Finset V) (sz : S.card=X.card)
    (deg : ∀ v∈S, X.card-r≤(Incoming A X v).card) :
    X.card-r ≤ Dual (out A S) X := by
  by_contra! low
  obtain ⟨B,bs,few⟩ := rankWitness A X S (r:=r) (by rwa [sz])
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<B.card by omega)
  have sub : Incoming A X v ⊆ Feed A X B := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,v,hv,(mem_filter.mp hx).2⟩
  have := card_le_card sub
  have := deg v (bs hv)
  have := card_le_card bs
  omega

/- A deficient set must lose a mark and have fewer than r
   non-mark donors at every one of its sites. -/
include ori in
theorem Level.needStrip (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (hm : 5≤X.card) (lim : r≤X.card)
    (no : ¬Placed A a u w)
    (deg : ∀ v∈Sends A H P, X.card-r ≤ (Incoming A X v).card)
    (path : Path A q) (inside : univ.image q ⊆ Sends A H P) :
    ∃ x∈X, ∃ B ⊆ univ.image q, B ⊆ Strip A a w H X P {x} r ∧ X.card-r<B.card := by
  obtain ⟨J,ct,F,sub,fc,old⟩ := trimFirst A st.onto st.mt st.ready path X rfl
  have base : Base A a w X q F J := ⟨path,ct,sub,fc,old⟩
  obtain ⟨p,l,pairs⟩ := Base.name A base st.onto
  let S := LeftSites a q J
  let D := LightPool A q F X J p l r
  have sz : S.card=X.card := (card_image_of_injective _ (path.1.comp st.inj)).trans ct
  have on : S ⊆ univ.image q := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem q (mem_univ _)
  have high := rankFromColumns A S X sz (r:=r) (fun _ hv => deg _ (inside (on hv)))
  have low : Dual (out A S) (X ∪ D) < S.card-0 := by
    rw [Nat.sub_zero,sz]
    exact lt_of_not_ge fun full => no (Level.adaptive A ori st hm (Level.localCaps A st thin)
      cash lim pairs (inside.trans (filter_subset _ _)) high full)
  obtain ⟨B,bs,few⟩ := rankWitness A _ _ low
  have bound := card_le_card bs
  have lost : ¬X ⊆ Feed A (X ∪ D) B := by
    intro sub'
    have := card_le_card sub'
    omega
  obtain ⟨x,xx,off⟩ := Finset.not_subset.mp lost
  have dis : Disjoint X D := by
    refine Finset.disjoint_left.mpr ?_
    intro x xx xd
    rcases mem_union.mp xd with field|loose
    · exact (mem_sdiff.mp (mem_filter.mp field).1).2 (mem_union_right _ xx)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp loose
    have used : l i∈F := pairs.exactF.symm ▸ mem_union_right _ (mem_image_of_mem _ (mem_filter.mp hi).1)
    exact (mem_sdiff.mp (base.sub used)).2 xx
  have many (v) (hv : v∈B) : (Incoming A D v).card<r ∧ X.card-r<B.card := by
    have sep : Disjoint (Incoming A X v) (Incoming A D v) :=
      dis.mono (filter_subset _ _) (filter_subset _ _)
    have inc : Incoming A X v ∪ Incoming A D v ⊆ Feed A (X ∪ D) B := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp h).1,v,hv,(mem_filter.mp h).2⟩
      exact mem_filter.mpr ⟨mem_union_right _ (mem_filter.mp h).1,v,hv,(mem_filter.mp h).2⟩
    have total := card_le_card inc
    rw [card_union_of_disjoint sep] at total
    have seen := deg v (inside (on (bs hv)))
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<B.card by omega)
  refine ⟨x,xx,B,bs.trans on,?_,(many v hv).2⟩
  intro y hy
  have vq := on (bs hy)
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨inside vq,q,F,J,p,l,pairs,inside,bs hy,(many y hy).1⟩,?_⟩
  intro all
  exact off (mem_filter.mpr ⟨mem_union_left _ xx,y,hy,(mem_filter.mp all).2 x (mem_singleton_self _)⟩)

include ori in
theorem Level.trimmedFee (st : Level A a u w H X s) (thin : LocalCap A 6)
    (px : P ⊆ X) (yp : Y ⊆ P) (cheap : Paint A Y 7) (save : 7+h≤Y.card) :
    Paint A (univ \ Sends A H P) (s+6*P.card-h) := by
  obtain ⟨_,j,lim,base⟩ := st.paid
  have cost := Level.discount A ori st thin px yp cheap save
  have all := paintUnion A _ _ (paintUnion A _ _ base (paySet A ori (X \ P))) cost
  have := card_sdiff_add_card_eq_card px
  have := card_le_card yp
  refine paySubset A _ _ ?_ all (by omega)
  intro v hv
  by_cases vh : v∈H
  · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨vh,(mem_sdiff.mp hv).2⟩))
  by_cases vp : v∈P
  · exact mem_union_right _ (mem_union_left _ vp)
  apply mem_union_left
  by_cases vx : v∈X
  · exact mem_union_right _ (mem_sdiff.mpr ⟨vx,vp⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,vh⟩,vx⟩)

include ori in
theorem Level.sixGroups (st : Level A a u w H X s) (thin : LocalCap A 6)
    (hm : 5≤X.card) (cash : 9+r≤2*X.card) (slack : 6+3*r+2*NeedRow r≤3*X.card)
    (pos : 0<r) (lim : r≤X.card) (yx : Y ⊆ X) (room : (X \ Y).card≤6*k)
    (hh : h≤X.card) (price : ∀ P ⊆ X, Y ⊆ P → Paint A (univ \ Sends A H P) (s+6*P.card-h))
    (few : ∀ v∈H, ((X \ Y).filter fun x => ¬A x v).card≤r)
    (skip : 2*(r+(t-X.card)-1)≤X.card-r)
    (cost : 6*(Y.card+2*k)+4*7+2 ≤ 2*t+X.card+h) :
    Placed A a u w := by
  obtain ⟨P,px,yp,size,T,pay,exceptions⟩ := Level.selectPair A ori st thin slack pos yx room
  have paid := paintUnion A _ _ (price P px yp) pay
  have bill := st.bill
  have mt := st.mt
  have cap : c+(s+6*P.card-h+4*7) ≤ 2*(c+2*t)-2 := by
    omega
  obtain ⟨q,path,off⟩ := freshPath A ori _ paid st.hc
    (le_trans (by exact_mod_cast cap) st.chi)
  have inside : univ.image q ⊆ Sends A H P := by
    intro v hv
    by_contra no
    exact Finset.disjoint_left.mp off hv (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,no⟩))
  have deg (v) (hv : v∈Sends A H P) : X.card-r ≤ (Incoming A X v).card := by
    obtain ⟨vh,hit⟩ := mem_filter.mp hv
    have sub : X \ Incoming A X v ⊆ (X \ Y).filter fun x => ¬A x v := by
      intro x hx
      obtain ⟨xx,outside⟩ := mem_sdiff.mp hx
      have miss : ¬A x v := fun ed => outside (mem_filter.mpr ⟨xx,ed⟩)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨xx,fun h => miss (hit _ (yp h))⟩,miss⟩
    have := (card_le_card sub).trans (few _ vh)
    have := card_sdiff_add_card_eq_card (show Incoming A X v ⊆ X from filter_subset _ _)
    omega
  by_contra no
  obtain ⟨x,hx,B,bq,sub,more⟩ := Level.needStrip A ori st thin cash hm lim no deg path inside
  have inc : B ⊆ Strip A a w H X P {x} r \ T := fun _ hv =>
    mem_sdiff.mpr ⟨sub hv,fun vt => Finset.disjoint_left.mp off (bq hv) (mem_union_right _ vt)⟩
  exact more.not_ge ((card_le_card inc).trans ((exceptions x hx).trans skip))

include ori in
theorem Level.divide (st : Level A a u w H X s) (thin : LocalCap A 6)
    (big : 38≤X.card) (su : 7+h=n) (size : 2*n≤X.card)
    (seed : 7≤k) (kn : k≤n) (rad : r=2*n-k-1)
    (slack : 6+3*r+2*NeedRow r≤3*X.card)
    (fit : BillFits 6 t X.card (X.card/2) j (7*(X.card-X.card/2)-h))
    (skip : 2*(r+(t-X.card)-1)≤X.card-r)
    (cost₀ : 12*((X.card+5)/6)+4*7+2 ≤ 2*t+X.card)
    (cost₁ : 6*(k+2*((X.card-k+5)/6))+4*7+2 ≤ 2*t+X.card+(k-7)) :
    Placed A a u w := by
  have step (Y : Finset V) (_yx : Y ⊆ X) (v) (vh : v∈H)
      (many : n≤((X \ Y).filter fun x => ¬A x v).card) :
      ∃ U ⊆ X \ Y, U.card=n ∧ Paint A U 7 := by
    obtain ⟨U,sub,ct⟩ := exists_subset_card_eq many
    have ux := sub.trans (filter_subset _ _)
    have off : v∉X := fun vx => Finset.disjoint_left.mp st.paid.1 vx vh
    refine ⟨U,ux,ct,paySubset A _ _ ?_ (thin v X off) le_rfl⟩
    intro x hx
    have xx := (mem_sdiff.mp (ux hx)).1
    exact mem_filter.mpr ⟨xx,st.back x xx _ vh,(mem_filter.mp (sub hx)).2⟩
  by_cases has : ∃ Y ⊆ X, Y.card=n ∧ Paint A Y 7
  · obtain ⟨Y,yx,sz,cheap⟩ := has
    obtain ⟨Z,zy,zk⟩ := exists_subset_card_eq (show k≤Y.card by omega)
    have zx := zy.trans yx
    have := card_sdiff_add_card_eq_card zx
    have := card_sdiff_add_card_eq_card zy
    by_contra no
    apply no
    refine Level.sixGroups A ori st thin (by omega) (by omega) slack (by omega) (by omega)
      zx (k:=(X.card-k+5)/6) (h:=k-7) (by omega) (by omega) (fun _ px yp =>
        Level.trimmedFee A ori st thin px yp (paySubset A _ _ zy cheap le_rfl) (by omega)) ?_ skip (by omega)
    intro v vh
    by_contra! large
    have inc : ((X \ Z).filter fun x => ¬A x v) ⊆
        ((X \ Y).filter fun x => ¬A x v) ∪ (Y \ Z) := by
      intro x hx
      obtain ⟨out,miss⟩ := mem_filter.mp hx
      obtain ⟨xx,xz⟩ := mem_sdiff.mp out
      by_cases xy : x∈Y
      · exact mem_union_right _ (mem_sdiff.mpr ⟨xy,xz⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xx,xy⟩,miss⟩)
    have := (card_le_card inc).trans (card_union_le _ _)
    obtain ⟨W,sub,wc,pay⟩ := step Y yx v vh (by omega)
    exact no (Level.largeOverlap A ori st thin size yx (sub.trans sdiff_subset)
      (Finset.disjoint_right.mpr fun _ hw => (mem_sdiff.mp (sub hw)).2) cheap pay sz wc big su.le fit)
  refine Level.sixGroups A ori st thin (by omega) (by omega) slack (by omega) (by omega)
    (empty_subset X) (k:=(X.card+5)/6) (h:=0) (by simp;omega) (by omega) ?_ ?_ skip (by simp;omega)
  · intro P px _
    exact reuseColors A ori _ _ st.paid st.back _ px (e:=6) (fun _ hx => Level.localCaps A st thin _ (px hx))
  intro v vh
  by_contra! large
  obtain ⟨W,sub,wc,pay⟩ := step ∅ (empty_subset X) v vh (by omega)
  exact has ⟨W,sub.trans sdiff_subset,wc,pay⟩

include ori in
theorem sevenFreePlaced (hc : 1<c) (ht : 73≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A 6) : Placed A a u w := by
  by_contra no
  obtain ⟨H,X,s,st,bd,par⟩ := sevenShort A ori hc (by omega) inj onto chi thin no
  have := st.mt
  apply no
  by_cases b₀ : t-X.card=0
  · apply Level.divide A ori st thin (n:=18) (h:=11) (j:=0) (k:=10) (r:=25) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega
  by_cases b₁ : t-X.card≤3
  · apply Level.divide A ori st thin (n:=16) (h:=9) (j:=0) (k:=9) (r:=22) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega
  by_cases b₂ : t-X.card≤7
  · apply Level.divide A ori st thin (n:=13) (h:=6) (j:=2) (k:=9) (r:=16) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega
  by_cases b₃ : t-X.card≤11
  · apply Level.divide A ori st thin (n:=11) (h:=4) (j:=4) (k:=9) (r:=12) <;>
      (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega
  apply Level.divide A ori st thin (n:=9) (h:=2) (j:=6) (k:=9) (r:=8) <;>
    (try simp only [BillFits]) <;> (try unfold NeedRow) <;> omega

theorem sevenFreeHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 73≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) 7) : ContainsSubdigraph D T := by
  apply liftCap D T (d:=6) (by omega : 1<t) _ shape chi small
  intro R inst asym a' u' w' hc inj onto col cap
  rw [show c+t+0+t=c+2*t by omega] at col
  exact sevenFreePlaced R asym hc ht inj onto col cap

#print axioms Level.ordinaryFee
#print axioms chargeSplit
#print axioms Level.sixFee
#print axioms Level.discount
#print axioms Level.billedCut
#print axioms Level.billCompare
#print axioms Level.savedPair
#print axioms Level.largeOverlap
#print axioms Level.commonRange
#print axioms Level.commonMove
#print axioms Level.commonIn
#print axioms zoneMono
#print axioms Level.crossPrice
#print axioms Level.orient
#print axioms dominateSix
#print axioms smallBlocks
#print axioms paintGroups
#print axioms Level.selectPair
#print axioms rankFromColumns
#print axioms Level.needStrip
#print axioms Level.trimmedFee
#print axioms Level.sixGroups
#print axioms Level.divide
#print axioms sevenFreePlaced
#print axioms sevenFreeHost
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
