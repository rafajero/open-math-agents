import CSBundle
/- Burr P5, CT. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Simultaneous optimization of the parents and their private leaves.
   The minimax test is exact for the sufficient toll criterion. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
set_option maxHeartbeats 4000000
section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
  (R : α → Finset β) {m n : ℕ}

def Dual (D : Finset α) :=
  (D.powerset.image (fun I => (D \ I).card + (I.biUnion R).card)).min'
    (by exact ⟨_,mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),rfl⟩⟩)

theorem dualBound (D I : Finset α) (sub : I ⊆ D) :
    Dual R D ≤ (D \ I).card + (I.biUnion R).card :=
  min'_le _ _ (mem_image.mpr ⟨I,mem_powerset.mpr sub,rfl⟩)

theorem independentBound (D P : Finset α) (inc : P ⊆ D) (ok : HallOn R P) :
    P.card ≤ Dual R D := by
  unfold Dual
  have v := min'_mem (D.powerset.image (fun I => (D \ I).card + (I.biUnion R).card))
    (by exact ⟨_,mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),rfl⟩⟩)
  obtain ⟨I,_,eq⟩ := mem_image.mp v
  rw [←eq,←card_sdiff_add_card_inter P I]
  exact Nat.add_le_add (card_le_card (sdiff_subset_sdiff inc Subset.rfl))
    ((ok _ inter_subset_left).trans (card_le_card (biUnion_subset_biUnion_of_subset_left R inter_subset_right)))

def Tight (J : Finset α) := (J.biUnion R).card=J.card

theorem tightJoin (P I J : Finset α) (ok : HallOn R P) (ip : I ⊆ P) (jp : J ⊆ P)
    (hi : Tight R I) (hj : Tight R J) : Tight R (I ∪ J) := by
  have bound := ok _ (union_subset ip jp)
  have low := ok (I ∩ J) (inter_subset_left.trans ip)
  have inc : (I ∩ J).biUnion R ⊆ I.biUnion R ∩ J.biUnion R :=
    subset_inter (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
  have := card_le_card inc
  have := card_union_add_card_inter I J
  have := card_union_add_card_inter (I.biUnion R) (J.biUnion R)
  unfold Tight at *
  rw [union_biUnion] at bound ⊢
  omega

theorem closedRank (D P : Finset α) (inc : P ⊆ D) (ok : HallOn R P)
    (closed : ∀ y∈D, y∉P → ∃ I ⊆ P, Tight R I ∧ R y ⊆ I.biUnion R) :
    Dual R D=P.card := by
  let F := P.powerset.filter (Tight R)
  have ne : ∅∈F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Tight]⟩
  obtain ⟨J,hj,largest⟩ := F.exists_max_image Finset.card ⟨_,ne⟩
  obtain ⟨mem,tight⟩ := mem_filter.mp hj
  have jp := mem_powerset.mp mem
  let I := J ∪ (D \ P)
  have cov : I.biUnion R ⊆ J.biUnion R := by
    intro b hb
    obtain ⟨y,hy,hit⟩ := mem_biUnion.mp hb
    rcases mem_union.mp hy with here|there
    · exact mem_biUnion.mpr ⟨_,here,hit⟩
    obtain ⟨yd,yp⟩ := mem_sdiff.mp there
    obtain ⟨U,up,full,sub⟩ := closed y yd yp
    have size := largest (J ∪ U) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset jp up),
      tightJoin R P J U ok jp up tight full⟩)
    have same := eq_of_subset_of_card_le (show J ⊆ J ∪ U from subset_union_left) size
    have inside : U ⊆ J := fun a ha => same.symm ▸ (show a∈J ∪ U from mem_union_right _ ha)
    exact biUnion_subset_biUnion_of_subset_left R inside (sub hit)
  have rem : D \ I ⊆ P \ J := by
    intro x hx
    obtain ⟨hd,off⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨Classical.byContradiction fun hp => off (mem_union_right _
      (mem_sdiff.mpr ⟨hd,hp⟩)),fun xj => off (mem_union_left _ xj)⟩
  refine le_antisymm ((dualBound R D I (union_subset (jp.trans inc) sdiff_subset)).trans ?_)
    (independentBound R D P inc ok)
  have := card_le_card rem
  have := card_le_card cov
  have := card_sdiff_add_card_eq_card jp
  unfold Tight at tight
  omega

theorem circuit (P : Finset α) (ok : HallOn R P) (y : α) (off : y∉P)
    (bad : ¬HallOn R (insert y P)) :
    ∃ I ⊆ P, Tight R I ∧ R y ⊆ I.biUnion R ∧
      ∀ x∈I, HallOn R ((insert y P).erase x) := by
  obtain ⟨J,sub,_,ct,swap⟩ := expose R _ y bad (by simpa [off] using ok)
  have mem : y∈J := by
    by_contra h'
    have := ok J (fun x hx => (mem_insert.mp (sub hx)).resolve_left (fun e' => h' (e' ▸ hx)))
    omega
  have inc : J.erase y ⊆ P := fun x hx =>
    (mem_insert.mp (sub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  have h' := ok _ inc
  have le := biUnion_subset_biUnion_of_subset_left R (erase_subset y J)
  have := card_erase_add_one mem
  have := card_le_card le
  have eq := eq_of_subset_of_card_le le (by omega)
  refine ⟨_,inc,by unfold Tight;omega,?_,fun z hz => swap z (mem_erase.mp hz).2⟩
  rw [eq]
  exact fun x hx => mem_biUnion.mpr ⟨y,mem,hx⟩

theorem fullRank (D B : Finset α) (inc : B ⊆ D) (ok : HallOn R B) :
    ∃ P ⊆ D, B ⊆ P ∧ HallOn R P ∧ P.card=Dual R D := by
  let F := D.powerset.filter fun P => B ⊆ P ∧ HallOn R P
  have ne : B∈F := mem_filter.mpr ⟨mem_powerset.mpr inc,Subset.rfl,ok⟩
  obtain ⟨P,hp,maxi⟩ := F.exists_max_image Finset.card ⟨B,ne⟩
  obtain ⟨mem,bp,valid⟩ := mem_filter.mp hp
  have pd := mem_powerset.mp mem
  refine ⟨P,pd,bp,valid,(closedRank R D P pd valid ?_).symm⟩
  intro y hy off
  have bad : ¬HallOn R (insert y P) := by
    intro yes
    have := maxi (insert y P) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy pd),
      bp.trans (subset_insert _ _),yes⟩)
    rw [card_insert_of_notMem off] at this
    omega
  obtain ⟨I,ip,ti,hit,_⟩ := circuit R _ valid _ off bad
  exact ⟨_,ip,ti,hit⟩

def Base (D B P : Finset α) (m : ℕ) :=
  P ⊆ D ∧ B ⊆ P ∧ HallOn R P ∧ P.card=m

def Band (D B : Finset α) (w : α → ℕ) (j : ℕ) :=
  D.filter fun x => x∈B ∨ w x≤j

def Premium (D B : Finset α) (w : α → ℕ) (m n : ℕ) :=
  (∑ x∈B,w x) + ∑ j∈range n,(m-Dual R (Band D B w j))

theorem minimumBase (D B : Finset α) (w : α → ℕ) (inc : B ⊆ D)
    (ok : HallOn R B) (ct : Dual R D=m) :
    ∃ P, Base R D B P m ∧ ∀ Q, Base R D B Q m → (∑ x∈P,w x)≤∑ x∈Q,w x := by
  obtain ⟨U,ud,bu,good,sz⟩ := fullRank R D B inc ok
  let G := D.powerset.filter fun P => Base R D B P m
  have ne : U ∈ G := mem_filter.mpr ⟨mem_powerset.mpr ud,ud,bu,good,sz.trans ct⟩
  obtain ⟨P,hp,low⟩ := G.exists_min_image (fun P => ∑ x∈P,w x) ⟨U,ne⟩
  exact ⟨P,(mem_filter.mp hp).2,fun Q hq => low Q (mem_filter.mpr ⟨mem_powerset.mpr hq.1,hq⟩)⟩

/- A single optimum maximizes the number of admissible rows at every
   cost level. Rows B are compulsory irrespective of their individual costs. -/
theorem allLevels (D B P : Finset α) (w : α → ℕ) (ct : Dual R D=m)
    (base : Base R D B P m) (low : ∀ Q, Base R D B Q m → (∑ x∈P,w x)≤∑ x∈Q,w x)
    (j : ℕ) : Dual R (Band D B w j)=(Band P B w j).card := by
  obtain ⟨pd,bp,ok,sz⟩ := base
  have gd : Band P B w j ⊆ Band D B w j := filter_subset_filter _ pd
  have gp : Band P B w j ⊆ P := filter_subset _ _
  apply closedRank R _ _ gd (fun K hk => ok K (hk.trans gp))
  intro y hy out
  obtain ⟨yd,rule⟩ := mem_filter.mp hy
  have off : y∉P := fun mem => out (mem_filter.mpr ⟨mem,rule⟩)
  have cheap := rule.resolve_left (fun yb => off (bp yb))
  have bad : ¬ HallOn R (insert y P) := by
    intro valid
    have := independentBound R D (insert y P) (insert_subset yd pd) valid
    rw [card_insert_of_notMem off] at this
    omega
  obtain ⟨I,ip,tight,cover,swap⟩ := circuit R P ok _ off bad
  refine ⟨I,?_,tight,cover⟩
  intro x hx
  have xp := ip hx
  refine mem_filter.mpr ⟨xp,or_iff_not_imp_left.mpr ?_⟩
  intro xb
  have xp' : x∈insert y P := mem_insert_of_mem xp
  have sub : B ⊆ (insert y P).erase x := fun z hz => mem_erase.mpr
    ⟨fun e' => xb (e' ▸ hz),mem_insert_of_mem (bp hz)⟩
  have size := card_erase_add_one xp'
  rw [card_insert_of_notMem off] at size
  have cap := low ((insert y P).erase x)
    ⟨(erase_subset _ _).trans (insert_subset yd pd),sub,swap _ hx,by omega⟩
  have eq := sum_erase_add _ w xp'
  rw [sum_insert off] at eq
  omega

omit [DecidableEq β] [DecidableEq α] in
theorem slices (Z : Finset α) (w : α → ℕ) (lim : ∀ x∈Z,w x≤n) :
    (∑ x∈Z,w x) = ∑ j∈range n,(Z.filter fun x => j<w x).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [←card_filter,show (range n).filter (fun j => j<w x) = range (w x) by
    ext j;simp only [mem_filter,mem_range];have := lim _ hx;omega,card_range]

theorem ledger (P B : Finset α) (w : α → ℕ) (bp : B ⊆ P)
    (lim : ∀ x∈P,w x≤n) :
    (∑ x∈P,w x) = (∑ x∈B,w x) + ∑ j∈range n,(P.card-(Band P B w j).card) := by
  rw [←sum_sdiff bp,add_comm]
  congr 1
  rw [slices (P \ B) w (n:=n) (fun x hx => lim _ (mem_sdiff.mp hx).1)]
  apply sum_congr rfl
  intro j _
  have eq : (P \ B).filter (fun x => j<w x) = P \ Band P B w j := by
    ext x;simp only [Band,mem_sdiff,mem_filter,←not_le];tauto
  rw [eq,card_sdiff_of_subset (show Band P B w j ⊆ P from filter_subset _ _)]

theorem floorCost (D B P : Finset α) (w : α → ℕ) (base : Base R D B P m)
    (lim : ∀ x∈D,w x≤n) : Premium R D B w m n ≤ ∑ x∈P,w x := by
  obtain ⟨pd,bp,ok,sz⟩ := base
  rw [ledger P B w bp (n:=n) (fun x hx => lim _ (pd hx)),sz]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j _
  have sub : Band P B w j ⊆ Band D B w j := filter_subset_filter _ pd
  have ge := independentBound R _ _ sub (fun I hi => ok I (hi.trans (filter_subset _ _)))
  exact Nat.sub_le_sub_left ge _

theorem rankPrice (D B : Finset α) (w : α → ℕ) (inc : B ⊆ D) (ok : HallOn R B)
    (ct : Dual R D=m) (lim : ∀ x∈D,w x≤n) :
    ∃ P, Base R D B P m ∧ (∑ x∈P,w x) = Premium R D B w m n ∧
      ∀ j, Dual R (Band D B w j)=(Band P B w j).card := by
  obtain ⟨P,base,low⟩ := minimumBase R D B w inc ok ct
  have each := allLevels R D B P w ct base low
  refine ⟨P,base,?_,each⟩
  rw [ledger P B w base.2.1 (n:=n) (fun x hx => lim _ (base.1 hx)),base.2.2.2]
  exact congrArg ((∑ x∈B,w x)+·) (sum_congr rfl fun j _ => by rw [each])
end

variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {m n c t k s d r h : ℕ}

/- A leaf deletes a miss in every row missing it, but only until the
   number of remaining misses reaches m. -/
def Debt (H : Finset V) (m : ℕ) (x : V) := (Loss A H x).card - m

def Rebate (H U : Finset V) (m : ℕ) (x : V) :=
  min (Debt A H m x) (Loss A (H ∩ U) x).card

theorem drop (H U : Finset V) (m : ℕ) (x : V) :
    Debt A (H \ U) m x + Rebate A H U m x = Debt A H m x := by
  have count := card_sdiff_add_card_inter (Loss A H x) U
  have e : Loss A H x \ U = Loss A (H \ U) x := by ext;simp [Loss];tauto
  have g : Loss A H x ∩ U = Loss A (H ∩ U) x := by ext;simp [Loss];tauto
  rw [e,g] at count
  unfold Rebate Debt
  omega

theorem tollBalance (H P : Finset V) (f : V → V) :
    Toll A H P f + (∑ x∈P,Rebate A H (Support P f) P.card x) =
      (H ∩ Support P f).card + Bill A P H := by
  unfold Toll Bill
  rw [Nat.add_assoc,←sum_add_distrib]
  apply congrArg (_+·)
  apply sum_congr rfl
  intro x _
  rw [Nat.add_assoc]
  exact congrArg (1+·) (drop A _ _ _ _)

theorem tightTest (H P : Finset V) (f : V → V) (q : ℕ) :
    Toll A H P f < q ↔ (H ∩ Support P f).card + Bill A P H <
      q + ∑ x∈P, Rebate A H (Support P f) P.card x := by
  rw [←tollBalance];omega

/-- Common cost of two moves is measured from their shared support. -/
theorem comparePlans (H P Q : Finset V) (f g : V → V) (K : Finset V)
    (kp : K ⊆ Support P f) (kq : K ⊆ Support Q g) :
    Toll A H Q g < Toll A H P f ↔
      (H ∩ (Support Q g \ K)).card + Bill A Q (H \ K) +
        (∑ x∈P, Rebate A (H \ K) (Support P f) P.card x) <
      (H ∩ (Support P f \ K)).card + Bill A P (H \ K) +
        (∑ x∈Q, Rebate A (H \ K) (Support Q g) Q.card x) := by
  have charge (R : Finset V) (j : V → V) (inc : K ⊆ Support R j) :
      Toll A H R j + (∑ x∈R, Rebate A (H \ K) (Support R j) R.card x) =
      (H ∩ K).card + ((H ∩ (Support R j \ K)).card + Bill A R (H \ K)) := by
    have price := tollBalance A (H \ K) R j
    unfold Toll at *
    have cut : (H \ K) \ Support R j = H \ Support R j := by
      ext y;simp only [mem_sdiff];have h' : y∈K → y∈Support R j := fun hy => inc hy;tauto
    have e : (H \ K) ∩ Support R j = H ∩ (Support R j \ K) := by ext;simp;tauto
    rw [cut,e] at price
    have count := card_sdiff_add_card_inter (H ∩ Support R j) K
    rw [show (H ∩ Support R j) \ K = H ∩ (Support R j \ K) by ext;simp;tauto,
      inter_assoc,show Support R j ∩ K = K from Subset.antisymm inter_subset_right (subset_inter inc Subset.rfl)] at count
    omega
  have := charge P f kp
  have := charge Q g kq
  omega

theorem barrier (H P : Finset V) (f : V → V) :
    (H ∩ Support P f).card + P.card ≤ Toll A H P f := by
  unfold Toll Bill
  rw [sum_add_distrib,sum_const_nat (m:=1) (fun _ _ => rfl),Nat.mul_one]
  omega

variable [Fintype V]

/- Freeze only the leaves L and those parents B that are in H. Other
   parents are optimized by the dual rank, with B compulsory. -/
def Pool (H L B : Finset V) := ((univ \ H) ∪ B) \ L

def Feasible (H L B : Finset V) (m : ℕ) :=
  B ⊆ H ∧ Disjoint B L ∧ L.card=m ∧ HallOn (out A L) B ∧ Dual (out A L) (Pool H L B)=m

def Price (H L B : Finset V) (m : ℕ) :=
  (H ∩ (B ∪ L)).card + m +
    Premium (out A L) (Pool H L B) B (Debt A (H \ (B ∪ L)) m) m H.card

omit [DecidableRel A] in
theorem included (H L B : Finset V) (dis : Disjoint B L) : B ⊆ Pool H L B :=
  fun _ hx => mem_sdiff.mpr ⟨mem_union_right _ hx,fun hy => Finset.disjoint_left.mp dis hx hy⟩

omit [Fintype V] in
theorem rankCap (L D : Finset V) : Dual (out A L) D ≤ L.card := by
  have sub : D.biUnion (out A L) ⊆ L := by
    intro y hy
    obtain ⟨_,_,hit⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hit).1
  exact (dualBound _ D D Subset.rfl).trans (by simpa using card_le_card sub)

omit [Fintype V] in
theorem debtCap (H L B : Finset V) (m : ℕ) (x : V) :
    Debt A (H \ (B ∪ L)) m x ≤ H.card :=
  (Nat.sub_le _ _).trans (card_le_card ((filter_subset _ _).trans sdiff_subset))

theorem fleetBase (H P : Finset V) (f : V → V) (ok : Fleet A P f) (ct : P.card=m) :
    let L := P.image f
    let B := H ∩ P
    Feasible A H L B m ∧ Base (out A L) (Pool H L B) B P m := by
  let L := P.image f
  let B := H ∩ P
  have pool : P ⊆ Pool H L B := by
    intro x hx
    refine mem_sdiff.mpr ⟨?_,fun hit => Finset.disjoint_left.mp ok.2.1 hx hit⟩
    by_cases inside : x∈H
    · exact mem_union_right _ (mem_inter.mpr ⟨inside,hx⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,inside⟩)
  have cap : L.card=m := (card_image_of_injOn ok.1).trans ct
  have hall : HallOn (out A L) P := by
    intro I sub
    have inj : Set.InjOn f ↑I := fun _ hx _ hy => ok.1 (sub hx) (sub hy)
    rw [←card_image_of_injOn inj]
    refine card_le_card ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_image_of_mem _ (sub hx),ok.2.2 _ (sub hx)⟩⟩
  have low := independentBound (out A L) _ _ pool hall
  have high := rankCap A L (Pool H L B)
  refine ⟨⟨inter_subset_left,Disjoint.mono_left inter_subset_right ok.2.1,cap,
    fun I sub => hall _ (sub.trans inter_subset_right),?_⟩,pool,inter_subset_right,hall,ct⟩
  change Dual (out A L) (Pool H L B)=m
  omega

theorem baseFleet (H L B P : Finset V) (pos : 0<m)
    (ok : Feasible A H L B m) (base : Base (out A L) (Pool H L B) B P m) :
    ∃ f : V → V, Fleet A P f ∧ P.image f=L ∧ H ∩ P=B := by
  obtain ⟨sub,dis,ct,_,_⟩ := ok
  obtain ⟨pd,bp,hall,sz⟩ := base
  obtain ⟨x,_⟩ := card_pos.mp (show 0<L.card by omega)
  obtain ⟨f,inj,edge⟩ := assign _ P hall x
  have im : P.image f=L := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun y hy => (mem_filter.mp (edge _ hy)).1))
    (by rw [card_image_of_injOn inj];omega)
  refine ⟨f,⟨inj,?_,fun y hy => (mem_filter.mp (edge y hy)).2⟩,im,?_⟩
  · rw [im]
    exact Finset.disjoint_left.mpr fun _ hy => (mem_sdiff.mp (pd hy)).2
  apply Subset.antisymm _ (subset_inter sub bp)
  intro y hy
  obtain ⟨yh,yp⟩ := mem_inter.mp hy
  exact (mem_union.mp (mem_sdiff.mp (pd yp)).1).resolve_left (fun mem => (mem_sdiff.mp mem).2 yh)

omit [Fintype V] in
theorem expandToll (H P : Finset V) (f : V → V) (ct : P.card=m) :
    let L := P.image f
    let B := H ∩ P
    Toll A H P f = (H ∩ (B ∪ L)).card + m + ∑ x∈P,Debt A (H \ (B ∪ L)) m x := by
  have cut : H \ Support P f = H \ ((H ∩ P) ∪ P.image f) := by ext;simp [Support];tauto
  have cross : H ∩ Support P f = H ∩ ((H ∩ P) ∪ P.image f) := by ext;simp [Support];tauto
  dsimp only
  unfold Toll Bill Debt
  rw [cut,cross,ct,sum_add_distrib,sum_const_nat (m:=1) (fun _ _ => rfl),mul_one,ct,Nat.add_assoc]

theorem priceLower (H P : Finset V) (f : V → V) (ok : Fleet A P f) (ct : P.card=m) :
    Price A H (P.image f) (H ∩ P) m ≤ Toll A H P f := by
  rw [expandToll A H P f ct]
  unfold Price
  exact Nat.add_le_add_left (floorCost _ _ _ _ _ (fleetBase A H P f ok ct).2
    (fun x _ => debtCap A H _ _ m x)) _

theorem priceRealized (H L B : Finset V) (pos : 0<m) (ok : Feasible A H L B m) :
    ∃ P : Finset V, ∃ f : V → V, Fleet A P f ∧ P.card=m ∧ P.image f=L ∧
      H ∩ P=B ∧ Toll A H P f=Price A H L B m := by
  obtain ⟨P,base,eq,_⟩ := rankPrice (out A L) (Pool H L B) B (Debt A (H \ (B ∪ L)) m)
    (included H L B ok.2.1) ok.2.2.2.1 ok.2.2.2.2 (n:=H.card) (fun x _ => debtCap A H L B m x)
  obtain ⟨f,valid,im,inside⟩ := baseFleet A H L B P pos ok base
  refine ⟨P,f,valid,base.2.2.2,im,inside,?_⟩
  rw [expandToll A H P f base.2.2.2,im,inside,eq]
  rfl

def Win (H : Finset V) (m q : ℕ) :=
  ∃ L B, Feasible A H L B m ∧ Price A H L B m < q

theorem exactTest (H : Finset V) (pos : 0<m) (q : ℕ) :
    Win A H m q ↔ ∃ P f, Fleet A P f ∧ P.card=m ∧ Toll A H P f<q := by
  constructor
  · rintro ⟨L,B,ok,low⟩
    obtain ⟨P,f,good,ct,_,_,eq⟩ := priceRealized A H L B pos ok
    exact ⟨P,f,good,ct,eq.trans_lt low⟩
  rintro ⟨P,f,good,ct,low⟩
  exact ⟨_,_,(fleetBase A H P f good ct).1,(priceLower A H P f good ct).trans_lt low⟩

theorem chooseBoth (H : Finset V) (pos : 0<m)
    (start : ∃ P f, Fleet A P f ∧ P.card=m) :
    ∃ L B P f, Feasible A H L B m ∧ Fleet A P f ∧ P.card=m ∧
      P.image f=L ∧ H ∩ P=B ∧ Toll A H P f=Price A H L B m ∧
      (∀ L' B', Feasible A H L' B' m → Price A H L B m ≤ Price A H L' B' m) ∧
      ∀ P' f', Fleet A P' f' → P'.card=m → Toll A H P f ≤ Toll A H P' f' := by
  let C := univ.filter fun p : Finset V × Finset V => Feasible A H p.1 p.2 m
  obtain ⟨Q,g,good,ct⟩ := start
  have ne : (Q.image g,H ∩ Q)∈C := mem_filter.mpr ⟨mem_univ _,(fleetBase A H Q g good ct).1⟩
  obtain ⟨⟨L,B⟩,mem,low⟩ := C.exists_min_image (fun a => Price A H a.1 a.2 m) ⟨_,ne⟩
  have ok : Feasible A H L B m := (mem_filter.mp mem).2
  obtain ⟨P,f,valid,sz,im,inside,eq⟩ := priceRealized A H L B pos ok
  have best (U W) (hw : Feasible A H U W m) : Price A H L B m ≤ Price A H U W m :=
    low (U,W) (mem_filter.mpr ⟨mem_univ _,hw⟩)
  refine ⟨L,B,P,f,ok,valid,sz,im,inside,eq,best,?_⟩
  intro U v hu cap
  rw [eq]
  exact (best _ _ (fleetBase A H U v hu cap).1).trans (priceLower A H U v hu cap)

include ori in
theorem close (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (onto : Function.Surjective w) (inj : Function.Injective a) (hc : 1<c)
    (ready : Ready A a u w 1 0 m) (pos : 0<m) (H : Finset V) (pay : Paint A (univ \ H) s)
    (chi : ((c+s+n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) (win : Win A H m (n+1)) :
    Placed A a u w := by
  obtain ⟨P,f,valid,ct,low⟩ := (exactTest A H pos _).mp win
  exact bypass A ori a u w onto inj hc ready P H f valid ct pay
    (le_trans (by exact_mod_cast (show c+s+Toll A H P f≤c+s+n by omega)) chi)

/- Host-independent consequence for the region in B356. -/
theorem dualLock (H : Finset V) (pos : 0<m) (lock : LockedAt A m c t H) :
    (∀ L B,Feasible A H L B m → 2*t ≤ Price A H L B m) ∧
    ∀ L B,Feasible A univ L B m → c+4*t-1 ≤ Price A univ L B m := by
  constructor
  · intro L B ok
    obtain ⟨P,f,valid,ct,_,_,eq⟩ := priceRealized A H L B pos ok
    exact (lock P f valid ct).1.trans eq.le
  intro L B ok
  obtain ⟨P,f,valid,ct,_,_,eq⟩ := priceRealized A univ L B pos ok
  exact (lock P f valid ct).2.trans eq.le

/- If a set of parents all miss a target, and no reverse arc is
   possible, the entire set of their colours may be reused. -/
omit [Fintype V] [DecidableRel A] in
theorem reuseMax (I Z : Finset V) (pi : Paint A I m) (pz : Paint A Z n)
    (anti : ∀ i∈I,∀ z∈Z, ¬A i z ∧ ¬A z i) :
    Paint A (I ∪ Z) (max m n) := by
  obtain ⟨f,fb,fc⟩ := pi
  obtain ⟨g,gb,gc⟩ := pz
  refine ⟨fun x => if x∈I then f x else g x,?_,?_⟩
  · intro x hx
    by_cases inside : x∈I
    · simp only [if_pos inside];exact lt_of_lt_of_le (fb _ inside) (le_max_left _ _)
    simp only [if_neg inside]
    exact lt_of_lt_of_le (gb _ ((mem_union.mp hx).resolve_left inside)) (le_max_right _ _)
  intro x hx y hy ed
  by_cases xi : x∈I <;> by_cases yi : y∈I
  · simp only [if_pos xi,if_pos yi];exact fc _ xi _ yi ed
  · exact ((anti _ xi _ ((mem_union.mp hy).resolve_left yi)).1 ed).elim
  · exact ((anti _ yi _ ((mem_union.mp hx).resolve_left xi)).2 ed).elim
  simp only [if_neg xi,if_neg yi]
  exact gc _ ((mem_union.mp hx).resolve_left xi) _ ((mem_union.mp hy).resolve_left yi) ed

include ori in
theorem collective (H X I : Finset V) (paid : PaidOff A H X s)
    (back : ∀ x∈X,∀ y∈H,¬A y x) (small : ∀ x∈X,Local A (Blank A H x) d)
    (pos : 0<d) (sub : I ⊆ X) (ne : I.Nonempty) :
    Paint A (univ \ I.biUnion (out A H)) (s+(d+1-I.card)) := by
  let Z := H \ I.biUnion (out A H)
  obtain ⟨_,j,cap,old⟩ := paid
  have anti (x) (hx : x∈I) (y) (hy : y∈Z) : ¬A x y ∧ ¬A y x := by
    obtain ⟨there,off⟩ := mem_sdiff.mp hy
    exact ⟨fun e' => off (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨there,e'⟩⟩),
      back _ (sub hx) _ there⟩
  obtain ⟨x,hx⟩ := ne
  have low : Paint A (Blank A H x) (d+1) := by
    rcases small x (sub hx) with yes|⟨U,ct,cheap⟩
    · exact paySubset A _ _ Subset.rfl yes (by omega)
    exact afterCost A ori _ _ cheap (by omega)
  have colour : Paint A Z (d+1) := paySubset A _ _ (fun y hy =>
    mem_filter.mpr ⟨(mem_sdiff.mp hy).1,anti x hx y hy⟩) low le_rfl
  have together := reuseMax A I Z (paySet A ori I) colour anti
  have := card_sdiff_add_card_eq_card sub
  refine paySubset A _ _ ?_ (paintUnion A _ _
    (paintUnion A _ _ old (paySet A ori (X \ I))) together) (by omega)
  intro y hy
  by_cases inside : y∈H
  · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨inside,(mem_sdiff.mp hy).2⟩))
  by_cases yi : y∈I
  · exact mem_union_right _ (mem_union_left _ yi)
  apply mem_union_left
  by_cases yx : y∈X
  · exact mem_union_right _ (mem_sdiff.mpr ⟨yx,yi⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,inside⟩,yx⟩)

include ori in
theorem leafHall (H X F : Finset V) (paid : PaidOff A H X s)
    (back : ∀ x∈X,∀ y∈H,¬A y x) (small : ∀ x∈X,Local A (Blank A H x) d)
    (pos : 0<d) (ct : F.card≤c) (room : max X.card (d+1)≤n)
    (chi : ((s+c+n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    HallOn (out A (H \ F)) X := by
  intro I sub
  by_cases ne : I.Nonempty
  · have col := collective A ori H X I paid back small pos sub ne
    have total := sizeAfter A ori _ col chi
    have inc : I.biUnion (out A H) ⊆ F ∪ I.biUnion (out A (H \ F)) := by
      intro y hy
      by_cases here : y∈F
      · exact mem_union_left _ here
      obtain ⟨x,hx,hit⟩ := mem_biUnion.mp hy
      obtain ⟨mem,ed⟩ := mem_filter.mp hit
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem,here⟩,ed⟩⟩)
    have := (card_le_card inc).trans (card_union_le _ _)
    have := card_le_card sub
    omega
  simp [not_nonempty_iff_eq_empty.mp ne]

include ori in
theorem together (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (hc : 1<c) (ht : 0<t) (onto : Function.Surjective w) (inj : Function.Injective a)
    (chi : ((c+t+t-1+c+n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (room : max t (d+1)≤n) (pos : 0<d) (lim : (d+1)*(d+1)<4*(n+1))
    (hyp : ∀ q : Fin c → V, Path A q → ∀ i, ∀ H, q (a i)∉H →
      Local A (Blank A H (q (a i))) d) : Placed A a u w := by
  by_contra no
  have cost : Profile w 1 1 0 := by simp [Profile,ones w onto]
  have need : Need c 0=c := by simp [Need]
  obtain ⟨m,p',f,Z,J,F,H,mp,mt,ready,path,_,_,ct,_,_,paid,back⟩ :=
    markedFailure A ori a u w cost onto hc chi (by omega) no
  rw [show c+t+0+t+1+0-2=c+t+t-1 by omega] at paid
  let X := Marks p' a J
  have size : X.card=m := by
    unfold X Marks
    rw [card_image_of_injective _ (path.1.comp inj),ct]
  have small (x) (hx : x∈X) : Local A (Blank A H x) d := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hyp p' path i H (fun hit => Finset.disjoint_left.mp paid.1
      (mem_image_of_mem (p' ∘ a) hi) hit)
  obtain ⟨G,inc,safe,pay⟩ := chooseRegion A ori H X paid back small (quadratic lim (by omega))
  obtain ⟨q,g,pq,_,both⟩ := rebuildIn A ori G hc u pay (by omega) chi
  let U := univ.image q
  have ug : U ⊆ G := subset_union_left.trans both
  have uh := ug.trans inc
  have sz : U.card≤c := card_image_le.trans (by simp)
  have hall := leafHall A ori H X U paid back small pos sz (by omega : max X.card (d+1)≤n) chi
  obtain ⟨j,ji,ed⟩ := assign _ _ hall (q ⟨0,by omega⟩)
  have off (v) (hv : v∈X) := mem_sdiff.mp (mem_filter.mp (ed v hv)).1
  have fleet : Fleet A X j := by
    refine ⟨ji,Finset.disjoint_left.mpr ?_,fun x hx => (mem_filter.mp (ed _ hx)).2⟩
    intro y hy hit
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hit
    exact Finset.disjoint_left.mp paid.1 hy (off z hz).1
  have clear : Disjoint (Support X j) U := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy yu
    rcases mem_union.mp hy with yx|yj
    · exact Finset.disjoint_left.mp paid.1 yx (uh yu)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp yj
    exact (off z hz).2 yu
  have pass : Safe A X U := fun B sb I si => safe B sb I (si.trans ug)
  exact no (deployFleet A a u w onto inj hc ready X U j fleet size pass clear q pq Subset.rfl)

theorem jointHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 1<t)
    (shape : Full c t 0 t true T)
    (chi : ((k-1+c+n+s : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (room : max t (d+1)≤n) (pos : 0<d) (lim : (d+1)*(d+1)<4*(n+1))
    (S : Finset V) (pay : Cheap D S s)
    (small : ∀ x∉S, Covered D S x d) : ContainsSubdigraph D T := by
  classical
  obtain ⟨_,_,sz,_⟩ := sizes T shape (by omega)
  obtain ⟨iso,a,u,w,inj,onto,arcs⟩ := shape
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a (inj rfl)
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have es (x y) (edge : E.Adj x y) : D.Adj y x := sub _ _ edge
  rw [mirror D] at eq
  rw [←eq] at chi
  have paid := reversePaint E.Adj es (fun v h' => asym v v h' h') S pay
  let r := c+t+t-1+c+n-1
  have high := cutChi E.Adj asym S paid (r:=r) (by unfold r;omega)
    (le_trans (by exact_mod_cast (show r+1+s≤k-1+c+n+s by unfold r;omega)) chi)
  rw [show r+1=c+t+t-1+c+n by unfold r;omega] at high
  let R := Cut E.Adj S
  have ori' : ∀ x y, R x y → ¬R y x := fun x y g h' => asym x y g.1 h'.1
  have use (q : Fin c → V) (path : Path R q) (i) (H) (out : q (a i)∉H) :
      Local R (Blank R H (q (a i))) d := by
    have off := Finset.disjoint_left.mp (cutPath E.Adj S q (by omega) path).2
      (mem_image_of_mem q (mem_univ (a i)))
    rcases small _ off with low|⟨Z,cap,rest⟩
    · left
      have h' := pushPaint E.Adj asym D es eq _ S H ∅ off out (e:=1) (by simpa using low)
      simpa [R] using h'
    exact Or.inr ⟨Z,cap,pushPaint E.Adj asym D es eq _ S H Z off out (e:=0) rest⟩
  obtain ⟨g,gi,ga⟩ := together R ori' a u w (by omega) (by omega) onto (inj rfl) high room pos lim use
  exact ⟨g ∘ iso,gi.comp iso.injective,fun x y edge => es _ _ (ga _ _ (arcs _ _ edge)).1⟩

theorem jointAtBurr (D : Digraph V) (T : Digraph (Fin k)) (ht : 1<t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (S : Finset V) (pay : Cheap D S s)
    (room : s+max t (d+1)<2*t) (pos : 0<d) (lim : (d+1)*(d+1)<4*(2*t-s))
    (small : ∀ x∉S, Covered D S x d) : ContainsSubdigraph D T := by
  obtain ⟨_,_,sz,_⟩ := sizes T shape (by omega)
  apply jointHost D T ht shape (n:=2*t-1-s) _ (by omega) pos _ S pay small
  · exact le_trans (by exact_mod_cast (show k-1+c+(2*t-1-s)+s≤2*k-2 by omega)) chi
  rwa [show 2*t-1-s+1=2*t-s by omega]

theorem sharperUnit (D : Digraph V) (T : Digraph (Fin k)) (ht : 1<t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-t-1 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) 2) : ContainsSubdigraph D T := by
  classical
  obtain ⟨_,_,sz,_⟩ := sizes T shape (by omega)
  have zero : Cheap D (∅ : Finset V) 0 := by
    unfold Cheap
    refine ⟨Coloring.mk (fun x => (notMem_empty _ x.property).elim) ?_⟩
    intro x;exact (notMem_empty _ x.property).elim
  apply jointHost D T ht shape (n:=t) (d:=1) _ (by omega) (by decide) (by omega) ∅ zero
  · intro x _;left;simpa using small x
  exact le_trans (by exact_mod_cast (show k-1+c+t+0≤2*k-t-1 by omega)) chi

/- A minimal cover by columns of misses is automatically matchable
   along PRESENT arcs in the opposite incidence matrix. -/
section
omit [Fintype V]
def Hits (X Y : Finset V) := ∀ x∈X, ∃ y∈Y, ¬ A x y

theorem coverHall (P X Y : Finset V) (sub : X ⊆ P)
    (reached : ∀ y∈Y,∃ x∈P,A x y) (hit : Hits A X Y) :
    ∃ C ⊆ Y, Hits A X C ∧ HallOn (fun y => P.filter (fun x => A x y)) C := by
  let D := Y.powerset.filter (Hits A X)
  obtain ⟨C,hc,low⟩ := D.exists_min_image Finset.card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hit⟩⟩
  have cy := mem_powerset.mp (mem_filter.mp hc).1
  have cx := (mem_filter.mp hc).2
  have witness : ∀ y∈C,∃ x∈P, ¬ A x y ∧ ∀ z∈C,z≠y → A x z := by
    intro y hy
    have bad : ¬ Hits A X (C.erase y) := by
      intro good
      exact (card_erase_lt_of_mem hy).not_ge (low _
        (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans cy),good⟩))
    unfold Hits at bad
    push Not at bad
    obtain ⟨x,hx,all⟩ := bad
    obtain ⟨z,hz,no⟩ := cx _ hx
    have eq : z=y := by
      by_contra ne
      exact no (all _ (mem_erase.mpr ⟨ne,hz⟩))
    subst z
    exact ⟨x,sub hx,no,fun _ hw ne => all _ (mem_erase.mpr ⟨ne,hw⟩)⟩
  refine ⟨C,cy,cx,?_⟩
  intro I hi
  by_cases two : 1<I.card
  · obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp two
    have : Nonempty V := ⟨a⟩
    choose! f fp miss rest using witness
    apply card_le_card_of_injOn f
    · intro y hy
      have yt := hi hy
      by_cases ay : a=y
      · exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨fp y yt,
          rest y yt b (hi hb) (by exact fun h => ne (ay.trans h.symm))⟩⟩
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨fp y yt,rest y yt a (hi ha) ay⟩⟩
    intro y hy z hz e
    by_contra h
    apply miss y (hi hy)
    rw [e]
    exact rest z (hi hz) y (hi hy) h
  by_cases ne : I.Nonempty
  · obtain ⟨y,hy⟩ := ne
    obtain ⟨x,hx,ed⟩ := reached y (cy (hi hy))
    exact le_trans (Nat.le_of_not_lt two) (card_pos.mpr
      ⟨x,mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,ed⟩⟩⟩)
  simp [not_nonempty_iff_eq_empty.mp ne]

theorem rewire (P H C : Finset V) (f : V → V) (ok : Fleet A P f)
    (off : Disjoint (Support P f) H) (ch : C ⊆ H) (ne : P.Nonempty)
    (hall : HallOn (fun y => P.filter (fun x => A x y)) C) :
    ∃ g, Fleet A P g ∧ H ∩ Support P g = C := by
  obtain ⟨v,_⟩ := ne
  obtain ⟨z,inj,good⟩ := assign _ _ hall v
  let g := fun x => if h : x ∈ C.image z then (mem_image.mp h).choose else f x
  have split (x : V) : (g x∈C ∧ z (g x)=x) ∨ (g x=f x ∧ x∉C.image z) := by
    by_cases h : x∈C.image z
    · left;simp only [g,dif_pos h];exact (mem_image.mp h).choose_spec
    exact Or.inr ⟨by simp only [g,dif_neg h],h⟩
  have outP (x) (hx : x∈P) : x∉H := Finset.disjoint_left.mp off (mem_union_left _ hx)
  have outF (x) (hx : x∈P) : f x∉H :=
    Finset.disjoint_left.mp off (mem_union_right _ (mem_image_of_mem f hx))
  refine ⟨g,⟨?_,?_,?_⟩,?_⟩
  · intro x hx y hy e
    rcases split x with ⟨a,b⟩|⟨a,_⟩ <;> rcases split y with ⟨c,d⟩|⟨c,_⟩
    · exact b.symm.trans ((congrArg z e).trans d)
    · exact (outF y hy ((e.trans c) ▸ ch a)).elim
    · exact (outF x hx ((e.symm.trans a) ▸ ch c)).elim
    exact ok.1 hx hy (a.symm.trans (e.trans c))
  · apply Finset.disjoint_left.mpr
    intro y hy mem
    obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
    rcases split x with ⟨a,_⟩|⟨a,_⟩
    · exact outP _ hy (ch a)
    exact Finset.disjoint_left.mp ok.2.1 hy (mem_image.mpr ⟨x,hx,a.symm⟩)
  · intro x hx
    rcases split x with ⟨a,b⟩|⟨a,_⟩
    · have ed := (mem_filter.mp (good _ a)).2;rw [b] at ed;exact ed
    rw [a];exact ok.2.2 _ hx
  ext y
  constructor
  · intro hy
    obtain ⟨h,mem⟩ := mem_inter.mp hy
    rcases mem_union.mp mem with hp|hf
    · exact (outP _ hp h).elim
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    rcases split x with ⟨a,_⟩|⟨a,_⟩
    · exact a
    exact (outF x hx (a ▸ h)).elim
  intro hy
  refine mem_inter.mpr ⟨ch hy,mem_union_right _ (mem_image.mpr
    ⟨z y,(mem_filter.mp (good y hy)).1,?_⟩)⟩
  rcases split (z y) with ⟨a,b⟩|⟨_,b⟩
  · exact inj a hy b
  exact (b (mem_image_of_mem z hy)).elim

theorem coverSaving (P H X Y : Finset V) (f : V → V) (ok : Fleet A P f)
    (off : Disjoint (Support P f) H) (ne : P.Nonempty) (sub : X ⊆ P)
    (hot : ∀ x∈X,0<Debt A H P.card x) (yh : Y ⊆ H)
    (reached : ∀ y∈Y,∃ x∈P,A x y) (hit : Hits A X Y) :
    ∃ g, Fleet A P g ∧ Toll A H P g + X.card ≤ Bill A P H + Y.card := by
  obtain ⟨C,cy,miss,hall⟩ := coverHall A P X Y sub reached hit
  obtain ⟨g,valid,eq⟩ := rewire A P H C f ok off (cy.trans yh) ne hall
  have gain : X.card ≤ ∑ x∈P,Rebate A H (Support P g) P.card x := by
    calc
      _ = ∑ _x∈X,(1:ℕ) := by simp
      _ ≤ ∑ x∈X,Rebate A H (Support P g) P.card x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨y,hy,no⟩ := miss x hx
        unfold Rebate
        rw [eq]
        exact le_min (hot x hx) (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,no⟩⟩)
      _ ≤ _ := sum_le_sum_of_subset sub
  have bal := tollBalance A H P g
  rw [eq] at bal
  have := card_le_card cy
  exact ⟨g,valid,by omega⟩
end

theorem strictCover (P H X Y : Finset V) (f : V → V) (ok : Fleet A P f)
    (off : Disjoint (Support P f) H) (ne : P.Nonempty) (sub : X ⊆ P)
    (hot : ∀ x∈X,0<Debt A H P.card x) (yh : Y ⊆ H)
    (reached : ∀ y∈Y,∃ x∈P,A x y) (hit : Hits A X Y)
    (saving : Bill A P H + Y.card < 2*t + X.card) : Win A H P.card (2*t) := by
  obtain ⟨g,fleet,low⟩ := coverSaving A P H X Y f ok off ne sub hot yh reached hit
  exact (exactTest A H (card_pos.mpr ne) _).mpr ⟨P,g,fleet,rfl,by omega⟩

#print axioms dualBound
#print axioms independentBound
#print axioms tightJoin
#print axioms closedRank
#print axioms circuit
#print axioms fullRank
#print axioms minimumBase
#print axioms allLevels
#print axioms slices
#print axioms ledger
#print axioms floorCost
#print axioms rankPrice
#print axioms drop
#print axioms tollBalance
#print axioms tightTest
#print axioms comparePlans
#print axioms barrier
#print axioms included
#print axioms rankCap
#print axioms debtCap
#print axioms fleetBase
#print axioms baseFleet
#print axioms expandToll
#print axioms priceLower
#print axioms priceRealized
#print axioms exactTest
#print axioms chooseBoth
#print axioms close
#print axioms dualLock
#print axioms reuseMax
#print axioms collective
#print axioms leafHall
#print axioms together
#print axioms jointHost
#print axioms jointAtBurr
#print axioms sharperUnit
#print axioms coverHall
#print axioms rewire
#print axioms coverSaving
#print axioms strictCover
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan
