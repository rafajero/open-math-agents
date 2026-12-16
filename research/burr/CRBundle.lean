import CQBundle
/- Burr L13.5 CR. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Rebuild entirely inside the set of B333. Exposed sites become
   parents of the next spine. The old forbidden set is released. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {t c n m k l s d b r p e h : ℕ}
set_option maxHeartbeats 3500000

/- A common lower load h lets us charge the total excess p only once.
   A menu of the m heaviest requests will serve ANY m later requests. -/
def Profile (w : Fin b → Fin t) (h r p : ℕ) :=
  (∀ i,h≤Duties w i) ∧ (∀ i,Duties w i≤r) ∧ h*t+p=b

theorem billSum (w : Fin b → Fin t) : ∑ i,Duties w i=b := by
  simpa [Duties] using sum_fiberwise univ w (fun _ => (1:ℕ))

theorem excess (w : Fin b → Fin t) (cost : Profile w h r p) (T : Finset (Fin t)) :
    (∑ i∈T,Duties w i) ≤ h*T.card+p := by
  have eq := sum_add_sum_compl T (Duties w)
  rw [billSum] at eq
  have low : h*(Tᶜ).card ≤ ∑ i∈Tᶜ,Duties w i := by
    calc
      _ = ∑ _i∈Tᶜ,h := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun i _ => cost.1 i
  have tot : T.card+(Tᶜ).card=t := by simp
  have mul := congrArg (h*·) tot
  rw [Nat.mul_add] at mul
  have := cost.2.2
  omega

theorem topMenu (f : Fin t → ℕ) (mt : m≤t) :
    ∃ T : Finset (Fin t), T.card=m ∧ ∀ i∉T, ∀ j∈T, f i ≤ f j := by
  obtain ⟨T,ht,mx⟩ := (univ.powersetCard m).exists_max_image (fun J => ∑ i∈J,f i)
    (powersetCard_nonempty.mpr (by simpa))
  have ct := (mem_powersetCard.mp ht).2
  refine ⟨T,ct,?_⟩
  intro i hi j hj
  have off : i∉T.erase j := fun a => hi (mem_erase.mp a).2
  have use : insert i (T.erase j) ∈ univ.powersetCard m := by
    rw [mem_powersetCard,card_insert_of_notMem off,card_erase_add_one hj]
    exact ⟨subset_univ _,ct⟩
  have le := mx _ use
  rw [sum_insert off,←add_sum_erase T f hj] at le
  exact Nat.le_of_add_le_add_right le

theorem fitMenu (f : Fin t → ℕ) (T J : Finset (Fin t)) (small : J.card ≤ T.card)
    (top : ∀ i∉T, ∀ j∈T, f i ≤ f j) (z : Fin t) :
    ∃ g : Fin t → Fin t, Set.InjOn g ↑J ∧ ∀ i∈J, g i∈T ∧ f i ≤ f (g i) := by
  let L := fun i => T.filter fun j => f i≤f j
  have hall : HallOn L J := by
    intro K sub
    by_cases all : K ⊆ T
    · exact card_le_card fun i hi => mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨all hi,le_rfl⟩⟩
    obtain ⟨i,hi,outside⟩ := not_subset.mp all
    exact ((card_le_card sub).trans small).trans (card_le_card fun j hj =>
      mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,top _ outside _ hj⟩⟩)
  obtain ⟨g,inj,good⟩ := assign L J hall z
  exact ⟨g,inj,fun i hi => mem_filter.mp (good _ hi)⟩

/- Reserve disjoint stars, with parent y i hitting all new sites. -/
def Stock (W X : Finset V) (d : Fin t → ℕ) (T : Finset (Fin t))
    (U : Fin t → Finset V) :=
  (∀ i∈T, U i ⊆ W ∧ Gift A X (d i) (U i)) ∧
  ∀ i∈T, ∀ j∈T, i≠j → Disjoint (U i) (U j)


theorem leafSets (Z : Finset V) (d : Fin t → ℕ) (T : Finset (Fin t)) (g : Fin t → V)
    (large : ∀ i∈T,(∑ j∈T,d j) ≤ (out A Z (g i)).card) :
    ∃ F : Fin t → Finset V, (∀ i∈T, F i ⊆ out A Z (g i) ∧ (F i).card=d i) ∧
      ∀ i∈T, ∀ j∈T, i≠j → Disjoint (F i) (F j) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp⟩
  | @insert a T off ih =>
    simp only [sum_insert off] at large
    obtain ⟨F,ok,dis⟩ := ih (fun i hi => by have := large i (mem_insert_of_mem hi);omega)
    let B := T.biUnion F
    have cap : B.card≤∑ i∈T,d i := card_biUnion_le.trans
      (sum_le_sum fun i hi => (ok _ hi).2.le)
    have room : d a ≤ (out A Z (g a) \ B).card := by
      have := large a (mem_insert_self _ _)
      have eq := card_sdiff_add_card (out A Z (g a)) B
      have le := card_le_card (show out A Z (g a) ⊆ out A Z (g a) ∪ B from subset_union_left)
      omega
    obtain ⟨L,sub,ct⟩ := exists_subset_card_eq room
    have away (i) (hi : i∈T) : Disjoint L (F i) :=
      Finset.disjoint_left.mpr fun v hv h' => (mem_sdiff.mp (sub hv)).2 (mem_biUnion.mpr ⟨i,hi,h'⟩)
    let P := Function.update F a L
    have new : P a=L := Function.update_self _ _ _
    have old (i) (hi : i∈T) : P i=F i := Function.update_of_ne (fun (e : i=a) => off (e ▸ hi)) _ _
    refine ⟨P,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rw [new];exact ⟨sub.trans sdiff_subset,ct⟩
      rw [old i hi];exact ok _ hi
    intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|inT
    · have j' := (mem_insert.mp hj).resolve_left (Ne.symm ne)
      rw [new,old _ j'];exact away _ j'
    rw [old _ inT]
    rcases mem_insert.mp hj with rfl|hj
    · rw [new];exact (away _ inT).symm
    rw [old _ hj];exact dis _ inT _ hj ne

theorem stockUp (W X : Finset V) (d : Fin t → ℕ) (T : Finset (Fin t))
    (enough : T.card≤X.card) (xin : X ⊆ W) (v : V)
    (leaves : ∀ y∈X,(∑ i∈T,d i) ≤ (out A (W \ X) y).card) :
    ∃ U, Stock A W X d T U := by
  have hall : HallOn (fun _ => X) T := by
    intro J sub
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi⟩ := ne
      exact ((card_le_card sub).trans enough).trans (card_le_card fun _ h' =>
        mem_biUnion.mpr ⟨i,hi,h'⟩)
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,inj,allowed⟩ := assign _ T hall v
  obtain ⟨F,ok,dis⟩ := leafSets A (W \ X) d T g (fun i hi => leaves _ (allowed _ hi))
  have free (i) (hi : i∈T) : F i ⊆ W \ X := (ok _ hi).1.trans (filter_subset _ _)
  have off (i) (hi : i∈T) (j) (hj : j∈T) : g i∉F j :=
    fun q => (mem_sdiff.mp (free _ hj q)).2 (allowed _ hi)
  refine ⟨fun i => insert (g i) (F i),?_,?_⟩
  · intro i hi
    exact ⟨insert_subset (xin (allowed _ hi)) ((free _ hi).trans sdiff_subset),
      makeGift A X _ _ (allowed _ hi) (off i hi i hi)
        (fun _ h' => (mem_filter.mp ((ok _ hi).1 h')).2) (ok _ hi).2⟩
  intro i hi j hj ne
  apply Finset.disjoint_left.mpr
  intro y yi yj
  rcases mem_insert.mp yi with rfl|yi
  · exact (mem_insert.mp yj).elim (fun eq => ne (inj hi hj eq)) (off i hi j hj)
  rcases mem_insert.mp yj with rfl|yj
  · exact off j hj i hi yi
  exact Finset.disjoint_left.mp (dis _ hi _ hj ne) yi yj


omit [DecidableRel A] in
theorem reduceGift (X U : Finset V) (g : Gift A X n U) (le : m≤n) :
    ∃ F ⊆ U, Gift A X m F := by
  obtain ⟨ct,y,hy,hx,edges⟩ := g
  have left := card_erase_add_one hy
  obtain ⟨L,sub,sz⟩ := exists_subset_card_eq (show m≤(U.erase y).card by omega)
  exact ⟨insert y L,insert_subset hy (sub.trans (erase_subset _ _)),
    makeGift A _ _ y hx (fun e => (mem_erase.mp (sub e)).1 rfl)
      (fun i hi => edges _ (mem_erase.mp (sub hi)).2 (mem_erase.mp (sub hi)).1) sz⟩

theorem deploy (W X : Finset V) (x : Fin t → V) (d : Fin t → ℕ)
    (T J : Finset (Fin t)) (U : Fin t → Finset V) (ok : Stock A W X d T U)
    (small : J.card ≤ T.card) (top : ∀ i∉T, ∀ j∈T, d i ≤ d j)
    (arcs : ∀ y∈X, ∀ j∈J, A y (x j)) (z : Fin t) :
    Can A (T.biUnion U) x d J := by
  obtain ⟨g,inj,fit⟩ := fitMenu d T J small top z
  have part (i) (hi : i∈J) : ∃ F ⊆ U (g i), Gift A X (d i) F :=
    reduceGift A _ _ (ok.1 _ (fit i hi).1).2 (fit i hi).2
  choose! F sub star using part
  refine ⟨F,?_,?_⟩
  · intro i hi
    have incl : F i ⊆ T.biUnion U := fun _ q => mem_biUnion.mpr ⟨_,(fit i hi).1,sub _ hi q⟩
    obtain ⟨ct,y,hy,yx,outgoing⟩ := star i hi
    exact ⟨incl,ct,y,hy,mem_filter.mpr ⟨incl hy,arcs _ yx _ hi⟩,outgoing⟩
  intro i hi j hj ne
  exact (ok.2 _ (fit i hi).1 _ (fit j hj).1 (fun eq => ne (inj hi hj eq))).mono
    (sub _ hi) (sub _ hj)

omit [DecidableRel A] in
theorem stockBill (W X : Finset V) (w : Fin b → Fin t) (cost : Profile w h r p)
    (T : Finset (Fin t)) (U : Fin t → Finset V) (ok : Stock A W X (Duties w) T U) :
    T.biUnion U ⊆ W ∧ (T.biUnion U).card≤(h+1)*T.card+p := by
  constructor
  · intro y hy
    obtain ⟨i,hi,yi⟩ := mem_biUnion.mp hy
    exact (ok.1 _ hi).1 yi
  apply card_biUnion_le.trans
  rw [sum_congr rfl (show ∀ i∈T,(U i).card=Duties w i+1 from fun i hi => (ok.1 i hi).2.1),
    sum_add_distrib,Nat.add_mul,one_mul]
  have := excess w cost T
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  omega

variable [Fintype V]

/- For every receiver and every forbidden set at the indicated price,
   at most m requests need to be supplied by the reserve. -/
def Ready (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t) (h p m : ℕ) :=
  ∀ (q : Fin c → V) (f : Fin l → V), Path A q → Ends A q u f →
  ∀ Z : Finset V, Z.card≤(h+1)*m+p →
  ∃ J, (univ \ J).card≤m ∧ Can A (Rest q f \ Z) (q ∘ a) (Duties w) J

theorem insertReserve (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (cost : Profile w h r p) (ready : Ready A a u w h p m) (mt : m≤t) (ht : 0<t)
    (q : Fin c → V) (f : Fin l → V) (path : Path A q) (ends : Ends A q u f)
    (X : Finset V) (enough : m≤X.card) (xin : X ⊆ Rest q f)
    (leaves : ∀ y∈X, b ≤ (out A (Rest q f \ X) y).card)
    (arcs : ∀ y∈X, ∀ j, A y (q (a j))) : Placed A a u w := by
  obtain ⟨T,ct,top⟩ := topMenu (Duties w) mt
  have cap : (∑ i∈T,Duties w i)≤b := by
    exact (sum_le_sum_of_subset (subset_univ T)).trans (billSum w).le
  obtain ⟨U,ok⟩ := stockUp A (Rest q f) X (Duties w) T (by omega) xin (q (a ⟨0,ht⟩))
    (fun y hy => cap.trans (leaves y hy))
  obtain ⟨sub,bill⟩ := stockBill A _ _ w cost _ _ ok
  rw [ct] at bill
  obtain ⟨J,small,old⟩ := ready q f path ends _ bill
  have add := deploy A _ X (q ∘ a) (Duties w) T (univ \ J) U ok (by omega) top
    (fun y hy j _ => arcs _ hy _) ⟨0,ht⟩
  apply realize A q path a u w f ends
  exact combine A _ _ _ _ _ J (univ \ J) old add sdiff_subset sub sdiff_disjoint
    (by ext;simp)


omit [DecidableEq V] [Fintype V] in
theorem canMore (W U : Finset V) (x : Fin t → V) (d : Fin t → ℕ)
    (J : Finset (Fin t)) (yes : Can A U x d J) (sub : U ⊆ W) :
    Can A W x d J := by
  obtain ⟨F,ok,dis⟩ := yes
  exact ⟨F,fun i hi => ⟨(ok _ hi).1.trans sub,
    giftMono A _ _ _ (filter_subset_filter _ sub) (ok _ hi).2⟩,dis⟩

/- Take the least universal reserve size. Failure with one fewer
   forces a saturated placement with exactly m exposed labels. -/
def Stalled (W : Finset V) (x : Fin t → V) (w : Fin b → Fin t)
    (J : Finset (Fin t)) (F : Fin t → Finset V) :=
  Packed A W x (Duties w) J F ∧
  ∀ i∉J, ∀ y∈W \ J.biUnion F, A y (x i) →
    (out A (W \ J.biUnion F) y).card < Duties w i

theorem minLevel (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (h p : ℕ) (start : ∃ q f, Path A q ∧ Ends A q u f) (no : ¬Placed A a u w) :
    ∃ m, 0<m ∧ m≤t ∧ Ready A a u w h p m ∧ ¬Ready A a u w h p (m-1) := by
  have base : Ready A a u w h p t := by
    intro q f path ends Z lim
    exact ⟨∅,by simp,fun _ => ∅,by simp [Packed]⟩
  have existsR : ∃ n, Ready A a u w h p n := ⟨t,base⟩
  let j := Nat.find existsR
  have ok : Ready A a u w h p j := Nat.find_spec existsR
  have pos : 0<j := by
    by_contra! small
    obtain ⟨q,f,hq,hf⟩ := start
    obtain ⟨J,sz,yes⟩ := ok q f hq hf ∅ (by simp)
    rw [card_sdiff_of_subset (subset_univ J),card_univ,Fintype.card_fin] at sz
    have full : J=univ := eq_of_subset_of_card_le (subset_univ _) (by simp;omega)
    rw [full,sdiff_empty] at yes
    exact no (realize A q hq a u w f hf yes)
  exact ⟨j,pos,Nat.find_min' existsR base,ok,Nat.find_min existsR (show j-1<j by omega)⟩

include ori in
theorem criticalMove (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (h p : ℕ) (start : ∃ q f, Path A q ∧ Ends A q u f) (no : ¬Placed A a u w) :
    ∃ (m : ℕ) (q : Fin c → V) (f : Fin l → V) (Z : Finset V) (J : Finset (Fin t))
      (F : Fin t → Finset V), 0<m ∧ m≤t ∧ Ready A a u w h p m ∧
      Path A q ∧ Ends A q u f ∧ Z.card≤(h+1)*(m-1)+p ∧ (univ \ J).card=m ∧
      Stalled A (Rest q f \ Z) (q ∘ a) w J F := by
  obtain ⟨m,pos,mt,ok,bad⟩ := minLevel A a u w h p start no
  unfold Ready at bad
  push Not at bad
  obtain ⟨q,f,hq,hf,Z,lim,lower⟩ := bad
  obtain ⟨I,small,U,packed⟩ := ok q f hq hf Z
    (lim.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _))
  have fail : ¬Can A (Rest q f \ Z) (q ∘ a) (Duties w) univ :=
    fun yes => no (realize A q hq a u w f hf (canMore A _ _ _ _ _ yes sdiff_subset))
  obtain ⟨J,F,ij,_,good,_,stop⟩ := extendMax A (fun _ e => ori _ _ e e) _ _ _ _ U packed fail
  have le : (univ \ J).card ≤ m := (card_le_card (sdiff_subset_sdiff Subset.rfl ij)).trans small
  have gt : m-1 < (univ \ J).card := by
    by_contra! lo
    exact lower J lo ⟨F,good⟩
  exact ⟨m,q,f,Z,J,F,pos,mt,ok,hq,hf,lim,by omega,good,stop⟩


/- Outside H, the sites X have individual colours. This matters
   because each colour can pay for non-neighbours inside H. -/
def PaidOff (H X : Finset V) (n : ℕ) :=
  Disjoint X H ∧ ∃ j, X.card+j≤n ∧ Paint A ((univ \ H) \ X) j

omit [Fintype V] in
theorem occupiedCost (W : Finset V) (x : Fin t → V) (w : Fin b → Fin t)
    (cost : Profile w h r p) (J : Finset (Fin t)) (F : Fin t → Finset V)
    (ok : Packed A W x (Duties w) J F) (ct : (univ \ J).card=m)
    (z : Fin t) (hz : z∉J) :
    (J.biUnion F).card+(h+1)*(m-1)+Duties w z+1≤t+b := by
  let M := univ \ J
  have zm : z∈M := mem_sdiff.mpr ⟨mem_univ _,hz⟩
  have splitSum : ∑ i∈J,Duties w i + ∑ i∈M,Duties w i = b := by
    rw [show M=Jᶜ from rfl,sum_add_sum_compl,billSum]
  have cheap : (J.biUnion F).card ≤ (∑ i∈J,Duties w i)+J.card := by
    apply card_biUnion_le.trans
    rw [sum_congr rfl (show ∀ i∈J,(F i).card=Duties w i+1 from fun i hi => (ok.1 i hi).2.1),
      sum_add_distrib];simp
  have size : (M.erase z).card=m-1 := by rw [card_erase_of_mem zm];exact congrArg (·-1) ct
  have sum : h*(m-1) ≤ ∑ i∈M.erase z,Duties w i := by
    calc
      _ = ∑ _i∈M.erase z,h := by simp [size,Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun i _ => cost.1 i
  have := add_sum_erase M (Duties w) zm
  have eq : M.card+J.card=t := by simpa using card_sdiff_add_card_eq_card (subset_univ J)
  change M.card=m at ct
  have := card_pos.mpr (show M.Nonempty from ⟨z,zm⟩)
  rw [Nat.add_mul,one_mul]
  omega

include ori in
omit [DecidableRel A] in
theorem separateCost (K Y X : Finset V) (inc : X ⊆ K)
    (pay : Paint A Y s) (lim : K.card+s≤n) :
    PaidOff A (univ \ (K ∪ Y)) X n := by
  refine ⟨Finset.disjoint_left.mpr (fun _ h' hx =>
    (mem_sdiff.mp hx).2 (mem_union_left _ (inc h'))), (K \ X).card+s,?_,?_⟩
  · have := card_sdiff_add_card_eq_card inc;omega
  apply paySubset A _ _ _ (paintUnion A _ _ (paySet A ori (K \ X)) pay) le_rfl
  intro v hv
  obtain ⟨h',off⟩ := mem_sdiff.mp hv
  have ky : v∈K ∪ Y := Classical.byContradiction (fun e =>
    (mem_sdiff.mp h').2 (mem_sdiff.mpr ⟨mem_univ _,e⟩))
  exact mem_union.mpr ((mem_union.mp ky).imp_left (fun e => mem_sdiff.mpr ⟨e,off⟩))

def Marks (q : Fin c → V) (a : Fin t → Fin c) (J : Finset (Fin t)) :=
  (univ \ J).image (q ∘ a)

include ori in
theorem zone (a : Fin t → Fin c) (q : Fin c → V) (f : Fin l → V)
    (w : Fin b → Fin t) (onto : Function.Surjective w) (cost : Profile w h r p)
    (Z : Finset V) (J : Finset (Fin t)) (F : Fin t → Finset V)
    (mp : 0<m) (lim : Z.card≤(h+1)*(m-1)+p) (ct : (univ \ J).card=m)
    (stuck : Stalled A (Rest q f \ Z) (q ∘ a) w J F) :
    ∃ H ⊆ (Rest q f \ Z) \ J.biUnion F,
      PaidOff A H (Marks q a J) (c+t+l+b+r+p-2) ∧
      ∀ x∈Marks q a J, ∀ y∈H, ¬A y x := by
  let M := univ \ J
  have ne : M.Nonempty := card_pos.mp (ct.symm ▸ mp)
  obtain ⟨z,hz,maxz⟩ := M.exists_max_image (Duties w) ne
  let D := Duties w z
  have pos : 0<D := by
    obtain ⟨g,hg⟩ := onto z
    exact card_pos.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  let K := univ.image q ∪ univ.image f ∪ Z ∪ J.biUnion F
  let W := (Rest q f \ Z) \ J.biUnion F
  let X := Marks q a J
  let Y := W.filter fun y => ∃ i∈M,A y (q (a i))
  have sub : X ⊆ K := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_image_of_mem _ (mem_univ _))))
  have low (y) (hy : y∈Y) : (out A Y y).card < D := by
    obtain ⟨yy,i,hi,hit⟩ := mem_filter.mp hy
    have inc : out A Y y ⊆ out A W y := filter_subset_filter _ (filter_subset _ _)
    exact lt_of_le_of_lt (card_le_card inc) (lt_of_lt_of_le
      (stuck.2 i (mem_sdiff.mp hi).2 y yy hit) (maxz i hi))
  have paint := colorCost A Y (sparseContact A ori Y pos low) (fun v e' => ori v v e' e')
  have bill : K.card ≤ c+l+Z.card+(J.biUnion F).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (occupied q f) _)) _)
  have pay := occupiedCost A _ _ w cost J F stuck.1 ct z (mem_sdiff.mp hz).2
  have dlim : D≤r := cost.2.1 z
  have total : K.card+(2*D-1) ≤ c+t+l+b+r+p-2 := by unfold D at *;omega
  let H := univ \ (K ∪ Y)
  have clean (y) (hy : y∈H) : y∈W ∧ y∉Y := by
    simp only [H,K,W,Rest,mem_sdiff,mem_univ,mem_union,not_or,true_and] at hy ⊢
    tauto
  refine ⟨H,fun _ e' => (clean _ e').1,separateCost A ori K Y X sub paint total,?_⟩
  intro v hv y hy edge
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact (clean _ hy).2 (mem_filter.mpr ⟨(clean _ hy).1,i,hi,edge⟩)


/- Each old site has no incoming arcs from H. A missing outgoing
   arc is a genuine non-edge. Its colour can be shared with the site. -/
def Blank (H : Finset V) (x : V) := H.filter fun y => ¬A x y ∧ ¬A y x

def Sends (H S : Finset V) := H.filter fun y => ∀ x∈S, A x y

omit [Fintype V] in
theorem share (H : Finset V) (x : V) (pay : Paint A (Blank A H x) (e+1))
    (irr : ¬A x x) : Paint A (insert x (Blank A H x)) (e+1) := by
  obtain ⟨g,bound,diff⟩ := pay
  let f := fun y => if y=x then 0 else g y
  refine ⟨f,?_,?_⟩
  · intro y hy
    by_cases eq : y=x
    · simp [f,eq]
    simpa [f,eq] using bound _ ((mem_insert.mp hy).resolve_left eq)
  intro y hy z hz edge
  rcases mem_insert.mp hy with rfl|a
  · rcases mem_insert.mp hz with rfl|b'
    · exact (irr edge).elim
    exact ((mem_filter.mp b').2.1 edge).elim
  rcases mem_insert.mp hz with rfl|b'
  · exact ((mem_filter.mp a).2.2 edge).elim
  have yn : y≠x := by rintro rfl;exact (mem_filter.mp b').2.1 edge
  have zn : z≠x := by rintro rfl;exact (mem_filter.mp a).2.2 edge
  simpa [f,yn,zn] using diff y a z b' edge

include ori in
omit [Fintype V] in
theorem sharedUnion (H S : Finset V) (pay : ∀ x∈S, Paint A (Blank A H x) (e+1)) :
    Paint A (S.biUnion fun x => insert x (Blank A H x)) ((e+1)*S.card) := by
  induction S using Finset.induction_on with
  | empty => simpa using nilPaint A
  | @insert x S off ih =>
    rw [biUnion_insert,card_insert_of_notMem off,Nat.mul_add,mul_one,add_comm]
    exact paintUnion A _ _ (share A _ _ (pay x (mem_insert_self _ _)) (fun g => ori x x g g))
      (ih (fun y hy => pay _ (mem_insert_of_mem hy)))

include ori in
theorem reuseColors (H X : Finset V) (old : PaidOff A H X n)
    (back : ∀ x∈X, ∀ y∈H, ¬A y x) (S : Finset V) (sx : S ⊆ X)
    (pay : ∀ x∈S, Paint A (Blank A H x) (e+1)) :
    Paint A (univ \ Sends A H S) (n+e*S.card) := by
  obtain ⟨_,j,lim,base⟩ := old
  have extra := sharedUnion A ori H S pay
  have col := paintUnion A _ _ (paintUnion A _ _ base (paySet A ori (X \ S))) extra
  refine paySubset A _ _ ?_ col ?_
  · intro y hy
    by_cases inside : y∈H
    · have hole : ¬∀ x∈S,A x y := fun all =>
        (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨inside,all⟩)
      push Not at hole
      obtain ⟨x,hx,miss⟩ := hole
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_insert_of_mem
        (mem_filter.mpr ⟨inside,miss,back x (sx hx) _ inside⟩)⟩)
    by_cases ys : y∈S
    · exact mem_union_right _ (mem_biUnion.mpr ⟨y,ys,mem_insert_self _ _⟩)
    apply mem_union_left
    by_cases yx : y∈X
    · exact mem_union_right _ (mem_sdiff.mpr ⟨yx,ys⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,inside⟩,yx⟩)
  have := card_sdiff_add_card_eq_card sx
  rw [Nat.add_mul,one_mul]
  omega

include ori in
omit [DecidableRel A] in
theorem sizeAfter (G : Finset V) (pay : Paint A (univ \ G) s)
    (chi : ((n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    n≤s+G.card := by
  by_contra! small
  have no := residualChi A _ pay (d:=G.card+1) (by omega)
    (le_trans (by exact_mod_cast (show G.card+1+s≤n by omega)) chi)
  exact no (paySubset A _ _ (fun _ q => Classical.byContradiction fun e =>
    (mem_sdiff.mp q).2 (mem_sdiff.mpr ⟨mem_univ _,e⟩)) (paySet A ori G) le_rfl)

include ori in
theorem rebuildIn (H : Finset V) (hc : 1<c) (u : Fin l → Fin c)
    (pay : Paint A (univ \ H) s) (room : Need c l+s≤n)
    (chi : ((n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ (q : Fin c → V) (f : Fin l → V),
      Path A q ∧ Ends A q u f ∧ univ.image q ∪ univ.image f ⊆ H := by
  obtain ⟨q,f,path,ends,dq,df⟩ := receiver A ori _ pay hc u (le_trans (by exact_mod_cast room) chi)
  refine ⟨q,f,path,ends,?_⟩
  intro y hy
  by_contra miss
  have out' : y∈univ \ H := mem_sdiff.mpr ⟨mem_univ _,miss⟩
  exact (mem_union.mp hy).elim (fun v => Finset.disjoint_left.mp dq v out')
    (fun v => Finset.disjoint_left.mp df v out')

include ori in
theorem leafRoom (q : Fin c → V) (f : Fin l → V) (H X : Finset V)
    (hx : Disjoint X H) (x : V) (pay : Paint A (univ \ Sends A H {x}) s)
    (room : c+l+b+s≤n) (chi : ((n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    b ≤ (out A (Rest q f \ X) x).card := by
  let G := Sends A H {x}
  let K := univ.image q ∪ univ.image f
  have total : n≤s+G.card := sizeAfter A ori G pay chi
  have sub : G \ K ⊆ out A (Rest q f \ X) x := by
    intro v hv
    obtain ⟨vy,off⟩ := mem_sdiff.mp hv
    obtain ⟨vh,e'⟩ := mem_filter.mp vy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,off⟩,
      fun vx => Finset.disjoint_left.mp hx vx vh⟩,e' x (mem_singleton_self _)⟩
  have a : K.card≤c+l := occupied q f
  have := card_sdiff_add_card G K
  have := card_le_card (show G ⊆ G ∪ K from subset_union_left)
  exact le_trans (by omega) (card_le_card sub)


/- Rebuild using just the pairs of sets that have already been paid.
    The old and new placements need never be simultaneously disjoint. -/
include ori in
theorem turnAround (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (cost : Profile w h r p) (ready : Ready A a u w h p m) (mp : 0<m) (mt : m≤t)
    (hc : 1<c) (H X : Finset V) (old : PaidOff A H X s)
    (sz : X.card=m) (back : ∀ x∈X, ∀ y∈H, ¬A y x)
    (localCost : ∀ x∈X, Paint A (Blank A H x) (e+1))
    (pathCost : Need c l+(s+e*m)≤n) (leafCost : c+l+b+(s+e)≤n)
    (chi : ((n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a u w := by
  have pay := reuseColors A ori H X old back X Subset.rfl localCost
  rw [sz] at pay
  obtain ⟨q,f,path,ends,inside⟩ := rebuildIn A ori _ hc u pay pathCost chi
  have free : X ⊆ Rest q f := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun h' =>
      Finset.disjoint_left.mp old.1 hx (mem_filter.mp (inside h')).1⟩
  refine insertReserve A a u w cost ready mt (by omega) q f path ends X sz.ge free ?_ ?_
  · intro x hx
    have single := singleton_subset_iff.mpr hx
    have paid := reuseColors A ori H X old back {x} single (fun y hy => localCost _ (single hy))
    rw [card_singleton,mul_one] at paid
    exact leafRoom A ori q f H X old.1 x paid leafCost chi
  intro x hx j
  exact (mem_filter.mp (inside (mem_union_left _ (mem_image_of_mem q (mem_univ (a j)))))).2 x hx

include ori in
theorem markedFailure (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (cost : Profile w h r p) (onto : Function.Surjective w) (hc : 1<c)
    (chi : ((n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (initial : Need c l ≤ n) (no : ¬Placed A a u w) :
    ∃ (m : ℕ) (q : Fin c → V) (f : Fin l → V) (Z : Finset V)
      (J : Finset (Fin t)) (F : Fin t → Finset V) (H : Finset V),
      0<m ∧ m≤t ∧ Ready A a u w h p m ∧ Path A q ∧ Ends A q u f ∧
      Z.card≤(h+1)*(m-1)+p ∧ (univ \ J).card=m ∧
      Stalled A (Rest q f \ Z) (q ∘ a) w J F ∧
      H ⊆ (Rest q f \ Z) \ J.biUnion F ∧ PaidOff A H (Marks q a J) (c+t+l+b+r+p-2) ∧
      ∀ x∈Marks q a J, ∀ y∈H, ¬A y x := by
  obtain ⟨q,f,hq,hf,_⟩ := receiver A ori ∅ (nilPaint A) hc u
    (le_trans (by simpa using (show ((Need c l : ℕ) : ℕ∞)≤(n : ℕ∞) by exact_mod_cast initial)) chi)
  obtain ⟨m,Q,g,Z,J,F,mp,mt,ok,pq,fg,lim,ct,stuck⟩ :=
    criticalMove A ori a u w h p ⟨q,f,hq,hf⟩ no
  obtain ⟨H,sub,paid,back⟩ := zone A ori a Q g w onto cost Z J F mp lim ct stuck
  exact ⟨m,Q,g,Z,J,F,H,mp,mt,ok,pq,fg,lim,ct,stuck,sub,paid,back⟩

def Threshold (c t l b r p e : ℕ) :=
  c+t+l+b+r+p-2 + max (Need c l+e*t) (c+l+b+e)

include ori in
theorem returnAt (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (cost : Profile w h r p) (onto : Function.Surjective w) (hc : 1<c)
    (inj : Function.Injective a)
    (chi : ((Threshold c t l b r p e : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (sparse : ∀ q, Path A q → ∀ i, Paint A (Blank A univ (q (a i))) (e+1)) :
    Placed A a u w := by
  by_contra no
  obtain ⟨m,q,_,_,J,_,H,mp,mt,ready,path,_,_,ct,_,_,paid,back⟩ :=
    markedFailure A ori a u w cost onto hc chi (by unfold Threshold;omega) no
  have card : (Marks q a J).card=m := by
    unfold Marks
    rw [card_image_of_injective _ (path.1.comp inj),ct]
  apply no
  apply turnAround A ori a u w cost ready mp mt hc H _ paid card back (e:=e) _ _ _ chi
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact paySubset A _ _ (filter_subset_filter _ (subset_univ _)) (sparse q path i) le_rfl
  · have := Nat.mul_le_mul_left e mt
    unfold Threshold
    omega
  unfold Threshold
  omega


/- Return to the original digraph. Only the non-neighbours in BOTH
   directions enter the hypothesis. -/
noncomputable def Remote (D : Digraph V) (x : V) :=
  univ.filter fun y => y≠x ∧ ¬D.Adj x y ∧ ¬D.Adj y x

include ori in
theorem undirectedCost (D : Digraph V) (sub : ∀ x y,A x y → D.Adj y x)
    (same : fromRel A = fromRel D.Adj) (x : V)
    (low : Cheap D (Remote D x) (e+1)) :
    Paint A (Blank A univ x) (e+1) := by
  have small := reversePaint A sub (fun v e' => ori v v e' e') _ low
  have off : (Blank A univ x).erase x ⊆ Remote D x := by
    intro y hy
    obtain ⟨ne,blank⟩ := mem_erase.mp hy
    have bad : ¬(fromRel D.Adj).Adj x y := by
      rw [←same,fromRel_adj]
      exact fun edge => edge.2.elim (mem_filter.mp blank).2.1 (mem_filter.mp blank).2.2
    rw [fromRel_adj] at bad
    exact mem_filter.mpr ⟨mem_univ _,ne,fun a => bad ⟨Ne.symm ne,.inl a⟩,
      fun a => bad ⟨Ne.symm ne,.inr a⟩⟩
  let L := Blank A univ x
  have eq : Blank A (L.erase x) x=L.erase x := by
    ext y
    exact ⟨fun hy => (mem_filter.mp hy).1,
      fun hy => mem_filter.mpr ⟨hy,(mem_filter.mp (mem_erase.mp hy).2).2⟩⟩
  have col : Paint A (Blank A (L.erase x) x) (e+1) := by
    rw [eq];exact paySubset A _ _ off small le_rfl
  have add := share A _ _ col (fun e' => ori _ _ e' e')
  rw [eq,insert_erase (show x∈L from mem_filter.mpr ⟨mem_univ _,
    fun g => ori _ _ g g,fun g => ori _ _ g g⟩)] at add
  exact add

theorem returnHost (D : Digraph V) (T : Digraph (Fin k))
    (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (iso : Fin k ≃ Tree c t l b)
    (arcs : ∀ x y,T.Adj x y → Edge a u w (iso y) (iso x))
    (cost : Profile w h r p) (onto : Function.Surjective w) (hc : 1<c)
    (inj : Function.Injective a)
    (chi : ((Threshold c t l b r p e : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (sparse : ∀ x, Cheap D (Remote D x) (e+1)) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have es (x y) (edge : E.Adj x y) : D.Adj y x := sub _ _ edge
  rw [mirror D] at eq
  rw [←eq] at chi
  obtain ⟨g,gi,ga⟩ := returnAt E.Adj asym a u w cost onto hc inj chi
    (fun q _ i => undirectedCost E.Adj asym D es eq _ (sparse (q (a i))))
  exact ⟨g ∘ iso,gi.comp iso.injective,fun x y edge => es _ _ (ga _ _ (arcs _ _ edge))⟩

theorem atBurrCost (D : Digraph V) (T : Digraph (Fin k))
    (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (iso : Fin k ≃ Tree c t l b)
    (arcs : ∀ x y,T.Adj x y → Edge a u w (iso y) (iso x))
    (cost : Profile w h r p) (onto : Function.Surjective w) (hc : 1<c)
    (inj : Function.Injective a)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (sparse : ∀ x, Cheap D (Remote D x) (e+1))
    (leafCost : r+p+e≤t) (pathCost : Need c l+e*t+r+p≤k) :
    ContainsSubdigraph D T := by
  have sz : k=c+(t+l)+b := by simpa [Tree,Branch] using Fintype.card_congr iso
  have bound : Threshold c t l b r p e≤2*k-2 := by unfold Threshold;omega
  exact returnHost D T a u w iso arcs cost onto hc inj (le_trans (by exact_mod_cast bound) chi) sparse

theorem unitFull (D : Digraph V) (T : Digraph (Fin k)) (ht : 1<t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-t : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (sparse : ∀ x, Cheap D (Remote D x) 2) :
    ContainsSubdigraph D T := by
  obtain ⟨_,_,sz,_⟩ := sizes T shape (by omega)
  obtain ⟨iso,a,u,w,inj,onto,arcs⟩ := shape
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a (inj rfl)
  have cost : Profile w 1 1 0 := by simp [Profile,ones w onto]
  have bound : Threshold c t 0 t 1 0 1≤2*k-t := by simp [Threshold,Need];omega
  exact returnHost D T a u w iso arcs cost onto (by omega) (inj rfl)
    (le_trans (by exact_mod_cast bound) chi) sparse

theorem equalLoads (D : Digraph V) (T : Digraph (Fin k))
    (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin b → Fin t)
    (iso : Fin k ≃ Tree c t 0 b)
    (arcs : ∀ x y,T.Adj x y → Edge a u w (iso y) (iso x))
    (equal : ∀ i,Duties w i=r) (onto : Function.Surjective w) (hc : 1<c)
    (inj : Function.Injective a)
    (chi : ((2*k-t+r+e-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (sparse : ∀ x, Cheap D (Remote D x) (e+1)) (le : e≤r) :
    ContainsSubdigraph D T := by
  have sz : k=c+(t+0)+b := by simpa [Tree,Branch] using Fintype.card_congr iso
  have size : r*t=b := by simpa [equal,Nat.mul_comm] using billSum w
  have cost : Profile w r r 0 := ⟨fun i => (equal i).ge,fun i => (equal i).le,by omega⟩
  have bound : Threshold c t 0 b r 0 e≤2*k-t+r+e-2 := by
    have := Nat.mul_le_mul_right t le
    unfold Threshold
    rw [show Need c 0=c by simp [Need]]
    omega
  exact returnHost D T a u w iso arcs cost onto hc inj
    (le_trans (by exact_mod_cast bound) chi) sparse


/- The obstruction for an actual second receiver. Once equal-load
   stars can be reserved, Hall failure forces a rectangle of NONEDGES,
   not just arcs in the wrong direction. -/
def Rectangle (X : Finset V) (x : Fin t → V) (m : ℕ) :=
  ∃ (B : Finset V) (I : Finset (Fin t)), B ⊆ X ∧ B.Nonempty ∧ I.Nonempty ∧
    I.card≤m ∧ m < B.card+I.card ∧
    ∀ v∈B,∀ i∈I, ¬A v (x i) ∧ ¬A (x i) v

omit [DecidableEq V] [DecidableRel A] [Fintype V] in
theorem centers (W X : Finset V) (d : Fin t → ℕ) (T : Finset (Fin t))
    (U : Fin t → Finset V) (ok : Stock A W X d T U) (v : V) :
    ∃ g : Fin t → V, Set.InjOn g ↑T ∧ ∀ i∈T,
      g i∈X ∧ g i∈U i ∧ ∀ z∈U i, z≠g i → A (g i) z := by
  let : Nonempty V := ⟨v⟩
  have yes (i) (hi : i∈T) : ∃ x, x∈X ∧ x∈U i ∧ ∀ z∈U i, z≠x → A x z := by
    obtain ⟨x,hx,mem,ed⟩ := (ok.1 _ hi).2.2
    exact ⟨x,mem,hx,ed⟩
  choose! g good using yes
  refine ⟨g,?_,good⟩
  intro i hi j hj eq
  by_contra ne
  have mem : g i∈U j := by rw [eq];exact (good j hj).2.1
  exact Finset.disjoint_left.mp (ok.2 _ hi _ hj ne) (good i hi).2.1 mem

omit [Fintype V] in
theorem menuOrRect (W X : Finset V) (x : Fin t → V) (d : Fin t → ℕ)
    (eq : ∀ i,d i=r) (T J : Finset (Fin t)) (U : Fin t → Finset V)
    (ok : Stock A W X d T U) (small : J.card≤T.card) (z : Fin t)
    (back : ∀ v∈X, ∀ i, ¬A (x i) v) :
    Can A (T.biUnion U) x d J ∨ Rectangle A X x T.card := by
  obtain ⟨g,inj,good⟩ := centers A W X d T U ok (x z)
  let L := fun i => T.filter fun j => A (g j) (x i)
  by_cases hall : HallOn L J
  · left
    obtain ⟨f,fi,mem⟩ := assign L J hall z
    have ft (i) (hi : i∈J) : f i∈T := (mem_filter.mp (mem i hi)).1
    refine ⟨fun i => U (f i),?_,fun i hi j hj ne =>
      ok.2 _ (ft i hi) _ (ft j hj) (fun same => ne (fi hi hj same))⟩
    intro i hi
    have sub : U (f i) ⊆ T.biUnion U := fun _ h' => mem_biUnion.mpr ⟨_,ft i hi,h'⟩
    obtain ⟨_,hu,arcs⟩ := good _ (ft i hi)
    have ct := (ok.1 _ (ft i hi)).2.1
    rw [eq] at ct
    exact ⟨sub,ct.trans (by rw [eq]),_,hu,
      mem_filter.mpr ⟨sub hu,(mem_filter.mp (mem i hi)).2⟩,arcs⟩
  right
  unfold HallOn at hall
  push Not at hall
  obtain ⟨I,ij,low⟩ := hall
  let K := T \ I.biUnion L
  have sub : K ⊆ T := sdiff_subset
  have tall : I.card≤T.card := (card_le_card ij).trans small
  have count : K.card+(I.biUnion L).card≥T.card := by
    rw [show K=T \ I.biUnion L from rfl,card_sdiff_add_card]
    exact card_le_card subset_union_left
  have size : (K.image g).card=K.card :=
    card_image_of_injOn (fun _ a _ b' same => inj (sub a) (sub b') same)
  refine ⟨K.image g,I,image_subset_iff.mpr (fun i hi => (good _ (sub hi)).1),
    card_pos.mp (by omega),card_pos.mp (by omega),tall,by omega,?_⟩
  intro y hy i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact ⟨fun edge => (mem_sdiff.mp hj).2 (mem_biUnion.mpr
    ⟨i,hi,mem_filter.mpr ⟨sub hj,edge⟩⟩),back _ (good _ (sub hj)).1 _⟩

theorem forceRect (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (cost : Profile w h r p) (eq : ∀ i,Duties w i=r) (no : ¬Placed A a u w)
    (ready : Ready A a u w h p m) (mt : m≤t) (ht : 0<t)
    (q : Fin c → V) (f : Fin l → V) (path : Path A q) (ends : Ends A q u f)
    (X : Finset V) (enough : m≤X.card) (xin : X ⊆ Rest q f)
    (leaves : ∀ y∈X, r*m ≤ (out A (Rest q f \ X) y).card)
    (back : ∀ v∈X,∀ i, ¬A (q (a i)) v) : Rectangle A X (q ∘ a) m := by
  obtain ⟨T,ct,_⟩ := topMenu (Duties w) mt
  have cap : (∑ i∈T,Duties w i)=r*m := by simp [eq,ct,Nat.mul_comm]
  obtain ⟨U,ok⟩ := stockUp A (Rest q f) X (Duties w) T (by omega) xin (q (a ⟨0,ht⟩))
    (fun y hy => cap.le.trans (leaves _ hy))
  obtain ⟨sub,bill⟩ := stockBill A _ _ w cost _ _ ok
  rw [ct] at bill
  obtain ⟨J,small,old⟩ := ready q f path ends _ bill
  rcases menuOrRect A _ X (q ∘ a) (Duties w) eq T (univ \ J) U ok (by omega) ⟨0,ht⟩ back with yes|bad
  · exfalso
    apply no
    apply realize A q path a u w f ends
    exact combine A _ _ _ _ _ J (univ \ J) old yes sdiff_subset sub sdiff_disjoint
      (by ext;simp)
  rwa [ct] at bad


/- If no copy exists at the Burr threshold, every receiver built
   in H must hit a genuine non-edge rectangle, unless a single old
   site has a very expensive set of non-neighbours in H. -/
include ori in
theorem unitObstruction (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (hc : 1<c) (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (no : ¬Placed A a u w) :
    ∃ (m : ℕ) (p : Fin c → V) (J : Finset (Fin t)) (H : Finset V),
      let X := Marks p a J
      0<m ∧ m≤t ∧ X.card=m ∧ Path A p ∧ Disjoint (univ.image p) H ∧
      (∀ x∈X,∀ y∈H,¬A y x) ∧ ¬Paint A H (c+2*t-2) ∧
      (∃ q : Fin c → V, Path A q ∧ univ.image q ⊆ H) ∧
      ((∃ x∈X, ¬Paint A (Blank A H x) (2*t-m)) ∨
        ((∀ q : Fin c → V, Path A q → univ.image q ⊆ H → Rectangle A X (q ∘ a) m) ∧
         ∀ e, e*m≤2*t-1 → ∃ x∈X, ¬Paint A (Blank A H x) (e+1))) := by
  have cost : Profile w 1 1 0 := by simp [Profile,ones w onto]
  have need : Need c 0=c := by simp [Need]
  obtain ⟨m,p',f,Z,J,F,H,mp,mt,ready,path,_,_,ct,_,sub,paid,back⟩ :=
    markedFailure A ori a u w cost onto hc chi (by omega) no
  let X := Marks p' a J
  have size : X.card=m := by
    unfold X Marks
    rw [card_image_of_injective _ (path.1.comp inj),ct]
  have off : Disjoint (univ.image p') H := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv vh
    exact (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (sub vh)).1).1).2 (mem_union_left _ hv)
  let N := c+t+0+t+1+0-2
  have cheap : Paint A (univ \ H) N := by
    obtain ⟨_,j,lim,pay⟩ := paid
    exact afterCost A ori _ X pay (by change X.card+j≤N at lim;omega)
  have high : ¬Paint A H (c+2*t-2) := by
    have use := residualChi A _ cheap (d:=c+2*t-1) (by omega)
      (le_trans (by exact_mod_cast (show c+2*t-1+N≤2*(c+t+0+t)-2 by unfold N;omega)) chi)
    exact fun g => use (paySubset A _ _ (fun _ q => Classical.byContradiction fun e' =>
      (mem_sdiff.mp q).2 (mem_sdiff.mpr ⟨mem_univ _,e'⟩)) g (by omega))
  obtain ⟨q,_,pathQ,_,inside⟩ := rebuildIn A ori _ hc u cheap (by unfold N;omega) chi
  refine ⟨m,p',J,H,mp,mt,size,path,off,back,high,⟨q,pathQ,subset_union_left.trans inside⟩,?_⟩
  by_cases bad : ∃ x∈X, ¬Paint A (Blank A H x) (2*t-m)
  · exact .inl bad
  push Not at bad
  have all (q : Fin c → V) (qpath : Path A q) (inH : univ.image q ⊆ H) :
      Rectangle A X (q ∘ a) m := by
    have free : X ⊆ Rest q f := by
      intro y hy
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      intro hit
      rcases mem_union.mp hit with inside'|ef
      · exact Finset.disjoint_left.mp paid.1 hy (inH inside')
      obtain ⟨i,_⟩ := mem_image.mp ef
      exact Fin.elim0 i
    have ends : Ends A q u f := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    refine forceRect A a u w cost (by simp [ones w onto]) no ready mt (by omega)
      q f qpath ends X size.ge free ?_ ?_
    · intro y hy
      have single := singleton_subset_iff.mpr hy
      have use := reuseColors A ori H X paid back {y} single (e:=2*t-m-1) (fun z hz => by
        rw [show 2*t-m-1+1=2*t-m by omega];exact bad _ (single hz))
      rw [card_singleton,mul_one] at use
      apply leafRoom A ori q f H X paid.1 y use _ chi
      rw [one_mul];omega
    intro v hv i
    exact back _ hv _ (inH (mem_image_of_mem _ (mem_univ _)))
  refine .inr ⟨all,?_⟩
  intro e amount
  by_contra! small
  have pay := reuseColors A ori H X paid back X Subset.rfl small
  rw [size] at pay
  obtain ⟨Q,_,pq,_,direct⟩ := rebuildIn A ori _ hc u pay (by omega) chi
  have inside' : univ.image Q ⊆ Sends A H X := subset_union_left.trans direct
  obtain ⟨B,I,subB,⟨x,hx⟩,⟨i,hi⟩,_,_,absent⟩ :=
    all Q pq (inside'.trans (filter_subset _ _))
  exact (absent x hx i hi).1
    ((mem_filter.mp (inside' (mem_image_of_mem Q (mem_univ (a i))))).2 x (subB hx))


/- Centers needed on the new spine can be kept outside exceptions.
   The deleted vertices are isolated in the cut digraph. -/
theorem shadeCut (S : Finset V) (x : V) (off : x∉S)
    (cheap : Paint A (Blank A (univ \ S) x) (e+1)) :
    Paint (Cut A S) (Blank (Cut A S) univ x) (e+1) := by
  have sub (v) (hv : v∈Blank (Cut A S) univ x) (no : v∉S) :
      v∈Blank A (univ \ S) x := by
    obtain ⟨u',h',g⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨u',no⟩,fun a => h' ⟨a,off,no⟩,fun a => g ⟨a,no,off⟩⟩
  obtain ⟨p,lim,good⟩ := cheap
  refine ⟨fun v => if v∈S then 0 else p v,?_,?_⟩
  · intro v hv
    by_cases inS : v∈S
    · simp [inS]
    simpa [inS] using lim _ (sub v hv inS)
  intro v hv w hw ed
  simp only [if_neg ed.2.1,if_neg ed.2.2]
  exact good _ (sub v hv ed.2.1) _ (sub w hw ed.2.2) ed.1

include ori in
theorem deleteBad (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (hc : 1<c) (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (S : Finset V) (pay : Paint A S s) (step : s+2≤t)
    (small : ∀ x∉S, Paint A (Blank A (univ \ S) x) 2) : Placed A a u w := by
  let R := Cut A S
  have asym : ∀ x y,R x y → ¬R y x := fun _ _ h' g => ori _ _ h'.1 g.1
  let n := 2*c+3*t-1
  have high := cutChi A ori S pay (r:=n) (by unfold n;omega)
    (le_trans (by exact_mod_cast (show n+1+s≤2*(c+t+0+t)-2 by unfold n;omega)) chi)
  have lim : Threshold c t 0 t 1 0 1 ≤ n+1 := by simp [Threshold,Need,n];omega
  have cost : Profile w 1 1 0 := by simp [Profile,ones w onto]
  have sparse (q) (path : Path R q) (i) : Paint R (Blank R univ (q (a i))) 2 := by
    have cut := (cutPath A S q hc path).2
    have off := Finset.disjoint_left.mp cut (mem_image_of_mem q (mem_univ (a i)))
    exact shadeCut A S _ off (small _ off)
  obtain ⟨g,gi,ga⟩ := returnAt R asym a u w cost onto hc inj
    (le_trans (by exact_mod_cast lim) high) sparse
  exact ⟨g,gi,fun x y edge => (ga x y edge).1⟩

include ori in
theorem outsideBlank (D : Digraph V) (sub : ∀ x y,A x y → D.Adj y x)
    (same : fromRel A = fromRel D.Adj) (x : V) (S : Finset V)
    (low : Cheap D (Remote D x \ S) 2) : Paint A (Blank A (univ \ S) x) 2 := by
  have col := reversePaint A sub (fun v e' => ori v v e' e') _ low
  let H := Blank A (univ \ S) x
  have inc : H.erase x ⊆ Remote D x \ S := by
    intro y hy
    obtain ⟨ne,blank⟩ := mem_erase.mp hy
    have bad : ¬(fromRel D.Adj).Adj x y := by
      rw [←same,fromRel_adj]
      exact fun edge => edge.2.elim (mem_filter.mp blank).2.1 (mem_filter.mp blank).2.2
    rw [fromRel_adj] at bad
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne,fun a => bad ⟨Ne.symm ne,.inl a⟩,
      fun a => bad ⟨Ne.symm ne,.inr a⟩⟩,(mem_sdiff.mp (mem_filter.mp blank).1).2⟩
  have eq : Blank A (H.erase x) x=H.erase x := by
    ext y
    exact ⟨fun hy => (mem_filter.mp hy).1,
      fun hy => mem_filter.mpr ⟨hy,(mem_filter.mp (mem_erase.mp hy).2).2⟩⟩
  have pay : Paint A (Blank A (H.erase x) x) 2 := by
    rw [eq];exact paySubset A _ _ inc col le_rfl
  have add := share A _ _ pay (fun a => ori _ _ a a)
  rw [eq] at add
  exact paySubset A H _ (fun y hy => by
    by_cases same : y=x
    · exact mem_insert.mpr (.inl same)
    exact mem_insert_of_mem (mem_erase.mpr ⟨same,hy⟩)) add le_rfl

theorem unitExceptions (D : Digraph V) (T : Digraph (Fin k)) (ht : 1<t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (S : Finset V) (del : Cheap D S (t-2))
    (small : ∀ x∉S, Cheap D (Remote D x \ S) 2) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨_,_,sz,_⟩ := sizes T shape (by omega)
  obtain ⟨iso,a,u,w,inj,onto,arcs⟩ := shape
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a (inj rfl)
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have es (x y) (edge : E.Adj x y) : D.Adj y x := sub _ _ edge
  rw [mirror D] at eq
  rw [←eq,show k=c+t+0+t by omega] at chi
  have pay := reversePaint E.Adj es (fun v e' => asym v v e' e') S del
  obtain ⟨g,gi,ga⟩ := deleteBad E.Adj asym a u w (by omega) (inj rfl) onto chi S pay
    (by omega) (fun x hx => outsideBlank E.Adj asym D es eq x S (small x hx))
  exact ⟨g ∘ iso,gi.comp iso.injective,fun x y edge => es _ _ (ga _ _ (arcs _ _ edge))⟩


/- A counterexample to the unit family must pack disjoint
   obstructions, with a center completely isolated from a 3-critical
   induced subgraph of the underlying graph. -/
def Patch (D : Digraph V) (B : Finset V) :=
  ∃ x, ∃ F ⊆ Remote D x, B=insert x F ∧ ¬Cheap D F 2 ∧ Cheap D B 3 ∧
    ∀ v∈F, Cheap D (F.erase v) 2

omit [DecidableRel A] [Fintype V] [DecidableEq V] in
theorem toCheapAux (D : Digraph V) (same : fromRel A = fromRel D.Adj)
    (X : Finset V) (col : Paint A X s) :
    (fromRel (fun x y : ↥X => D.Adj x.val y.val)).Colorable s := by
  obtain ⟨p,lim,good⟩ := col
  let f : ↥X → Fin s := fun x => ⟨p x.val,lim _ x.property⟩
  refine ⟨Coloring.mk f ?_⟩
  intro x y edge eq
  obtain ⟨ne,arcs⟩ := (fromRel_adj _ _ _).mp edge
  have adj : (fromRel A).Adj x.val y.val := by
    rw [same,fromRel_adj]
    exact ⟨fun a => ne (Subtype.ext a),arcs⟩
  have e' : p x.val=p y.val := congrArg Fin.val eq
  exact ((fromRel_adj _ _ _).mp adj).2.elim (fun e'' => good _ x.property _ y.property e'' e')
    (fun e'' => good _ y.property _ x.property e'' e'.symm)

include ori in
theorem smallPatch (D : Digraph V) (sub : ∀ x y,A x y → D.Adj y x)
    (same : fromRel A = fromRel D.Adj) (S : Finset V) (x : V) (off : x∉S)
    (bad : ¬Cheap D (Remote D x \ S) 2) :
    ∃ B, Disjoint B S ∧ Patch D B ∧ Paint A B 3 := by
  let R := Remote D x \ S
  let L := R.powerset.filter fun F => ¬Paint A F 2
  have rn : ¬Paint A R 2 := fun col => bad (toCheapAux A D same R col)
  have large : R∈L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,rn⟩
  obtain ⟨F,hf,mn⟩ := L.exists_min_image Finset.card ⟨R,large⟩
  have fr := mem_powerset.mp (mem_filter.mp hf).1
  have no := (mem_filter.mp hf).2
  have cheap (v) (hv : v∈F) : Paint A (F.erase v) 2 := by
    by_contra fail
    have le := mn _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset v F).trans fr),fail⟩)
    have := card_erase_add_one hv
    omega
  have ne : F.Nonempty := by
    by_contra empty
    exact no (paySubset A _ _ (by rw [not_nonempty_iff_eq_empty.mp empty])
      (nilPaint A) (by decide))
  obtain ⟨v,hv⟩ := ne
  have fp : Paint A F 3 := by
    have h' := paintMark A ori _ v (cheap v hv)
    rwa [insert_erase hv] at h'
  have hit : F ⊆ Remote D x := fr.trans sdiff_subset
  have eq : Blank A F x=F := by
    apply filter_true_of_mem
    intro y hy
    obtain ⟨_,_,no1,no2⟩ := mem_filter.mp (hit hy)
    exact ⟨fun g => no2 (sub _ _ g),fun g => no1 (sub _ _ g)⟩
  have pay : Paint A (insert x F) 3 := by
    have cl : Paint A (Blank A F x) 3 := eq.symm ▸ fp
    have join := share A F x cl (fun g => ori _ _ g g)
    rwa [eq] at join
  refine ⟨insert x F,Finset.disjoint_left.mpr ?_,⟨x,F,hit,rfl,?_,toCheapAux A D same _ pay,
    fun i hi => toCheapAux A D same _ (cheap i hi)⟩,pay⟩
  · intro y hy ys
    rcases mem_insert.mp hy with rfl|hy
    · exact off ys
    exact (mem_sdiff.mp (fr hy)).2 ys
  exact fun col => no (reversePaint A sub (fun z g => ori z z g g) F col)

include ori in
theorem manyPatches (D : Digraph V) (sub : ∀ x y,A x y → D.Adj y x)
    (same : fromRel A = fromRel D.Adj)
    (must : ∀ S, Paint A S (t-2) → ∃ x∉S, ¬Cheap D (Remote D x \ S) 2)
    (m : ℕ) (S : Finset V) (paid : Paint A S s) (budget : s+3*m≤t+1) :
    ∃ L : List (Finset V), L.length=m ∧ L.Pairwise Disjoint ∧
      ∀ B∈L, Disjoint B S ∧ Patch D B := by
  induction m generalizing S s with
  | zero => exact ⟨[],by simp⟩
  | succ m ih =>
    obtain ⟨x,off,bad⟩ := must S (paySubset A _ _ Subset.rfl paid (by omega))
    obtain ⟨B,sep,blk,pay⟩ := smallPatch A ori D sub same S x off bad
    obtain ⟨L,len,apart,inside⟩ := ih _ (paintUnion A _ _ paid pay) (by omega)
    refine ⟨B::L,by simp [len],List.pairwise_cons.mpr ⟨?_,apart⟩,?_⟩
    · intro F hf
      exact ((inside F hf).1.mono_right subset_union_right).symm
    intro F hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact ⟨sep,blk⟩
    exact ⟨(inside F hf).1.mono_right subset_union_left,(inside F hf).2⟩

theorem forcedPatches (D : Digraph V) (T : Digraph (Fin k)) (ht : 1<t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (no : ¬ContainsSubdigraph D T) :
    ∃ L : List (Finset V), L.length=(t+1)/3 ∧ L.Pairwise Disjoint ∧
      ∀ B∈L, Patch D B := by
  classical
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have es (x y) (edge : E.Adj x y) : D.Adj y x := sub _ _ edge
  rw [mirror D] at eq
  have must (S) (col : Paint E.Adj S (t-2)) : ∃ x∉S, ¬Cheap D (Remote D x \ S) 2 := by
    by_contra! small
    exact no (unitExceptions D T ht shape chi S (toCheapAux E.Adj D eq _ col) small)
  obtain ⟨L,len,apart,all⟩ :=
    manyPatches E.Adj asym D es eq must ((t+1)/3) ∅ (nilPaint E.Adj) (by omega)
  exact ⟨L,len,apart,fun B hb => (all B hb).2⟩


/- One can take the mandatory transitive triangles OUTSIDE all
   these induced subgraphs, even when they have many vertices. -/
theorem patchCost (D : Digraph V) (L : List (Finset V)) (valid : ∀ B∈L, Patch D B) :
    ∃ S : Finset V, (∀ B∈L, B ⊆ S) ∧ Cheap D S (3*L.length) := by
  classical
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have es (x y) (edge : E.Adj x y) : D.Adj y x := sub _ _ edge
  rw [mirror D] at eq
  induction L with
  | nil => exact ⟨∅,by simp,toCheapAux E.Adj D eq _ (nilPaint E.Adj)⟩
  | cons B L ih =>
    obtain ⟨S,inc,col⟩ := ih (fun _ e' => valid _ (List.mem_cons_of_mem _ e'))
    obtain ⟨_,_,_,_,_,pay,_⟩ := valid B (List.mem_cons_self ..)
    refine ⟨S ∪ B,?_,?_⟩
    · intro T ht
      exact (List.mem_cons.mp ht).elim (fun h' => h'.symm ▸ subset_union_right)
        (fun h' => (inc _ h').trans subset_union_left)
    rw [List.length_cons,Nat.mul_add,mul_one]
    exact toCheapAux E.Adj D eq _ (paintUnion E.Adj _ _
      (reversePaint E.Adj es (fun x h' => asym x x h' h') _ col)
      (reversePaint E.Adj es (fun x h' => asym x x h' h') _ pay))

theorem simultaneous (D : Digraph V) (T : Digraph (Fin k)) (ht : 2<t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (no : ¬ContainsSubdigraph D T) :
    ∃ (L : List (Finset V)) (S : Finset V), L.length=(t+1)/3 ∧
      L.Pairwise Disjoint ∧ (∀ B∈L,Patch D B ∧ B ⊆ S) ∧ Cheap D S (3*L.length) ∧
      let W := (↑S : Set V)ᶜ
      let R := fun i j : ↥W => D.Adj i.val j.val
      let s := 3*L.length
      (∃ x : ↥W, Fan R x (budget t true-s)) ∧
      ((2*t<c+s ∧ ∃ x, Pairs R (fun y => x≠y ∧ R x y) (2*t-1-s)) ∨
      (budget t true-s+1<c ∧ ∃ x, Pairs R (fun y => x≠y ∧ R y x) (budget t true-s))) := by
  obtain ⟨L,len,sep,ok⟩ := forcedPatches D T (by omega) shape chi no
  obtain ⟨S,sub,pay⟩ := patchCost D L ok
  have lim : 3*L.length≤budget t true := by
    simp [budget,len]
    by_cases a : t=3
    · subst t;decide
    by_cases b' : t=4
    · subst t;decide
    omega
  let W := (↑S : Set V)ᶜ
  have col : (fromRel (fun x y : ↥(Wᶜ) => D.Adj x.val y.val)).Colorable (3*L.length) := by
    unfold W;rw [compl_compl];exact pay
  exact ⟨L,S,len,sep,fun B hb => ⟨ok B hb,sub B hb⟩,pay,
    obstructionFan D (by omega) chi T (.inl shape) no lim W col,
    afterDeletion D (by omega) chi T shape no lim W col⟩

#print axioms billSum
#print axioms excess
#print axioms topMenu
#print axioms fitMenu
#print axioms leafSets
#print axioms stockUp
#print axioms reduceGift
#print axioms deploy
#print axioms stockBill
#print axioms insertReserve
#print axioms canMore
#print axioms minLevel
#print axioms criticalMove
#print axioms occupiedCost
#print axioms separateCost
#print axioms zone
#print axioms share
#print axioms sharedUnion
#print axioms reuseColors
#print axioms sizeAfter
#print axioms rebuildIn
#print axioms leafRoom
#print axioms turnAround
#print axioms markedFailure
#print axioms returnAt
#print axioms undirectedCost
#print axioms returnHost
#print axioms atBurrCost
#print axioms unitFull
#print axioms equalLoads
#print axioms centers
#print axioms menuOrRect
#print axioms forceRect
#print axioms unitObstruction
#print axioms shadeCut
#print axioms deleteBad
#print axioms outsideBlank
#print axioms unitExceptions
#print axioms toCheapAux
#print axioms smallPatch
#print axioms manyPatches
#print axioms forcedPatches
#print axioms patchCost
#print axioms simultaneous
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return
