import CVBundle
/- Burr P5, CW. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Reserve the parents only. The private leaves can be chosen after
   truncating the first packing. The two omitted pairs use a common
   region outside their two receiving sets, even for short spines. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
set_option maxHeartbeats 3000000

variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {c t k n m d s r b l h p : ℕ}

/- A monotone schedule with a small floor for the first two levels.
   Here and in the critical step we adapt B339. -/
def Deferred (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t) (m : ℕ) :=
  ∀ (q : Fin c → V) (f : Fin l → V), Path A q → Ends A q u f →
  ∀ Z : Finset V, Z.card≤max m 4 →
  ∃ J, (univ \ J).card≤m ∧ Can A (Rest q f \ Z) (q ∘ a) (Duties w) J

theorem first (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (start : ∃ q f, Path A q ∧ Ends A q u f) (no : ¬Placed A a u w) :
    ∃ m, 0<m ∧ m≤t ∧ Deferred A a u w m ∧ ¬Deferred A a u w (m-1) := by
  have base : Deferred A a u w t := by
    intro q f path ends Z lim
    exact ⟨∅,by simp,fun _ => ∅,by simp [Packed]⟩
  have existsR : ∃ n, Deferred A a u w n := ⟨t,base⟩
  let j := Nat.find existsR
  have ok : Deferred A a u w j := Nat.find_spec existsR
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
theorem stall (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (start : ∃ q f, Path A q ∧ Ends A q u f) (no : ¬Placed A a u w) :
    ∃ (m : ℕ) (q : Fin c → V) (f : Fin l → V) (Z : Finset V) (J : Finset (Fin t))
      (F : Fin t → Finset V), 0<m ∧ m≤t ∧ Deferred A a u w m ∧
      Path A q ∧ Ends A q u f ∧ Z.card≤max (m-1) 4 ∧ (univ \ J).card=m ∧
      Stalled A (Rest q f \ Z) (q ∘ a) w J F := by
  obtain ⟨m,pos,mt,ok,bad⟩ := first A a u w start no
  unfold Deferred at bad
  push Not at bad
  obtain ⟨q,f,hq,hf,Z,lim,lower⟩ := bad
  obtain ⟨I,small,U,packed⟩ := ok q f hq hf Z
    (by omega)
  have fail : ¬Can A (Rest q f \ Z) (q ∘ a) (Duties w) univ :=
    fun yes => no (realize A q hq a u w f hf (canMore A _ _ _ _ _ yes sdiff_subset))
  obtain ⟨J,F,ij,_,good,_,stop⟩ := extendMax A (fun _ e => ori _ _ e e) _ _ _ _ U packed fail
  have le : (univ \ J).card ≤ m := (card_le_card (sdiff_subset_sdiff Subset.rfl ij)).trans small
  have gt : m-1 < (univ \ J).card := by
    by_contra! lo
    exact lower J lo ⟨F,good⟩
  exact ⟨m,q,f,Z,J,F,pos,mt,ok,hq,hf,lim,by omega,good,stop⟩


/- The bookkeeping of B340 with the actual cost of the forbidden set.
   For one leaf per site and m at least five, this is k-m. -/
include ori in
theorem account (a : Fin t → Fin c) (q : Fin c → V) (f : Fin l → V)
    (w : Fin b → Fin t) (onto : Function.Surjective w) (cost : Profile w 1 1 0)
    (Z : Finset V) (J : Finset (Fin t)) (F : Fin t → Finset V)
    (mp : 0<m) (lim : Z.card≤max (m-1) 4) (ct : (univ \ J).card=m)
    (bill : c+t+l+b+max (m-1) 4+1 ≤ n+2*m)
    (stuck : Stalled A (Rest q f \ Z) (q ∘ a) w J F) :
    ∃ H ⊆ (Rest q f \ Z) \ J.biUnion F,
      PaidOff A H (Marks q a J) n ∧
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
  have spent : K.card ≤ c+l+Z.card+(J.biUnion F).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (occupied q f) _)) _)
  have pay := occupiedCost A _ _ w cost J F stuck.1 ct z (mem_sdiff.mp hz).2
  have dlim : D≤1 := cost.2.1 z
  have total : K.card+(2*D-1) ≤ n := by unfold D at *;omega
  let H := univ \ (K ∪ Y)
  have clean (y) (hy : y∈H) : y∈W ∧ y∉Y := by
    simp only [H,K,W,Rest,mem_sdiff,mem_univ,mem_union,not_or,true_and] at hy ⊢
    tauto
  refine ⟨H,fun _ e' => (clean _ e').1,separateCost A ori K Y X sub paint total,?_⟩
  intro v hv y hy edge
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact (clean _ hy).2 (mem_filter.mpr ⟨(clean _ hy).1,i,hi,edge⟩)



variable {a : Fin t → Fin c} {u : Fin 0 → Fin c} {w : Fin t → Fin t}
  {H X P F K M N : Finset V} {q : Fin c → V}

/- A form of B368 allowing extra forbidden vertices after seeing
   the actual placement. -/
include ori in
theorem leavesAfter (paid : PaidOff A H X s)
    (back : ∀ x∈X, ∀ y∈H, ¬A y x) (thin : Four A)
    (chi : ((n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (path : Path A q) (F : Finset V) (cost : s+c+F.card+max 4 X.card ≤ n) :
    HallOn (out A (H \ (univ.image q ∪ F))) X := by
  intro I ix
  by_cases live : I.Nonempty
  · obtain ⟨x,hx⟩ := live
    have miss := silent A H (univ.image q ∪ F) X I ix back
    have low : Paint A (Shade A H (univ.image q ∪ F) I) 4 :=
      paySubset A _ _ (fun y hy => mem_filter.mpr
        ⟨(mem_sdiff.mp (mem_sdiff.mp hy).1).1,miss _ hx _ hy⟩)
        (thin x H (Finset.disjoint_left.mp paid.1 (ix hx))) le_rfl
    have cut := deficitBound A ori H (univ.image q ∪ F) X I paid ix back
      (paySet A ori _) low chi
    have := card_union_le (univ.image q) F
    have size : (univ.image q).card=c := by rw [card_image_of_injective _ path.1];simp
    have cap := card_le_card ix
    change I.card ≤ (Reach A H (univ.image q ∪ F) I).card
    omega
  simp [not_nonempty_iff_eq_empty.mp live]

/- Trim a possibly larger placement down to precisely t-m demands.
   Its occupied vertices, rather than its whole allowed region, matter. -/
theorem trimFirst (onto : Function.Surjective w) (mt : m≤t)
    (ready : Deferred A a u w m) (path : Path A q) (X : Finset V) (sz : X.card=m) :
    ∃ J : Finset (Fin t), (univ \ J).card=m ∧
      ∃ B ⊆ Rest q (Fin.elim0 : Fin 0 → V) \ X, B.card≤2*(t-m) ∧
        Can A B (q ∘ a) (Duties w) J := by
  let g : Fin 0 → V := Fin.elim0
  have ends : Ends A q u g := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨I,low,U,ok⟩ := ready q g path ends X (by omega)
  have rem := card_sdiff_add_card_eq_card (subset_univ I)
  rw [card_univ,Fintype.card_fin] at rem
  obtain ⟨J,ji,count⟩ := exists_subset_card_eq (show t-m≤I.card by omega)
  let B := J.biUnion U
  have sub (j) (hj : j∈J) : U j ⊆ B :=
    fun _ hv => mem_biUnion.mpr ⟨j,hj,hv⟩
  have paid : B ⊆ Rest q g \ X := by
    intro v hv
    obtain ⟨j,hj,here⟩ := mem_biUnion.mp hv
    exact (ok.1 _ (ji hj)).1 here
  have restrict : Packed A (Rest q g \ X) (q ∘ a) (Duties w) J U :=
    ⟨fun i hi => ok.1 i (ji hi), fun i hi j hj => ok.2 i (ji hi) j (ji hj)⟩
  have card := price A _ _ _ J U restrict (r:=1) (by simp [ones w onto])
  refine ⟨J,?_,B,paid,?_,U,?_,restrict.2⟩
  · rw [card_sdiff_of_subset (subset_univ J),card_univ,Fintype.card_fin,count];omega
  · change (J.biUnion U).card≤_;omega
  intro i hi
  obtain ⟨cnt,y,hy,ey,star⟩ := (restrict.1 i hi).2
  exact ⟨sub i hi,cnt,y,hy,mem_filter.mpr ⟨sub i hi hy,(mem_filter.mp ey).2⟩,star⟩

include ori in
theorem lateFinish (onto : Function.Surjective w) (inj : Function.Injective a)
    (hc : 1<c) (mt : X.card≤t) (ready : Deferred A a u w X.card)
    (paid : PaidOff A H X s) (back : ∀ x∈X, ∀ y∈H, ¬A y x) (thin : Four A)
    (chi : ((n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (path : Path A q) (inside : univ.image q ⊆ H) (safe : Safe A X (Sites a q))
    (cost : s+c+2*(t-X.card)+max 4 X.card ≤ n) : Placed A a u w := by
  let g : Fin 0 → V := Fin.elim0
  have ends : Ends A q u g := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨J,ct,B,sub,bill,old⟩ := trimFirst A onto mt ready path X rfl
  have hall := leavesAfter A ori paid back thin chi path B (by omega)
  obtain ⟨f,fi,ed⟩ := assign _ _ hall (q ⟨0,by omega⟩)
  have mem (x) (h : x∈X) := mem_sdiff.mp (mem_filter.mp (ed x h)).1
  have valid : Fleet A X f := by
    refine ⟨fi,Finset.disjoint_left.mpr ?_,fun x h => (mem_filter.mp (ed x h)).2⟩
    intro y hy hit
    obtain ⟨x,h,rfl⟩ := mem_image.mp hit
    exact Finset.disjoint_left.mp paid.1 hy (mem x h).1
  have use : Support X f ⊆ Rest q g := by
    intro y hy
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hit
    rcases mem_union.mp hit with h|h
    · rcases mem_union.mp hy with x|leaf
      · exact Finset.disjoint_left.mp paid.1 x (inside h)
      obtain ⟨x,hx,rfl⟩ := mem_image.mp leaf
      exact (mem x hx).2 (mem_union_left _ h)
    obtain ⟨i,_,_⟩ := mem_image.mp h
    exact Fin.elim0 i
  have clear : Disjoint B (Support X f) := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy hit
    rcases mem_union.mp hit with x|leaf
    · exact (mem_sdiff.mp (sub hy)).2 x
    obtain ⟨x,hx,rfl⟩ := mem_image.mp leaf
    exact (mem x hx).2 (mem_union_right _ hy)
  have add := route A X _ f valid safe (q ∘ a) (path.1.comp inj)
    (fun i => mem_image_of_mem _ (mem_univ i)) (univ \ J) ct.le (q ⟨0,by omega⟩)
  rw [←show Duties w = (fun _ => 1) from ones w onto] at add
  exact realize A q path a u w g ends (combine A _ _ _ _ _ J (univ \ J) old add
    (sub.trans sdiff_subset) use clear (by ext;simp))

/- Two very small levels allow the old simultaneous reservation. -/
include ori in
theorem resolve (onto : Function.Surjective w) (inj : Function.Injective a)
    (hc : 1<c) (mt : X.card≤t) (ready : Deferred A a u w X.card)
    (paid : PaidOff A H X s) (back : ∀ x∈X, ∀ y∈H, ¬A y x) (thin : Four A)
    (chi : ((n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (path : Path A q) (inside : univ.image q ⊆ H) (safe : Safe A X (Sites a q))
    (cost : s+c+max 4 X.card ≤ n)
    (late : 2<X.card → s+c+2*(t-X.card)+max 4 X.card ≤ n) : Placed A a u w := by
  by_cases big : 2<X.card
  · exact lateFinish A ori onto inj hc mt ready paid back thin chi path inside safe (late big)
  have early : Ready A a u w 1 0 X.card :=
    fun q f pq fg Z cap => ready q f pq fg Z (by omega)
  have leaf := leavesAfter A ori paid back thin chi path ∅ (by simpa using cost)
  rw [union_empty] at leaf
  exact afterPath A a u w onto inj hc early H X paid.1 rfl q path inside safe leaf

/- The obstruction can only occur at the last level.  Its exterior
   costs at most C+t, including one individual colour per mark. -/
include ori in
theorem exactLevel (hc : 1<c) (ht : 6≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : Four A) (no : ¬Placed A a u w) :
    ∃ H X, Stage A a u w H X ∧ X.card=t ∧ PaidOff A H X (c+t) ∧
      Paint A (Sends A H X) (c-1) := by
  have start : ∃ q f, Path A q ∧ Ends A q u f := by
    obtain ⟨q,f,hq,hf,_⟩ := receiver A ori ∅ (nilPaint A) hc u
      (le_trans (by exact_mod_cast (show Need c 0+0 ≤ 2*(c+t+0+t)-2 by simp [Need];omega)) chi)
    exact ⟨q,f,hq,hf⟩
  obtain ⟨m,p,g,Z,J,F,pos,mt,ok,path,_,lim,ct,stuck⟩ :=
    stall A ori a u w start no
  let X := Marks p a J
  have sz : X.card=m := by
    unfold X Marks
    rw [card_image_of_injective _ (path.1.comp inj),ct]
  let s := c+t+t+max (m-1) 4+1-2*m
  have ones' : Profile w 1 1 0 := by simp [Profile,ones w onto]
  obtain ⟨H,_,pay,back⟩ := account A ori a p g w onto ones' Z J F pos lim ct
    (n:=s) (by dsimp [s];omega) stuck
  change PaidOff A H X s at pay
  have small : Paint A (Sends A H X) (c-1) := by
    by_contra big
    obtain ⟨q,pq,inside⟩ := localPath A ori _ hc big
    have safe : Safe A X (Sites a q) := by
      by_contra bad
      obtain ⟨B,bx,I,is',⟨x,hx⟩,⟨v,hv⟩,_,_,off⟩ := blocked A _ _ bad
      exact off x hx v hv ((mem_filter.mp (inside (onPath a q (is' hv)))).2 x (bx hx))
    rw [←sz] at ok
    apply no
    exact resolve A ori onto inj hc (by omega) ok pay back thin chi pq
      (inside.trans (filter_subset _ _)) safe (by unfold s;omega) (by unfold s;omega)
  have full : m=t := by
    by_contra diff
    have outside := reuseColors A ori H X pay back X Subset.rfl (e:=3)
      (fun x hx => thin x H (Finset.disjoint_left.mp pay.1 hx))
    have total := paintUnion A _ _ outside small
    rw [sdiff_union_of_subset (subset_univ _)] at total
    exact impossible A total (by unfold s;omega) chi
  have eq : s=c+t := by unfold s;omega
  rw [eq] at pay
  have std : PaidOff A H X (c+t+t-1) := by
    obtain ⟨off,j,cap,paint⟩ := pay
    exact ⟨off,j,by omega,paint⟩
  have last : Ready A a u w 1 0 X.card := by
    rw [sz,full];exact reserveAll A a u w
  exact ⟨H,X,⟨hc,by omega,inj,onto,chi,by omega,last,std,back,thin⟩,sz.trans full,pay,small⟩

/- Keep only the actual leaves of the new donors. They may lie in H.
   This is why the two receivers can share an exterior. -/
omit [Fintype V] in
theorem shrinkLeaves (F K : Finset V) (ok : HallOn (out A K) F) (v : V) :
    ∃ L ⊆ K, L.card≤F.card ∧ HallOn (out A L) F := by
  obtain ⟨f,inj,hit⟩ := assign _ _ ok v
  refine ⟨F.image f,image_subset_iff.mpr (fun x hx => (mem_filter.mp (hit x hx)).1),
    card_image_le,?_⟩
  intro I sub
  have inc : I.image f ⊆ I.biUnion (out A (F.image f)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr
      ⟨mem_image_of_mem _ (sub hx),(mem_filter.mp (hit x (sub hx))).2⟩⟩
  have cmp := card_le_card inc
  rwa [card_image_of_injOn (inj.mono (show (↑I:Set V) ⊆ ↑F from sub))] at cmp

include ori in
theorem supplyTwo (st : Stage A a u w H X) (ht : 6≤t)
    (path : Path A q)
    (kx : Disjoint K X) (kq : Disjoint K (univ.image q))
    (D : Finset V) (size : D.card=t) (free : Disjoint D (univ.image q))
    (good : Safe A D (Sites a q)) (small : (D \ X).card≤2)
    (cap : ∀ x∈D \ X, 2≤(out A K x).card) : Placed A a u w := by
  let F := D \ X
  have two : F.card≤2 := small
  obtain ⟨L,lk,cl,fresh⟩ := shrinkLeaves A F (K \ F)
    (twoExits A ori K F two cap) (q ⟨0,by have := st.hc;omega⟩)
  let B := H \ (univ.image q ∪ (F ∪ L))
  have room := card_union_le F L
  have older := Stage.room A ori st q path (F ∪ L) (by omega)
  have old : HallOn (out A B) (D ∩ X) :=
    fun I sub => older I (sub.trans inter_subset_right)
  have apart : Disjoint B L := Finset.disjoint_left.mpr
    fun v hv vl => (mem_sdiff.mp hv).2 (mem_union_right _ (mem_union_right _ vl))
  have leaves := joinLeaves A _ _ _ _ apart old fresh
  have eq : D ∩ X ∪ F = D := by ext z;simp only [F,mem_union,mem_sdiff,mem_inter];tauto
  rw [eq] at leaves
  have db : Disjoint D B := by
    refine Finset.disjoint_left.mpr ?_
    intro v vd vb
    have vx : v∉X := fun vx => Finset.disjoint_left.mp st.paid.1 vx (mem_sdiff.mp vb).1
    exact (mem_sdiff.mp vb).2 (mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨vd,vx⟩)))
  have dl : Disjoint D L := by
    refine Finset.disjoint_left.mpr ?_
    intro v vd vl
    obtain ⟨vk,nf⟩ := mem_sdiff.mp (lk vl)
    exact nf (mem_sdiff.mpr ⟨vd,Finset.disjoint_left.mp kx vk⟩)
  have off := disjoint_union_right.mpr ⟨free,disjoint_union_right.mpr ⟨db,dl⟩⟩
  apply afterPath A a u w st.onto st.inj st.hc (reserveAll A a u w)
    _ _ off size q path subset_union_left good
  intro I sub
  apply (leaves I sub).trans
  apply card_le_card
  intro z hz
  obtain ⟨v,hv,az⟩ := mem_biUnion.mp hz
  obtain ⟨mem,ed⟩ := mem_filter.mp az
  refine mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ mem,?_⟩,ed⟩⟩
  intro on
  rcases mem_union.mp mem with bb|ll
  · exact (mem_sdiff.mp bb).2 (mem_union_left _ on)
  exact Finset.disjoint_left.mp kq (mem_sdiff.mp (lk ll)).1 on

def Donors (H X P K : Finset V) :=
  univ.filter fun v => v∉P ∧ v∉Sends A H P ∧ (v∈X ∨ 2≤(out A K v).card)

noncomputable def ActivePair (a : Fin t → Fin c) (H X M K : Finset V) :=
  ZoneR A a H (X \ M) (Donors A H X (X \ M) K) 2

include ori in
theorem swapTwo (st : Stage A a u w H X) (ht : 6≤t)
    (full : X.card=t) (g : Group X M) (path : Path A q)
    (inside : univ.image q ⊆ Sends A H (X \ M))
    (kx : Disjoint K X) (kw : Disjoint K (Sends A H (X \ M)))
    {x y i j : V} (vx : x∈Donors A H X (X \ M) K) (vy : y∈Donors A H X (X \ M) K)
    (ne : x≠y) (hi : i∈Sites a q) (hj : j∈Sites a q) (diff : i≠j)
    (xi : A x i) (yj : A y j) : Placed A a u w := by
  let P := X \ M
  let D := P ∪ {x,y}
  have ct : D.card=t := (pairSize P (mem_filter.mp vx).2.1
    (mem_filter.mp vy).2.1 ne).trans (g.count full)
  have extra : ({x,y} : Finset V) ⊆ Donors A H X P K := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hz
    · exact vx
    rwa [mem_singleton.mp hz]
  have inc : D \ X ⊆ ({x,y} : Finset V) := by
    intro z hz
    obtain ⟨d,nx⟩ := mem_sdiff.mp hz
    exact (mem_union.mp d).resolve_left (fun h => nx (mem_sdiff.mp h).1)
  have all : Covers A P (Sites a q) :=
    fun p hp i hi => (mem_filter.mp (inside (onPath a q hi))).2 _ hp
  have safe : Safe A D (Sites a q) := by
    apply (twoSlots A P _ ne all (b:=0) _).mpr
    · exact (meetDistinct A _).mpr ⟨i,hi,j,hj,diff,xi,yj⟩
    exact (siteCount A a q st.inj path).trans ct.symm
  have away : Disjoint D (univ.image q) := by
    refine Finset.disjoint_left.mpr ?_
    intro v vd vq
    rcases mem_union.mp vd with hp|pair
    · exact Finset.disjoint_left.mp st.paid.1 (mem_sdiff.mp hp).1 (mem_filter.mp (inside vq)).1
    exact (mem_filter.mp (extra pair)).2.2.1 (inside vq)
  exact supplyTwo A ori st ht path kx
    (kw.mono_right inside) D ct away safe ((card_le_card inc).trans (by simp [ne]))
    (fun _ hz => (mem_filter.mp (extra (inc hz))).2.2.2.resolve_left (mem_sdiff.mp hz).2)

theorem single {v : V} (hv : v∈ActivePair A a H X M K) :
    (Incoming A (Donors A H X (X \ M) K) v).card ≤ 1 :=
  Nat.le_of_lt_succ (mem_filter.mp hv).2.1

theorem absent (st : Stage A a u w H X) (g : Group X M)
    {v : V} (hv : v∈ActivePair A a H X M K) :
    ∃ x∈M, ¬A x v ∧ ¬A v x := by
  have vh := (mem_filter.mp (mem_filter.mp hv).1).1
  by_contra! bad
  have sub : M ⊆ Incoming A (Donors A H X (X \ M) K) v := by
    intro x hx
    have xx := g.1 hx
    have arc : A x v := Classical.byContradiction fun off => st.back _ xx v vh (bad _ hx off)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp h).2 hx,
      fun h => Finset.disjoint_left.mp st.paid.1 xx (mem_filter.mp h).1,Or.inl xx⟩,arc⟩
  have := (card_le_card sub).trans (single A hv)
  rw [g.2] at this
  omega

/- Only a site that really occurs in the prescribed position of
   a receiving path is recorded. -/
include ori in
theorem forcedSite (st : Stage A a u w H X) (ht : 6≤t) (no : ¬Placed A a u w)
    (full : X.card=t) (g : Group X M)
    (kx : Disjoint K X) (kw : Disjoint K (Sends A H (X \ M)))
    (path : Path A q) (inside : univ.image q ⊆ Sends A H (X \ M)) :
    ∃ v∈Sites a q, v∈ActivePair A a H X M K := by
  let D := Donors A H X (X \ M) K
  have size := siteCount A a q st.inj path
  obtain ⟨i,hi,j,hj,diff⟩ := Finset.one_lt_card.mp
    (show 1<(Sites a q).card by omega)
  by_contra! failed
  have high (v) (hv : v∈Sites a q) : 1<(Incoming A D v).card := by
    by_contra! few
    exact failed v hv (mem_filter.mpr ⟨inside (onPath a q hv),by exact Nat.lt_succ_of_le few,
      q,path,inside,hv⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(Incoming A D i).card from lt_trans (by decide) (high i hi))
  obtain ⟨y,hy,ne⟩ : ∃ y∈Incoming A D j, x≠y := by
    by_contra! bad
    have sub : Incoming A D j ⊆ {x} :=
      fun y h => mem_singleton.mpr (bad y h).symm
    have := card_le_card sub
    rw [card_singleton] at this
    exact (high j hj).not_ge this
  exact no (swapTwo A ori st ht full g path inside kx kw (mem_filter.mp hx).1
    (mem_filter.mp hy).1 ne hi hj diff (mem_filter.mp hx).2 (mem_filter.mp hy).2)

/- The new exterior price pays for each retained row separately.
   Refunding a single colour of the active zone then gives six colours. -/
include ori in
theorem sixColours (st : Stage A a u w H X) (ht : 6≤t) (no : ¬Placed A a u w)
    (full : X.card=t) (paid : PaidOff A H X (c+t)) (g : Group X M)
    (kx : Disjoint K X) (kw : Disjoint K (Sends A H (X \ M))) :
    ¬Paint A (ActivePair A a H X M K) 5 := by
  intro low
  have refund' := refund A ori M _ (h:=4) low (fun _ hv => absent A st g hv)
  have row := sharedUnion A ori H (X \ M) (e:=3)
    (fun _ hx => Stage.blank A st _ (mem_sdiff.mp hx).1)
  obtain ⟨_,j,fee,outer⟩ := paid
  have whole := paintUnion A _ _ (paintUnion A _ _ outer row) refund'
  have sub := rowsCover A st (show X \ M ⊆ X from sdiff_subset)
  rw [g.rest] at sub
  have sz := g.count full
  have := g.2
  have pay : Paint A ((univ \ Sends A H (X \ M)) ∪ ActivePair A a H X M K) (c+4*t-2) := by
    refine paySubset A _ _ ?_ whole (by omega)
    intro v hv
    rcases mem_union.mp hv with vq|vb
    · rcases mem_union.mp (sub vq) with old|m'
      · exact mem_union_left _ old
      exact mem_union_right _ (mem_union_left _ m')
    exact mem_union_right _ (mem_union_right _ vb)
  obtain ⟨q,path,off⟩ := freshPath A ori _ pay st.hc
    (le_trans (by exact_mod_cast (show c+(c+4*t-2)≤2*(c+t+0+t)-2 by omega)) st.chi)
  have inside : univ.image q ⊆ Sends A H (X \ M) := by
    intro z hz
    by_contra bad
    exact Finset.disjoint_left.mp off hz (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,bad⟩))
  obtain ⟨v,hv,vz⟩ := forcedSite A ori st ht no full g kx kw path inside
  exact Finset.disjoint_left.mp off (onPath a q hv) (mem_union_right _ vz)

/- Only the missing contacts of the four omitted marks are charged
   to find a common exterior. -/
include ori in
theorem exterior (st : Stage A a u w H X) (ht : 6≤t)
    (small : Paint A (Sends A H X) (c-1)) (gm : Group X M) (gn : Group X N) :
    ∃ K, Disjoint K X ∧ Disjoint K (Sends A H (X \ M)) ∧
      Disjoint K (Sends A H (X \ N)) ∧ ¬Paint A K 9 := by
  let B := M ∪ N
  have bx : B ⊆ X := union_subset gm.1 gn.1
  let U := Sends A H X ∪ (X \ B) ∪ Rows A H B
  have xx : X ⊆ U := by
    intro x hx
    by_cases xb : x∈B
    · exact mem_union_right _ (rowsInc A H B xb)
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hx,xb⟩))
  have sub (T : Finset V) (tb : T ⊆ B) : Sends A H (X \ T) ⊆ U := by
    intro v hv
    obtain ⟨vh,all⟩ := mem_filter.mp hv
    by_cases good : ∀ x∈X,A x v
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨vh,good⟩))
    push Not at good
    obtain ⟨x,hx,miss⟩ := good
    have xt : x∈T := Classical.byContradiction fun off => miss (all x (mem_sdiff.mpr ⟨hx,off⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,tb xt,mem_insert_of_mem
      (mem_filter.mpr ⟨vh,miss,st.back x hx v vh⟩)⟩)
  refine ⟨univ \ U,sdiff_disjoint.mono_right xx,sdiff_disjoint.mono_right (sub M subset_union_left),
    sdiff_disjoint.mono_right (sub N subset_union_right),?_⟩
  intro low
  have row : Paint A (Rows A H B) (4*B.card) :=
    sharedUnion A ori H B (e:=3) (fun _ hx => Stage.blank A st _ (bx hx))
  have total := paintUnion A _ _ low (paintUnion A _ _
    (paintUnion A _ _ small (paySet A ori (X \ B))) row)
  change Paint A (univ \ U ∪ U) _ at total
  rw [sdiff_union_of_subset (subset_univ _)] at total
  have bc : B.card≤4 := (card_union_le _ _).trans (by rw [gm.2,gn.2])
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a st.inj
  have := card_sdiff_add_card_eq_card bx
  have xt := st.xt
  exact impossible A total (by omega) st.chi

/- The low outdegree estimate from B385, now in a common exterior. -/
include ori in
theorem exits (st : Stage A a u w H X) (tall : ¬Paint A K 9)
    (kx : Disjoint K X) (kw : Disjoint K (Sends A H (X \ M)))
    {v : V} (hv : v∈ActivePair A a H X M K) :
    2≤(out A K v).card := by
  let T := K.filter fun z => (out A K z).card < 2
  have low (x) (hx : x∈T) : (out A T x).card < 2 :=
    lt_of_le_of_lt (card_le_card (filter_subset_filter _ (show T ⊆ K from filter_subset _ _)))
      (mem_filter.mp hx).2
  have three : Paint A T 3 := colorCost A T (sparseContact A ori T (m:=2) (by decide) low)
    (fun x e' => ori x x e' e')
  have vk : v∉K := fun h => Finset.disjoint_left.mp kw h (mem_filter.mp hv).1
  have four := st.local4 v K vk
  have ex (z) (hz : z∈K) (off : z∉T) : z∈Donors A H X (X \ M) K :=
    mem_filter.mpr ⟨mem_univ _,fun h => Finset.disjoint_left.mp kx hz (mem_sdiff.mp h).1,
      Finset.disjoint_left.mp kw hz,
      Or.inr (le_of_not_gt fun h => off (mem_filter.mpr ⟨hz,h⟩))⟩
  by_contra! small
  have reach : (out A K v).card<2 := small
  have fee := paintUnion A _ _ (paintUnion A _ _ three four)
    (paintUnion A _ _ (paySet A ori (out A K v)) (paySet A ori (Incoming A (Donors A H X (X \ M) K) v)))
  apply tall
  refine paySubset A K _ ?_ fee (by have := single A hv;omega)
  intro z hz
  by_cases cheap : z∈T
  · exact mem_union_left _ (mem_union_left _ cheap)
  by_cases ed : A v z
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,ed⟩))
  by_cases rev : A z v
  · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ex z hz cheap,rev⟩))
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,ed,rev⟩))

include ori in
theorem cross (st : Stage A a u w H X) (tall : ¬Paint A K 9)
    (kx : Disjoint K X) (kw : Disjoint K (Sends A H (X \ M)))
    (gm : Group X M) (mn : Disjoint M N) :
    ActivePair A a H X M K ⊆ Donors A H X (X \ N) K := by
  intro v hv
  obtain ⟨x,xm,miss,_⟩ := absent A st gm hv
  have xn := mem_sdiff.mpr ⟨gm.1 xm,Finset.disjoint_left.mp mn xm⟩
  exact mem_filter.mpr ⟨mem_univ _,
    fun h => Finset.disjoint_left.mp st.paid.1 (mem_sdiff.mp h).1
      (mem_filter.mp (mem_filter.mp hv).1).1,
    fun h => miss ((mem_filter.mp h).2 _ xn),Or.inr (exits A ori st tall kx kw hv)⟩

/- Removing one arbitrary target still leaves a contact in the right
   direction. A missed mark uses one of the four local colours. -/
include ori in
theorem spare (st : Stage A a u w H X) (gm : Group X M) (mn : Disjoint M N)
    (high : ¬Paint A (ActivePair A a H X N K) 5)
    (donate : ActivePair A a H X N K ⊆ Donors A H X (X \ M) K)
    {v : V} (hv : v∈ActivePair A a H X M K) (w' : V) :
    ∃ y∈(ActivePair A a H X N K).erase w', A v y := by
  let R := ActivePair A a H X N K
  let I := Incoming A (Donors A H X (X \ M) K) v
  obtain ⟨x,xm,miss,rev⟩ := absent A st gm hv
  have all (y) (hy : y∈R) : A x y :=
    (mem_filter.mp (mem_filter.mp hy).1).2 x
      (mem_sdiff.mpr ⟨gm.1 xm,Finset.disjoint_left.mp mn xm⟩)
  have off : v∉insert x R := by
    intro hit
    rcases mem_insert.mp hit with rfl|h'
    · exact Finset.disjoint_left.mp st.paid.1 (gm.1 xm)
        (mem_filter.mp (mem_filter.mp hv).1).1
    exact miss (all _ h')
  have thin := st.local4 _ _ off
  let B := Blank A R v
  have low : Paint A B 3 := by
    apply dropColour A B x _ (fun y hy => all _ (mem_filter.mp hy).1)
    refine paySubset A _ _ ?_ thin le_rfl
    intro y hy
    rcases mem_insert.mp hy with rfl|hz
    · exact mem_filter.mpr ⟨mem_insert_self _ _,rev,miss⟩
    exact filter_subset_filter _ (subset_insert _ _) hz
  by_contra! bad
  have small : I.card≤1 := single A hv
  apply high
  refine paySubset A _ _ ?_ (paintMark A ori _ w'
    (paintUnion A _ _ low (paySet A ori I))) (by omega)
  intro y hy
  by_cases yw : y=w'
  · exact mem_insert.mpr (.inl yw)
  have ny := bad _ (mem_erase.mpr ⟨yw,hy⟩)
  apply mem_insert_of_mem
  by_cases ed : A y v
  · exact mem_union_right _ (mem_filter.mpr ⟨donate hy,ed⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hy,ny,ed⟩)

omit [Fintype V] in
theorem strictSize (L R D : Finset V) (donate : L ⊆ D)
    (singleIn : ∀ y∈R, (Incoming A D y).card≤1)
    (live : R.Nonempty) (send : ∀ x∈L,∀ z, ∃ y∈R.erase z, A x y) :
    L.card < R.card := by
  obtain ⟨z,hz⟩ := live
  obtain ⟨f,hf⟩ := chooseInto A L _ (fun x hx => send x hx z) z
  have into : L.image f ⊆ R.erase z := image_subset_iff.mpr (fun x hx => (hf x hx).1)
  have inj : Set.InjOn f ↑L := by
    intro x hx y hy eq
    have a' := hf x hx
    have b' := hf y hy
    exact card_le_one.mp (singleIn _ (mem_erase.mp a'.1).2)
      x (mem_filter.mpr ⟨donate hx,a'.2⟩) y (mem_filter.mpr ⟨donate hy,eq.symm ▸ b'.2⟩)
  have sz := card_le_card into
  rw [card_image_of_injOn inj] at sz
  exact sz.trans_lt (card_erase_lt_of_mem hz)

include ori in
theorem compareZones (st : Stage A a u w H X) (gm : Group X M) (gn : Group X N)
    (mn : Disjoint M N) (kx : Disjoint K X) (tall : ¬Paint A K 9)
    (km : Disjoint K (Sends A H (X \ M))) (kn : Disjoint K (Sends A H (X \ N)))
    (high : ¬Paint A (ActivePair A a H X N K) 5) :
    (ActivePair A a H X M K).card < (ActivePair A a H X N K).card := by
  have live : (ActivePair A a H X N K).Nonempty := by
    by_contra em
    apply high
    rw [not_nonempty_iff_eq_empty.mp em]
    exact paySubset A _ _ Subset.rfl (nilPaint A) (by decide)
  have back := cross A ori st tall kx kn gn mn.symm
  exact strictSize A _ _ _ (cross A ori st tall kx km gm mn) (fun _ hy => single A hy)
    live (fun _ hx => spare A ori st gm mn high back hx)

include ori in
theorem fourPlaced (hc : 1<c) (ht : 6≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : Four A) : Placed A a u w := by
  by_contra no
  obtain ⟨H,X,st,full,paid,small⟩ := exactLevel A ori hc ht inj onto chi thin no
  obtain ⟨M,N,_,gm,gn,_,mn,_,_⟩ := six X (by omega)
  obtain ⟨K,kx,km,kn,tall⟩ := exterior A ori st ht small gm gn
  have hm := sixColours A ori st ht no full paid gm kx km
  have hn := sixColours A ori st ht no full paid gn kx kn
  exact (compareZones A ori st gm gn mn kx tall km kn hn).not_ge
    (compareZones A ori st gn gm mn.symm kx tall kn km hm).le

theorem fourHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 6≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) 4) : ContainsSubdigraph D T := by
  classical
  obtain ⟨_,_,sz,_⟩ := sizes T shape (by omega)
  obtain ⟨iso,a',u',w',inj,onto,arcs⟩ := shape
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a' (inj rfl)
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have es (x y) (edge : E.Adj x y) : D.Adj y x := sub _ _ edge
  rw [mirror D] at eq
  rw [←eq,show k=c+t+0+t by omega] at chi
  have thin : Four E.Adj := by
    intro x K off
    have color := reversePaint E.Adj es (fun v e' => asym v v e' e') _ (small x)
    refine paySubset E.Adj _ _ ?_ color le_rfl
    intro y hy
    obtain ⟨yk,b1,b2⟩ := mem_filter.mp hy
    have ne : x≠y := fun e' => off (e'.symm ▸ yk)
    have hole : ¬(fromRel D.Adj).Adj x y := by
      rw [←eq,fromRel_adj];exact fun h' => h'.2.elim b1 b2
    rw [fromRel_adj] at hole
    exact mem_filter.mpr ⟨mem_univ _,ne.symm,fun g => hole ⟨ne,.inl g⟩,
      fun g => hole ⟨ne,.inr g⟩⟩
  obtain ⟨g,gi,ga⟩ := fourPlaced E.Adj asym (by omega) ht (inj rfl) onto (u:=u') chi thin
  exact ⟨g ∘ iso,gi.comp iso.injective,fun x y edge => es _ _ (ga _ _ (arcs _ _ edge))⟩

/- A counterexample forces a single non-neighbourhood requiring
   five colours, rather than an expensive union of distant rows. -/
theorem fifthColour (D : Digraph V) (T : Digraph (Fin k)) (ht : 6≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (no : ¬ContainsSubdigraph D T) :
    ∃ x, ¬Cheap D (Remote D x) 4 := by
  by_contra! small
  exact no (fourHost D T ht shape chi small)

#print axioms first
#print axioms stall
#print axioms account
#print axioms leavesAfter
#print axioms trimFirst
#print axioms lateFinish
#print axioms resolve
#print axioms exactLevel
#print axioms shrinkLeaves
#print axioms supplyTwo
#print axioms swapTwo
#print axioms single
#print axioms absent
#print axioms forcedSite
#print axioms sixColours
#print axioms exterior
#print axioms exits
#print axioms cross
#print axioms spare
#print axioms strictSize
#print axioms compareZones
#print axioms fourPlaced
#print axioms fourHost
#print axioms fifthColour
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late
