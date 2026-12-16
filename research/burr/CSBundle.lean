import CRBundle
/- Burr P5 L13.5 CS. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Fix the parents first. Delete obstructing targets rather than demanding
   a common neighbourhood. The results on the host are partial. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {t c n m k l s d b r p e h : ℕ}
set_option maxHeartbeats 3500000

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
/- Each deletion splits a unit across its witnesses. The factor for a row
   may be different for every row. Integer products clear all denominators. -/
theorem spread (X : Finset α) (D : Finset β) (B : β → Finset α) (u : α → ℕ)
    (ok : ∀ y∈D,B y ⊆ X ∧ (B y).Nonempty)
    (cap : ∀ x∈X, ∀ y∈D, x∈B y → (D.filter fun z => x∈B z).card ≤ u x * (B y).card) :
    D.card ≤ ∑ x∈X,u x := by
  let f := fun y => (B y).card
  let P := ∏ y∈D,f y
  let w := fun y => ∏ z∈D.erase y,f z
  have pos : 0<P := by
    apply Nat.pos_of_ne_zero
    exact Finset.prod_ne_zero_iff.mpr fun y hy => ne_of_gt (card_pos.mpr (ok _ hy).2)
  have eq (y) (hy : y∈D) : f y * w y=P := mul_prod_erase D f hy
  have row (x) (hx : x∈X) : (∑ y∈D, if x∈B y then w y else 0) ≤ u x * P := by
    rw [←sum_filter]
    let K := D.filter fun z => x∈B z
    by_cases ne : K.Nonempty
    · obtain ⟨y,hy,great⟩ := K.exists_max_image w ne
      obtain ⟨mem,hit⟩ := mem_filter.mp hy
      calc
        _ ≤ ∑ _z∈K, w y := sum_le_sum great
        _ = K.card * w y := sum_const_nat fun _ _ => rfl
        _ ≤ u x * f y * w y := Nat.mul_le_mul_right _ (cap x hx y mem hit)
        _ = u x * P := by rw [Nat.mul_assoc,eq y mem]
    change (∑ y∈K,w y) ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    exact Nat.zero_le _
  have col (y) (hy : y∈D) : P = ∑ x∈X, if x∈B y then w y else 0 := by
    rw [←sum_filter,show X.filter (fun x => x∈B y) = B y by
      ext x; exact ⟨fun a => (mem_filter.mp a).2,fun a => mem_filter.mpr ⟨(ok y hy).1 a,a⟩⟩,
      sum_const_nat (m:=w y) (fun _ _ => rfl)]
    exact (eq y hy).symm
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [sum_mul,←sum_const_nat (s:=D) (f:=fun _ => P) (m:=P) (fun _ _ => rfl)]
  calc
    _ = ∑ y∈D, ∑ x∈X, if x∈B y then w y else 0 := sum_congr rfl col
    _ ≤ _ := by rw [sum_comm];exact sum_le_sum row

variable (R : α → β → Prop) [∀ x y, Decidable (R x y)]

def Loss (H : Finset β) (x : α) := H.filter fun y => ¬R x y

def Safe (X : Finset α) (G : Finset β) :=
  ∀ B ⊆ X, ∀ I ⊆ G, I.card ≤ X.card →
    (∀ x∈B,∀ y∈I,¬ R x y) → B.card+I.card≤X.card

def Bill (X : Finset α) (H : Finset β) :=
  ∑ x∈X, (1+((Loss R H x).card-X.card))

omit [DecidableEq α] [∀ x y, Decidable (R x y)] in
theorem maximal (X : Finset α) (H : Finset β) :
    ∃ G ⊆ H, Safe R X G ∧ ∀ y∈H \ G, ¬Safe R X (insert y G) := by
  let C := H.powerset.filter (Safe R X)
  have empty : (∅ : Finset β)∈C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩
    intro B sub I iss _ _
    have := card_le_card iss
    have := card_le_card sub
    simp only [card_empty] at *
    omega
  obtain ⟨G,hg,best⟩ := C.exists_max_image Finset.card ⟨∅,empty⟩
  obtain ⟨inc,ok⟩ := mem_filter.mp hg
  refine ⟨G,mem_powerset.mp inc,ok,?_⟩
  intro y hy yes
  obtain ⟨mem,off⟩ := mem_sdiff.mp hy
  have := best (insert y G) (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset mem (mem_powerset.mp inc)),yes⟩)
  rw [card_insert_of_notMem off] at this
  omega

omit [DecidableEq α] in
theorem witness (X : Finset α) (H G : Finset β) (inc : G ⊆ H) (ok : Safe R X G)
    (y : β) (off : ¬ Safe R X (insert y G)) :
    ∃ B ⊆ X, B.Nonempty ∧ ∀ x∈B, ¬R x y ∧
      (Loss R (H \ G) x).card ≤ (1+((Loss R H x).card-X.card)) * B.card := by
  unfold Safe at off
  push Not at off
  obtain ⟨B,sub,I,si,small,absent,large⟩ := off
  have hit : y∈I := by
    by_contra miss
    exact (not_le.mpr large) (ok B sub I (fun z hz =>
      (mem_insert.mp (si hz)).resolve_left (fun u => miss (u ▸ hz))) small absent)
  refine ⟨B,sub,card_pos.mp (by omega),?_⟩
  intro x hx
  refine ⟨absent x hx y hit,?_⟩
  have aux : I.erase y ⊆ Loss R G x := by
    intro z hz
    obtain ⟨ne,mem⟩ := mem_erase.mp hz
    exact mem_filter.mpr ⟨(mem_insert.mp (si mem)).resolve_left ne,absent _ hx _ mem⟩
  have sub' : Loss R G x ⊆ Loss R H x := filter_subset_filter _ inc
  have eq : Loss R (H \ G) x = Loss R H x \ Loss R G x := by
    ext z;simp only [Loss,mem_filter,mem_sdiff];tauto
  rw [eq,Nat.add_mul,one_mul]
  have := card_erase_add_one hit
  have := card_le_card aux
  have := card_sdiff_add_card_eq_card sub'
  have low := Nat.mul_le_mul_left ((Loss R H x).card-X.card) (show 1≤B.card by omega)
  rw [Nat.mul_one] at low
  omega

theorem trim (X : Finset α) (H : Finset β) :
    ∃ G ⊆ H, Safe R X G ∧ (H \ G).card ≤ Bill R X H := by
  obtain ⟨G,inc,safe,top⟩ := maximal R X H
  have each (y) (hy : y∈H \ G) := witness R X H G inc safe y (top _ hy)
  choose! B rule using each
  refine ⟨G,inc,safe,spread X (H \ G) B _ (fun y hy => ⟨(rule y hy).1,(rule y hy).2.1⟩) ?_⟩
  intro x _ y hy mem
  apply le_trans _ ((rule y hy).2.2 x mem).2
  apply card_le_card
  intro z hz
  obtain ⟨zd,zx⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨zd,((rule z zd).2.2 _ zx).1⟩
end

omit [DecidableRel A] in
theorem block (X G : Finset V) (pass : Safe A X G) (x : Fin t → V)
    (inj : Function.Injective x) (inc : ∀ i, x i∈G) (sz : X.card=m) :
    ¬Rectangle A X x m := by
  rintro ⟨B,I,sub,_,_,small,large,absent⟩
  have ct : (I.image x).card=I.card := card_image_of_injective _ inj
  have bad := pass B sub (I.image x) (image_subset_iff.mpr (fun i _ => inc i)) (by omega)
    (fun v hv y hy => by obtain ⟨i,hi,rfl⟩ := mem_image.mp hy;exact (absent v hv i hi).1)
  omega

theorem budgeted (X H : Finset V) (T : Finset V) (tx : T ⊆ X)
    (small : ∀ x∈T,(Loss A H x).card ≤ d)
    (rest : ∀ x∈X, x∉T → ∀ y∈H,A x y) :
    ∃ G ⊆ H, Safe A X G ∧ (H \ G).card ≤ T.card * (1+(d-X.card)) := by
  obtain ⟨G,inc,safe,top⟩ := maximal A X H
  have each (y) (hy : y∈H \ G) := witness A X H G inc safe y (top _ hy)
  choose! B rule using each
  have bt (y) (hy : y∈H \ G) : B y ⊆ T := by
    intro x hx
    by_contra miss
    exact ((rule _ hy).2.2 x hx).1 (rest x ((rule _ hy).1 hx) miss _ (mem_sdiff.mp hy).1)
  refine ⟨G,inc,safe,?_⟩
  rw [←sum_const_nat (s:=T) (f:=fun _ => 1+(d-X.card)) (m:=1+(d-X.card)) (fun _ _ => rfl)]
  apply spread T (H \ G) B _ (fun y hy => ⟨bt _ hy,(rule y hy).2.1⟩)
  intro x hx y hy mem
  have le := small x hx
  have _ := tx hx
  apply le_trans _ (le_trans ((rule y hy).2.2 x mem).2
    (Nat.mul_le_mul_right _ (show 1+((Loss A H x).card-X.card) ≤ 1+(d-X.card) by omega)))
  apply card_le_card
  intro z hz
  obtain ⟨zd,zx⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨zd,((rule z zd).2.2 _ zx).1⟩

variable [Fintype V]

/- For each expensive site x let Z x be the exceptions to the
   independent class. Each cheap site can instead use two colours. -/
def Local (M : Finset V) (d : ℕ) :=
  Paint A M 2 ∨ ∃ Z : Finset V, Z.card≤d ∧ Paint A (M \ Z) 1

include ori in
omit [Fintype V] in
theorem colourBlocks (H X : Finset V) (Z : V → Finset V) (b : V → ℕ)
    (pay : ∀ x∈X,Paint A (Blank A (H \ Z x) x) (b x+1)) :
    Paint A (X.biUnion fun x => insert x (Blank A (H \ Z x) x)) (∑ x∈X,(b x+1)) := by
  induction X using Finset.induction_on with
  | empty => simpa using nilPaint A
  | @insert x X off ih =>
    rw [biUnion_insert,sum_insert off]
    exact paintUnion A _ _ (share A _ _ (pay _ (mem_insert_self _ _)) (fun e' => ori _ _ e' e'))
      (ih (fun y hy => pay y (mem_insert_of_mem hy)))

include ori in
theorem reduceRows (H X : Finset V) (paid : PaidOff A H X s)
    (back : ∀ x∈X,∀ y∈H, ¬A y x) (small : ∀ x∈X, Local A (Blank A H x) d) :
    ∃ T ⊆ X, ∃ K ⊆ H, Paint A (univ \ K) (s+(X.card-T.card)) ∧
      (∀ x∈T,(Loss A K x).card≤d) ∧ (∀ x∈X,x∉T → ∀ y∈K,A x y) := by
  let T := X.filter fun x => ¬Paint A (Blank A H x) 2
  have sub : T ⊆ X := filter_subset _ _
  let b := fun x => if x∉T then 1 else 0
  have get (x) (hx : x∈X) : ∃ Z : Finset V, Z.card≤d ∧ (x∉T → Z=∅) ∧
      Paint A (Blank A (H \ Z) x) (b x+1) := by
    by_cases expensive : x∈T
    · obtain ⟨Z,z,pay⟩ := (small x hx).resolve_left (mem_filter.mp expensive).2
      refine ⟨Z,z,fun f => (f expensive).elim,?_⟩
      have eq : Blank A (H \ Z) x=Blank A H x \ Z := by ext;simp [Blank];tauto
      rw [eq];simpa [b,expensive] using pay
    have cheap : Paint A (Blank A H x) 2 := by
      by_contra h'
      exact expensive (mem_filter.mpr ⟨hx,h'⟩)
    exact ⟨∅,by simp,fun _ => rfl,by simpa [b,expensive] using cheap⟩
  choose! Z good using get
  let F := X.biUnion fun x => insert x (Blank A (H \ Z x) x)
  let K := H \ F
  have free (x) (hx : x∈X) (y) (hy : y∈K) (miss : ¬A x y) : y∈Z x := by
    obtain ⟨yh,off⟩ := mem_sdiff.mp hy
    by_contra no
    exact off (mem_biUnion.mpr ⟨x,hx,mem_insert_of_mem (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨yh,no⟩,miss,back x hx y yh⟩)⟩)
  refine ⟨T,sub,K,sdiff_subset,?_,?_,?_⟩
  · obtain ⟨_,j,lim,old⟩ := paid
    have aux := colourBlocks A ori H X Z b (fun x hx => (good _ hx).2.2)
    have sum : (∑ x∈X,b x)=X.card-T.card := by
      have eq : X.filter (fun x => x∉T) = X \ T := by ext;simp
      simp only [b,sum_boole,eq,Nat.cast_id]
      have := card_sdiff_add_card_eq_card sub;omega
    refine paySubset A _ _ ?_ (paintUnion A _ _ old aux) ?_
    · intro y hy
      by_cases inside : y∈F
      · exact mem_union_right _ inside
      have ny : y∉H := fun hy' => (mem_sdiff.mp hy).2 (mem_sdiff.mpr ⟨hy',inside⟩)
      have off : y∉X := fun hit => inside (mem_biUnion.mpr ⟨y,hit,mem_insert_self _ _⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ny⟩,off⟩)
    rw [sum_add_distrib,sum,sum_const_nat (m:=1) (fun _ _ => rfl),mul_one];omega
  · intro x hx
    apply le_trans _ (good x (sub hx)).1
    exact card_le_card (fun y hy => free x (sub hx) y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
  intro x hx off y hy
  by_contra miss
  have bad := free x hx y hy miss
  rw [(good x hx).2.1 off] at bad
  exact notMem_empty _ bad

omit [DecidableEq V] [Fintype V] [DecidableRel A] in
theorem quadratic (lim : (d+1)*(d+1) < 4*(n+1)) (l : m ≤ n) :
    m * (1+(d-m)) ≤ n := by
  by_cases high : d≤m
  · simpa [Nat.sub_eq_zero_of_le high] using l
  have sq (u v : ℕ) : 4*(u*v) ≤ (u+v)*(u+v) := by
    have aux (x y : ℕ) (le : x≤y) : 4*(x*y) ≤ (x+y)*(x+y) := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
      simp only [Nat.add_mul,Nat.mul_add]
      rw [Nat.mul_comm z x]
      omega
    rcases le_total u v with a|a
    · exact aux _ _ a
    rw [Nat.add_comm u v,Nat.mul_comm u v]
    exact aux _ _ a
  have k' := sq m (1+(d-m))
  rw [show m+(1+(d-m))=d+1 by omega] at k'
  omega

include ori in
theorem chooseRegion (H X : Finset V) (paid : PaidOff A H X s)
    (back : ∀ x∈X,∀ y∈H,¬A y x) (small : ∀ x∈X,Local A (Blank A H x) d)
    (bound : X.card * (1+(d-X.card)) ≤ n) :
    ∃ G ⊆ H, Safe A X G ∧ Paint A (univ \ G) (s+n) := by
  obtain ⟨T,sub,K,kh,pay,low,rest⟩ := reduceRows A ori H X paid back small
  obtain ⟨G,inc,ok,price⟩ := budgeted A X K T sub low rest
  refine ⟨G,inc.trans kh,ok,?_⟩
  have ct := card_le_card sub
  have le := Nat.mul_le_mul_right (d-X.card) ct
  rw [Nat.mul_add,mul_one] at price bound
  refine paySubset A _ _ ?_ (paintUnion A _ _ pay (paySet A ori (K \ G))) (by omega)
  intro y hy
  by_cases yk : y∈K
  · exact mem_union_right _ (mem_sdiff.mpr ⟨yk,(mem_sdiff.mp hy).2⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,yk⟩)

include ori in
theorem singleRow (H X : Finset V) (paid : PaidOff A H X s)
    (back : ∀ x∈X,∀ y∈H,¬A y x) (x : V) (hx : x∈X)
    (small : Local A (Blank A H x) d) (pos : 0<d) :
    Paint A (univ \ Sends A H {x}) (s+d) := by
  have low : Paint A (Blank A H x) (d+1) := by
    rcases small with yes|⟨Z,ct,pay⟩
    · exact paySubset A _ _ Subset.rfl yes (by omega)
    exact afterCost A ori _ _ pay (by omega)
  have pay := reuseColors A ori H X paid back {x} (singleton_subset_iff.mpr hx)
    (e:=d) (fun y hy => (mem_singleton.mp hy).symm ▸ low)
  rwa [card_singleton,mul_one] at pay

include ori in
theorem rebuild (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (hc : 1<c) (ht : 0<t) (onto : Function.Surjective w) (inj : Function.Injective a)
    (chi : ((c+t+t-1+c+n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (room : t+d≤n) (pos : 0<d) (lim : (d+1)*(d+1)<4*(n+1))
    (hyp : ∀ q : Fin c → V, Path A q → ∀ i, ∀ H, q (a i)∉H →
      Local A (Blank A H (q (a i))) d) : Placed A a u w := by
  by_contra no
  have cost : Profile w 1 1 0 := by simp [Profile,ones w onto]
  have need : Need c 0=c := by simp [Need]
  obtain ⟨m,p',f,Z,J,F,H,mp,mt,ready,path,_,_,ct,_,_,paid,back⟩ :=
    markedFailure A ori a u w cost onto hc chi (by omega) no
  let X := Marks p' a J
  have size : X.card=m := by
    unfold X Marks
    rw [card_image_of_injective _ (path.1.comp inj),ct]
  have small (x) (hx : x∈X) : Local A (Blank A H x) d := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hyp p' path i H (fun hit => Finset.disjoint_left.mp paid.1
      (mem_image_of_mem (p' ∘ a) hi) hit)
  obtain ⟨G,inc,safe,pay⟩ := chooseRegion A ori H X paid back small (quadratic lim (by omega))
  obtain ⟨q,g,pq,ends,both⟩ := rebuildIn A ori G hc u pay (by omega) chi
  have inside := both.trans inc
  apply block A X G safe (q ∘ a) (pq.1.comp inj)
    (fun i => both (mem_union_left _ (mem_image_of_mem q (mem_univ (a i))))) size
  have free : X ⊆ Rest q g := by
    intro y hy
    exact mem_sdiff.mpr ⟨mem_univ _,fun h' => Finset.disjoint_left.mp paid.1 hy (inside h')⟩
  refine forceRect A a u w cost (by simp [ones w onto]) no ready mt ht
    q g pq ends X size.ge free ?_ ?_
  · intro y hy
    have one := singleRow A ori H X paid back y hy (small _ hy) pos
    apply leafRoom A ori q g H X paid.1 y one _ chi
    rw [one_mul];omega
  exact fun y hy i => back _ hy _ (inside (mem_union_left _ (mem_image_of_mem q (mem_univ (a i)))))

/- One can choose the cheaper test separately at each vertex. -/
def Covered (D : Digraph V) (S : Finset V) (x : V) (d : ℕ) :=
  Cheap D (Remote D x \ S) 2 ∨
    ∃ Z : Finset V, Z.card≤d ∧ Cheap D ((Remote D x \ S) \ Z) 1

include ori in
omit [DecidableRel A] in
theorem pushPaint (D : Digraph V) (sub : ∀ x y,A x y → D.Adj y x)
    (same : fromRel A = fromRel D.Adj) (x : V) (S H Z : Finset V) (off : x∉S) (out : x∉H)
    (ok : Cheap D ((Remote D x \ S) \ Z) (e+1)) :
    Paint (Cut A S) (Blank (Cut A S) H x \ Z) (e+1) := by
  have inc (y) (hy : y∈Blank (Cut A S) H x \ Z) (free : y∉S) :
      y∈(Remote D x \ S) \ Z := by
    obtain ⟨a,nz⟩ := mem_sdiff.mp hy
    obtain ⟨here,b',c'⟩ := mem_filter.mp a
    have ne : y≠x := fun q => out (q ▸ here)
    have bad : ¬(fromRel D.Adj).Adj x y := by
      rw [←same,fromRel_adj]
      exact fun e' => e'.2.elim (fun h' => b' ⟨h',off,free⟩) (fun h' => c' ⟨h',free,off⟩)
    rw [fromRel_adj] at bad
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne,
      fun g => bad ⟨ne.symm,.inl g⟩,fun g => bad ⟨ne.symm,.inr g⟩⟩,free⟩,nz⟩
  obtain ⟨p',lim,good⟩ := reversePaint A sub (fun v e' => ori v v e' e') _ ok
  refine ⟨fun v => if v∈S then 0 else p' v,?_,?_⟩
  · intro v hv
    by_cases here : v∈S
    · simp [here]
    simpa [here] using lim v (inc v hv here)
  intro v hv w hw ed
  simp only [if_neg ed.2.1,if_neg ed.2.2]
  exact good _ (inc v hv ed.2.1) _ (inc w hw ed.2.2) ed.1

/-- No restriction on the positions, other than distinctness. The set
    S may have arbitrary cardinality. Its chromatic cost is s. -/
theorem coveredHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 1<t)
    (shape : Full c t 0 t true T)
    (chi : ((k-1+c+n+s : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (room : t+d≤n) (pos : 0<d) (lim : (d+1)*(d+1)<4*(n+1))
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
  obtain ⟨g,gi,ga⟩ := rebuild R ori' a u w (by omega) (by omega) onto (inj rfl) high room pos lim use
  exact ⟨g ∘ iso,gi.comp iso.injective,fun x y edge => es _ _ (ga _ _ (arcs _ _ edge)).1⟩

theorem atBurr (D : Digraph V) (T : Digraph (Fin k)) (ht : 1<t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (S : Finset V) (pay : Cheap D S s)
    (room : s+d<t) (pos : 0<d) (lim : (d+1)*(d+1)<4*(2*t-s))
    (small : ∀ x∉S, Covered D S x d) : ContainsSubdigraph D T := by
  obtain ⟨_,_,sz,_⟩ := sizes T shape (by omega)
  apply coveredHost D T ht shape (n:=2*t-1-s) _ (by omega) pos _ S pay small
  · exact le_trans (by exact_mod_cast (show k-1+c+(2*t-1-s)+s≤2*k-2 by omega)) chi
  rwa [show 2*t-1-s+1=2*t-s by omega]

theorem badCentre (D : Digraph V) (T : Digraph (Fin k)) (ht : 1<t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (no : ¬ContainsSubdigraph D T) (S : Finset V) (pay : Cheap D S s)
    (room : s+d<t) (pos : 0<d) (lim : (d+1)*(d+1)<4*(2*t-s)) :
    ∃ x∉S, ¬Cheap D (Remote D x \ S) 2 ∧
      ∀ Z : Finset V, Z.card≤d → ¬Cheap D ((Remote D x \ S) \ Z) 1 := by
  by_contra! h'
  apply no (atBurr D T ht shape chi S pay room pos lim _)
  intro x hx
  by_cases yes : Cheap D (Remote D x \ S) 2
  · exact Or.inl yes
  exact Or.inr (h' _ hx yes)

/- Each freely chosen pair consists of a parent and one private leaf.
   These pairs need not come from the marked sites. -/
def Fleet (P : Finset V) (f : V → V) :=
  Set.InjOn f ↑P ∧ Disjoint P (P.image f) ∧ ∀ x∈P,A x (f x)

def Support (P : Finset V) (f : V → V) := P ∪ P.image f

omit [Fintype V] in
theorem safeHall (P G : Finset V) (good : Safe A P G)
    (x : Fin t → V) (inj : Function.Injective x) (inside : ∀ i,x i∈G)
    (I : Finset (Fin t)) (size : I.card≤P.card) :
    HallOn (fun i => P.filter fun y => A y (x i)) I := by
  intro J sub
  let U := J.biUnion fun i => P.filter fun y => A y (x i)
  have inc : U ⊆ P := by
    intro v hv
    obtain ⟨_,_,hit⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hit).1
  have ct := card_sdiff_add_card_eq_card inc
  have im := card_image_of_injective J inj
  have s' := card_le_card sub
  have key := good (P \ U) sdiff_subset (J.image x) (image_subset_iff.mpr
    (fun i _ => inside i)) (by omega) (by
      intro y hy z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact fun edge => (mem_sdiff.mp hy).2
        (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,edge⟩⟩))
  change J.card ≤ U.card
  omega

omit [Fintype V] [DecidableRel A] in
theorem supported (P : Finset V) (f : V → V) (valid : Fleet A P f) :
    (Support P f).card = 2*P.card := by
  unfold Support
  rw [card_union_of_disjoint valid.2.1,card_image_of_injOn valid.1,two_mul]

omit [Fintype V] in
theorem route (P G : Finset V) (f : V → V) (valid : Fleet A P f) (good : Safe A P G)
    (x : Fin t → V) (inj : Function.Injective x) (inside : ∀ i,x i∈G)
    (I : Finset (Fin t)) (size : I.card≤P.card) (v : V) :
    Can A (Support P f) x (fun _ => 1) I := by
  obtain ⟨z,zi,edge⟩ := assign (fun i => P.filter fun y => A y (x i)) I (safeHall A P G good x inj inside I size) v
  have mem (i) (hi : i∈I) : z i∈P := (mem_filter.mp (edge i hi)).1
  have away (i) (hi : i∈I) (j) (hj : j∈I) : z i≠f (z j) := by
    intro e'
    exact Finset.disjoint_left.mp valid.2.1 (mem i hi) (mem_image.mpr ⟨_,mem j hj,e'.symm⟩)
  refine ⟨fun i => {z i,f (z i)},?_,?_⟩
  · intro i hi
    have first : z i∈Support P f := mem_union_left _ (mem i hi)
    have last : f (z i)∈Support P f := mem_union_right _ (mem_image_of_mem _ (mem i hi))
    exact ⟨insert_subset first (singleton_subset_iff.mpr last),edgeGift A
      (mem_filter.mpr ⟨first,(mem_filter.mp (edge i hi)).2⟩) (valid.2.2 _ (mem i hi)) (away i hi i hi)⟩
  intro i hi j hj ne
  have diff : z i ≠ z j := fun e' => ne (zi hi hj e')
  have last : f (z i) ≠ f (z j) := fun e' => diff (valid.1 (mem i hi) (mem j hj) e')
  exact Finset.disjoint_left.mpr (by
    intro y hy hz
    simp only [mem_insert,mem_singleton] at hy hz
    rcases hy with rfl|rfl
    · exact hz.elim diff (away i hi j hj)
    exact hz.elim (Ne.symm (away j hj i hi)) last)

theorem deployFleet (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (onto : Function.Surjective w) (inj : Function.Injective a) (hc : 1<c)
    (ready : Ready A a u w 1 0 m) (P G : Finset V) (f : V → V)
    (valid : Fleet A P f) (ct : P.card=m) (good : Safe A P G)
    (clear : Disjoint (Support P f) G) (q : Fin c → V) (path : Path A q)
    (inside : univ.image q ⊆ G) : Placed A a u w := by
  let g : Fin 0 → V := Fin.elim0
  have ends : Ends A q u g := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have sub : Support P f ⊆ Rest q g := by
    intro y hy
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro e'
    rcases mem_union.mp e' with hit|hit
    · exact Finset.disjoint_left.mp clear hy (inside hit)
    obtain ⟨i,_,_⟩ := mem_image.mp hit
    exact Fin.elim0 i
  obtain ⟨J,small,old⟩ := ready q g path ends (Support P f)
    (by rw [supported A _ _ valid,ct];omega)
  have add := route A P G f valid good (q ∘ a) (path.1.comp inj)
    (fun i => inside (mem_image_of_mem q (mem_univ (a i)))) (univ \ J)
    (by omega) (q ⟨0,by omega⟩)
  have eq : Duties w = (fun _ => 1) := ones w onto
  rw [←eq] at add
  exact realize A q path a u w g ends (combine A _ _ _ _ _ J (univ \ J) old add
    sdiff_subset sub sdiff_disjoint (by ext;simp))

/- Pay only the actual vertices of the pairs in H. A second price
   removes the forbidden rectangles, counted on the remaining vertices. -/
def Toll (H P : Finset V) (f : V → V) :=
  (H ∩ Support P f).card + Bill A P (H \ Support P f)

include ori in
theorem bypass (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (onto : Function.Surjective w) (inj : Function.Injective a) (hc : 1<c)
    (ready : Ready A a u w 1 0 m) (P H : Finset V) (f : V → V)
    (valid : Fleet A P f) (ct : P.card=m) (pay : Paint A (univ \ H) s)
    (chi : ((c+s+Toll A H P f : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a u w := by
  let K := H \ Support P f
  obtain ⟨G,inc,ok,lim⟩ := trim A P K
  have charge : Paint A (univ \ G) (s+Toll A H P f) := by
    have paid := paintUnion A _ _ (paintUnion A _ _ pay (paySet A ori (H ∩ Support P f)))
      (paySet A ori (K \ G))
    refine paySubset A _ _ ?_ paid (by unfold Toll;rw [Nat.add_assoc];exact Nat.add_le_add_left (Nat.add_le_add_left lim _) _)
    intro y hy
    by_cases inside : y∈H
    · by_cases touch : y∈Support P f
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨inside,touch⟩))
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨inside,touch⟩,(mem_sdiff.mp hy).2⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,inside⟩))
  obtain ⟨q,g,path,_,both⟩ := rebuildIn A ori G hc u charge (by simp [Need,Nat.add_assoc]) chi
  exact deployFleet A a u w onto inj hc ready P G f valid ct ok
    (Finset.disjoint_left.mpr fun _ h' hv => (mem_sdiff.mp (inc hv)).2 h')
    q path (subset_union_left.trans both)

def LockedAt (m c t : ℕ) (H : Finset V) :=
  ∀ P : Finset V, ∀ f : V → V, Fleet A P f → P.card=m →
    2*t ≤ Toll A H P f ∧ c+4*t-1 ≤ Toll A univ P f

include ori in
theorem universalLock (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (hc : 1<c) (ht : 1<t) (onto : Function.Surjective w) (inj : Function.Injective a)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (no : ¬Placed A a u w) :
    ∃ (m : ℕ) (p' : Fin c → V) (J : Finset (Fin t)) (H : Finset V),
      let X := Marks p' a J
      0<m ∧ m≤t ∧ X.card=m ∧ Path A p' ∧ Disjoint (univ.image p') H ∧
      (∀ x∈X,∀ y∈H,¬A y x) ∧ PaidOff A H X (c+t+t-1) ∧
      Ready A a u w 1 0 m ∧ LockedAt A m c t H := by
  have cost : Profile w 1 1 0 := by simp [Profile,ones w onto]
  have need : Need c 0=c := by simp [Need]
  obtain ⟨m,p',f,Z,J,F,H,mp,mt,ready,path,_,_,ct,_,inside,paid,back⟩ :=
    markedFailure A ori a u w cost onto hc chi (by omega) no
  rw [show c+t+0+t+1+0-2=c+t+t-1 by omega] at paid
  let X := Marks p' a J
  have size : X.card=m := by
    unfold X Marks
    rw [card_image_of_injective _ (path.1.comp inj),ct]
  have off : Disjoint (univ.image p') H := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv vh
    exact (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (inside vh)).1).1).2 (mem_union_left _ hv)
  refine ⟨m,p',J,H,mp,mt,size,path,off,back,paid,ready,?_⟩
  intro P g valid len
  obtain ⟨_,j,cap,pay⟩ := paid
  have all := afterCost A ori _ _ pay (n:=c+t+t-1) (by omega)
  constructor
  · by_contra! low
    exact no (bypass A ori a u w onto inj hc ready P H g valid len all
      (le_trans (by exact_mod_cast (show c+(c+t+t-1)+Toll A H P g≤2*(c+t+0+t)-2 by omega)) chi))
  by_contra! low
  have zero : Paint A (univ \ univ) 0 := by rw [sdiff_self];exact nilPaint A
  exact no (bypass A ori a u w onto inj hc ready P univ g valid len zero
    (le_trans (by exact_mod_cast (show c+0+Toll A univ P g≤2*(c+t+0+t)-2 by omega)) chi))

/- A directed miss splits into a genuine nonedge and a reverse arc.
   For the old marked parents the reverse term vanishes on H. -/
def Wrong (K : Finset V) (x : V) := K.filter fun y => A y x

include ori in
omit [Fintype V] in
theorem splitLoss (K : Finset V) (x : V) :
    (Loss A K x).card = (Blank A K x).card + (Wrong A K x).card := by
  have eq : Loss A K x = Blank A K x ∪ Wrong A K x := by
    ext y
    simp only [Loss,Blank,Wrong,mem_filter,mem_union]
    have := ori y x
    tauto
  rw [eq,card_union_of_disjoint (Finset.disjoint_left.mpr
    fun _ hy hz => (mem_filter.mp hy).2.2 (mem_filter.mp hz).2)]

omit [DecidableEq V] [Fintype V] in
theorem pureLoss (H K : Finset V) (x : V) (inc : K ⊆ H) (back : ∀ y∈H,¬A y x) :
    Loss A K x = Blank A K x := by
  ext y
  exact ⟨fun hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2,
    back _ (inc (mem_filter.mp hy).1)⟩,fun hy => mem_filter.mpr
      ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩⟩

omit [Fintype V] [DecidableRel A] in
theorem addPair (P : Finset V) (f : V → V) (ok : Fleet A P f)
    (x y : V) (off : x∉Support P f) (free : y∉Support P f) (ne : x≠y) (ed : A x y) :
    ∃ g : V → V, Fleet A (insert x P) g ∧ g x=y ∧ (∀ z∈P,g z=f z) ∧
      Support (insert x P) g=insert x (insert y (Support P f)) := by
  let g := fun z => if z=x then y else f z
  have gx : g x=y := by simp [g]
  have old (z) (hz : z∈P) : g z=f z := if_neg (fun (e' : z=x) => off
    (mem_union_left _ (show x∈P from e' ▸ hz)))
  have im : (insert x P).image g = insert y (P.image f) := by
    rw [image_insert,gx,image_congr old]
  have outside : y∉P.image f := fun a => free (mem_union_right _ a)
  refine ⟨g,⟨?_,?_,?_⟩,gx,old,?_⟩
  · intro i hi j hj eq
    rcases mem_insert.mp hi with rfl|vi <;> rcases mem_insert.mp hj with rfl|vj
    · rfl
    · rw [gx,old j vj] at eq
      exact (outside (mem_image.mpr ⟨j,vj,eq.symm⟩)).elim
    · rw [gx,old i vi] at eq
      exact (outside (mem_image.mpr ⟨i,vi,eq⟩)).elim
    rw [old i vi,old j vj] at eq
    exact ok.1 vi vj eq
  · rw [im]
    refine Finset.disjoint_left.mpr ?_
    intro z hz h'
    rcases mem_insert.mp hz with rfl|a
    · exact (mem_insert.mp h').elim ne (fun b' => off (mem_union_right _ b'))
    exact (mem_insert.mp h').elim (fun e' => free (mem_union_left _ (e' ▸ a)))
      (fun b' => Finset.disjoint_left.mp ok.2.1 a b')
  · intro z hz
    rcases mem_insert.mp hz with h'|a
    · rw [h',gx];exact ed
    rw [old _ a];exact ok.2.2 _ a
  unfold Support
  rw [im]
  ext z;simp only [mem_union,mem_insert];tauto

omit [Fintype V] [DecidableRel A] in
theorem restrictPairs (P Q : Finset V) (f : V → V) (ok : Fleet A P f) (sub : Q ⊆ P) :
    Fleet A Q f := by
  exact ⟨fun _ hi _ hj => ok.1 (sub hi) (sub hj),
    Disjoint.mono sub (image_mono f sub) ok.2.1,fun x hx => ok.2.2 _ (sub hx)⟩

include ori in
theorem completePairs (P : Finset V) (f : V → V) (ok : Fleet A P f) (le : P.card≤m)
    (high : ((2*m : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ Q : Finset V, ∃ g : V → V, Fleet A Q g ∧ Q.card=m ∧ P ⊆ Q ∧ ∀ z∈P,g z=f z := by
  let C := univ.filter fun R : Finset V => R.card≤m ∧ P ⊆ R ∧
    ∃ g : V → V, Fleet A R g ∧ ∀ z∈P,g z=f z
  have ne : P∈C := mem_filter.mpr ⟨mem_univ _,le,Subset.rfl,f,ok,fun _ _ => rfl⟩
  obtain ⟨R,hr,best⟩ := C.exists_max_image Finset.card ⟨P,ne⟩
  obtain ⟨cap,pr,g,valid,stay⟩ := (mem_filter.mp hr).2
  refine ⟨R,g,valid,?_,pr,stay⟩
  by_contra fail
  have sm := supported A R g valid
  obtain ⟨q,_,path,_,clear,_⟩ := receiver A ori (Support R g) (paySet A ori _)
    (c:=2) (by decide) (Fin.elim0 : Fin 0 → Fin 2)
    (le_trans (by exact_mod_cast (show Need 2 0 + (Support R g).card ≤ 2*m by simp [Need];omega)) high)
  have outside (i) := Finset.disjoint_left.mp clear (mem_image_of_mem q (mem_univ i))
  obtain ⟨j,good,_,old,_⟩ := addPair A R g valid (q 0) (q 1) (outside 0) (outside 1)
    (path.1.ne (by decide)) (path.2 0 1 rfl)
  have bigger := card_insert_of_notMem (show q 0∉R from fun a => outside 0 (mem_union_left _ a))
  have := best (insert (q 0) R) (mem_filter.mpr ⟨mem_univ _,by omega,
    pr.trans (subset_insert _ _),j,good,fun z hz => (old _ (pr hz)).trans (stay _ hz)⟩)
  omega

/- Take one actual arc in every 3-critical block. -/
omit [DecidableRel A] in
theorem insidePatch (B : Finset V) (valid : Patch (rev (⟨A⟩ : Digraph V)) B) :
    ∃ x∈B,∃ y∈B, x≠y ∧ A x y := by
  obtain ⟨z,F,_,rfl,bad,_⟩ := valid
  by_contra! none
  apply bad
  refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro x y e'
  obtain ⟨ne,arcs⟩ := (fromRel_adj _ _ _).mp e'
  have off : x.val≠y.val := fun eq => ne (Subtype.ext eq)
  have a : x.val∈insert z F := mem_insert_of_mem x.property
  have b' : y.val∈insert z F := mem_insert_of_mem y.property
  exact (arcs.elim (none _ b' _ a off.symm) (none _ a _ b' off)).elim

omit [DecidableRel A] in
theorem mix (L : List (Finset V)) (sep : L.Pairwise Disjoint)
    (patch : ∀ B∈L, Patch (rev (⟨A⟩ : Digraph V)) B)
    (P : Finset V) (f : V → V) (valid : Fleet A P f)
    (apart : ∀ B∈L,Disjoint B (Support P f)) :
    ∃ Q : Finset V, ∃ g : V → V, Fleet A Q g ∧ Q.card=P.card+L.length ∧
      P ⊆ Q ∧ (∀ x∈P,g x=f x) ∧ (∀ B∈L,∃ x∈Q,x∈B ∧ g x∈B) ∧
      ∀ z∈Support Q g,z∈Support P f ∨ ∃ B∈L,z∈B := by
  induction L with
  | nil => exact ⟨P,f,valid,by simp,Subset.rfl,by simp,by simp,fun _ hz => .inl hz⟩
  | cons B L ih =>
    obtain ⟨free,tail⟩ := List.pairwise_cons.mp sep
    obtain ⟨Q,g,ok,ct,inc,old,hit,used⟩ := ih tail
      (fun C hc => patch C (List.mem_cons_of_mem _ hc))
      (fun C hc => apart C (List.mem_cons_of_mem _ hc))
    obtain ⟨x,hx,y,hy,ne,ed⟩ := insidePatch A _ (patch B (List.mem_cons_self ..))
    have clear (z) (hz : z∈B) : z∉Support Q g := by
      intro h'
      rcases used z h' with a|⟨C,hc,mem⟩
      · exact Finset.disjoint_left.mp (apart B (List.mem_cons_self ..)) hz a
      exact Finset.disjoint_left.mp (free C hc) hz mem
    obtain ⟨j,more,xy,fixed,eq⟩ := addPair A Q g ok x y (clear x hx) (clear y hy) ne ed
    refine ⟨insert x Q,j,more,?_,inc.trans (subset_insert _ _),
      fun z hz => (fixed _ (inc hz)).trans (old _ hz),?_,?_⟩
    · rw [card_insert_of_notMem (show x∉Q from fun a => clear x hx (mem_union_left _ a)),
        List.length_cons];omega
    · intro C hc
      rcases List.mem_cons.mp hc with rfl|h'
      · exact ⟨x,mem_insert_self _ _,hx,xy.symm ▸ hy⟩
      obtain ⟨v,hv,a,b'⟩ := hit C h'
      exact ⟨v,mem_insert_of_mem hv,a,(fixed v hv).symm ▸ b'⟩
    intro z hz
    rw [eq,mem_insert,mem_insert] at hz
    rcases hz with rfl|rfl|inQ
    · exact Or.inr ⟨B,List.mem_cons_self ..,hx⟩
    · exact Or.inr ⟨B,List.mem_cons_self ..,hy⟩
    rcases used z inQ with yes|⟨C,hc,zC⟩
    · exact Or.inl yes
    exact Or.inr ⟨C,List.mem_cons_of_mem _ hc,zC⟩

omit [Fintype V] [DecidableRel A] in
theorem fromPairs (S : Finset V) (W : Set V) (out : ∀ x : ↥W,x.val∉S) (U : ↥W → Prop)
    (pairs : Pairs (fun x y : ↥W => A y.val x.val) U d) :
    ∃ P : Finset V, ∃ f : V → V, Fleet A P f ∧ d<2*P.card ∧ Disjoint S (Support P f) ∧
      ∀ x∈P,∃ v w : ↥W,v.val=x ∧ w.val=f x ∧ U v ∧ U w := by
  obtain ⟨n,lim,u,v,ui,vi,apart,ed⟩ := pairs
  let p := fun i => (v i).val
  let z := fun i => (u i).val
  have pi : Function.Injective p := fun _ _ e' => vi (Subtype.ext e')
  have zi : Function.Injective z := fun _ _ e' => ui (Subtype.ext e')
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let f := z ∘ Function.invFun p
  have eq (i) : f (p i) = z i := by simp [f,Function.leftInverse_invFun pi i]
  let P := univ.image p
  have inj : Set.InjOn f ↑P := by
    intro x hx y hy same
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [eq,eq] at same
    exact congrArg p (zi same)
  refine ⟨P,f,⟨inj,?_,?_⟩,?_,?_,?_⟩
  · refine Finset.disjoint_left.mpr ?_
    intro y hy inF
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha,h'⟩ := mem_image.mp inF
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    rw [eq] at h'
    exact apart j i (Subtype.ext h')
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [eq];exact (ed i).2.2
  · simpa only [P,card_image_of_injective _ pi,card_univ,Fintype.card_fin] using lim
  · refine Finset.disjoint_left.mpr ?_
    intro y hit there
    rcases mem_union.mp there with h'|h'
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h'
      exact out (v i) hit
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    rw [eq] at hit
    exact out (u j) hit
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨v i,u i,rfl,(eq i).symm,(ed i).2.1,(ed i).1⟩

/- In this statement A is the asymmetric working orientation. The old
   patches are really outside the pairs furnished by the transitive fans. -/
def Mixed (c t : ℕ) (Q : Finset V) (g : V → V) :=
  Fleet A Q g ∧ ∃ (L : List (Finset V)) (S P : Finset V) (z : V),
    L.length=(t+1)/3 ∧ L.Pairwise Disjoint ∧
    (∀ B∈L,Patch (rev (⟨A⟩ : Digraph V)) B ∧ B ⊆ S ∧ ∃ x∈Q,x∈B ∧ g x∈B) ∧
    P ⊆ Q ∧ Disjoint S (Support P g) ∧ z∉S ∧ Q.card=P.card+L.length ∧
    let s := 3*L.length
    ((2*t<c+s ∧ 2*t-1-s<2*P.card ∧ ∀ x∈P,A x z ∧ A (g x) z) ∨
     (budget t true-s+1<c ∧ budget t true-s<2*P.card ∧ ∀ x∈P,A z x ∧ A z (g x)))

theorem forcedMix (E : Digraph V) (T : Digraph (Fin k)) (ht : 2<t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel (rev E).Adj).chromaticNumber)
    (no : ¬ContainsSubdigraph (rev E) T) :
    ∃ Q g, Mixed E.Adj c t Q g := by
  obtain ⟨L,S,len,sep,blocks,_,_,cases'⟩ := simultaneous (rev E) T ht shape chi no
  let W := (↑S : Set V)ᶜ
  have out (x : ↥W) : x.val∉S := x.property
  have next (P : Finset V) (f : V → V) (valid : Fleet E.Adj P f)
      (dis : Disjoint S (Support P f)) := mix E.Adj L sep
    (fun B hb => (blocks B hb).1) P f valid
    (fun B hb => Disjoint.mono_left (blocks B hb).2 dis)
  rcases cases' with ⟨cs,z,yes⟩|⟨cs,z,yes⟩
  · obtain ⟨P,f,valid,low,dis,good⟩ := fromPairs E.Adj S W out
      (fun y => z≠y ∧ E.Adj y.val z.val) yes
    obtain ⟨Q,g,ok,ct,inc,old,hit,_⟩ := next P f valid dis
    have eq : Support P g=Support P f := by unfold Support;rw [image_congr old]
    refine ⟨Q,g,ok,L,S,P,z.val,len,sep,fun B hb =>
      ⟨(blocks _ hb).1,(blocks _ hb).2,hit _ hb⟩,inc,eq.symm ▸ dis,out z,ct,
      Or.inl ⟨cs,low,?_⟩⟩
    intro x hx
    obtain ⟨v,w,a,b',hv,hw⟩ := good _ hx
    rw [old x hx,←b',←a]
    exact ⟨hv.2,hw.2⟩
  obtain ⟨P,f,valid,low,dis,good⟩ := fromPairs E.Adj S W out
    (fun y => z≠y ∧ E.Adj z.val y.val) yes
  obtain ⟨Q,g,ok,ct,inc,old,hit,_⟩ := next P f valid dis
  have eq : Support P g=Support P f := by unfold Support;rw [image_congr old]
  refine ⟨Q,g,ok,L,S,P,z.val,len,sep,fun B hb =>
    ⟨(blocks _ hb).1,(blocks _ hb).2,hit _ hb⟩,inc,eq.symm ▸ dis,out z,ct,
    Or.inr ⟨cs,low,?_⟩⟩
  intro x hx
  obtain ⟨v,w,a,b',hv,hw⟩ := good _ hx
  rw [old x hx,←b',←a]
  exact ⟨hv.2,hw.2⟩

omit [DecidableRel A] in
theorem mixSize (Q : Finset V) (g : V → V) (good : Mixed A c t Q g) :
    budget t true < 2*Q.card+(t+1)/3 := by
  obtain ⟨_,L,_,P,_,len,_,_,_,_,_,count,cases'⟩ := good
  have : budget t true≤2*t-1 := by simp [budget];omega
  rcases cases' with ⟨_,cap,_⟩|⟨_,cap,_⟩ <;> omega

include ori in
theorem useMixed {H : Finset V} (Q : Finset V) (g : V → V) (good : Mixed A c t Q g)
    (lock : LockedAt A m c t H)
    (high : ((2*m : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∀ U ⊆ Q, U.card≤m →
      ∃ P : Finset V, ∃ f : V → V, Fleet A P f ∧ P.card=m ∧ U ⊆ P ∧
        (∀ z∈U,f z=g z) ∧ 2*t ≤ Toll A H P f ∧ c+4*t-1 ≤ Toll A univ P f := by
  intro U inc le
  obtain ⟨P,f,ok,ct,sub,fixed⟩ := completePairs A ori U g (restrictPairs A _ _ g good.1 inc) le high
  exact ⟨P,f,ok,ct,sub,fixed,lock _ _ ok ct⟩

/- The same critical region and the same parameter m work for ALL
   proposed menus, including the two types of pairs taken together. -/
theorem mixedObstruction (D : Digraph V) (T : Digraph (Fin k)) (ht : 2<t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (no : ¬ContainsSubdigraph D T) :
    ∃ E : Digraph V, ∃ (_ : DecidableRel E.Adj),
      (∀ x y,E.Adj x y → ¬E.Adj y x) ∧ (∀ x y,E.Adj x y → D.Adj y x) ∧
      fromRel E.Adj = fromRel D.Adj ∧
      ∃ (m : ℕ) (X H Q : Finset V) (g : V → V),
        0<m ∧ m≤t ∧ X.card=m ∧ PaidOff E.Adj H X (k-1) ∧
        (∀ x∈X,∀ y∈H,¬E.Adj y x) ∧ LockedAt E.Adj m c t H ∧
        Mixed E.Adj c t Q g ∧ budget t true < 2*Q.card+(t+1)/3 ∧
        ∀ U ⊆ Q, U.card≤m →
          ∃ P : Finset V, ∃ f : V → V, Fleet E.Adj P f ∧ P.card=m ∧ U ⊆ P ∧
            (∀ z∈U,f z=g z) ∧ 2*t ≤ Toll E.Adj H P f ∧ c+4*t-1 ≤ Toll E.Adj univ P f := by
  classical
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have es (x y) (edge : E.Adj x y) : D.Adj y x := sub _ _ edge
  rw [mirror D] at eq
  have miss : ¬ContainsSubdigraph (rev E) T := by
    rintro ⟨b',bi,ba⟩
    exact no ⟨b',bi,fun _ _ edge => es _ _ (ba _ _ edge)⟩
  obtain ⟨Q,g,good⟩ := forcedMix E T ht shape (by rwa [mirror E,eq]) miss
  obtain ⟨_,_,sz,_⟩ := sizes T shape (by omega)
  obtain ⟨iso,a,u,w,inj,onto,arcs⟩ := shape
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a (inj rfl)
  have fail : ¬Placed E.Adj a u w := by
    rintro ⟨b',bi,ba⟩
    exact no ⟨b' ∘ iso,bi.comp iso.injective,fun _ _ edge => es _ _ (ba _ _ (arcs _ _ edge))⟩
  rw [←eq] at chi
  obtain ⟨m,p',J,H,mp,mt,ct,_,_,back,paid,_,lock⟩ :=
    universalLock E.Adj asym a u w (by omega) (by omega) onto (inj rfl)
      (by rwa [show c+t+0+t=k by omega]) fail
  rw [show c+t+t-1=k-1 by omega] at paid
  have enough : ((2*m : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber :=
    le_trans (by exact_mod_cast (show 2*m≤2*k-2 by omega)) chi
  exact ⟨E,inferInstance,asym,es,eq,m,Marks p' a J,H,Q,g,mp,mt,ct,paid,back,lock,good,
    mixSize _ _ _ good,useMixed _ asym Q g good lock enough⟩

/- A lower bound for the same deletion problem. When each row has d
   misses and the rows of misses are disjoint, trim is sharp for d ≥ m. -/
section
variable {α β : Type} [DecidableEq α] [DecidableEq β] (R : α → β → Prop)
  [∀ x y, Decidable (R x y)]
omit [DecidableEq α] [DecidableEq β] in
theorem rowCap (X : Finset α) (G : Finset β) (ok : Safe R X G) (x : α) (hx : x∈X) :
    (Loss R G x).card<X.card := by
  by_contra! h'
  obtain ⟨I,sub,ct⟩ := exists_subset_card_eq h'
  have lim := ok {x} (singleton_subset_iff.mpr hx) I (sub.trans (filter_subset _ _)) ct.le
    (by
      intro a ha y hy
      rw [mem_singleton.mp ha];exact (mem_filter.mp (sub hy)).2)
  rw [card_singleton] at lim
  omega

omit [DecidableEq α] in
theorem sharp (X : Finset α) (H G : Finset β) (ok : Safe R X G)
    (large : ∀ x∈X,d≤(Loss R H x).card)
    (sep : ∀ x∈X,∀ y∈X,x≠y → Disjoint (Loss R H x) (Loss R H y)) :
    X.card*(d+1-X.card) ≤ (H \ G).card := by
  let U := fun x => Loss R H x \ G
  have sub : X.biUnion U ⊆ H \ G := by
    intro z hz
    obtain ⟨x,_,h'⟩ := mem_biUnion.mp hz
    exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h').1).1,(mem_sdiff.mp h').2⟩
  have eq : (X.biUnion U).card=∑ x∈X,(U x).card := by
    apply card_biUnion
    intro x hx y hy ne
    exact Disjoint.mono sdiff_subset sdiff_subset (sep x hx y hy ne)
  apply le_trans _ (card_le_card sub)
  rw [eq,←sum_const_nat (s:=X) (m:=d+1-X.card) (f:=fun _ => d+1-X.card) (fun _ _ => rfl)]
  apply sum_le_sum
  intro x hx
  have small := rowCap R X G ok x hx
  have cap := large x hx
  have tot := card_sdiff_add_card_inter (Loss R H x) G
  have bound : (Loss R H x ∩ G).card ≤ (Loss R G x).card :=
    card_le_card fun y hy => mem_filter.mpr ⟨(mem_inter.mp hy).2,(mem_filter.mp (mem_inter.mp hy).1).2⟩
  unfold U;omega
end

/- Any centre forced by badCentre has a matching among its non-neighbours.
   We choose real arcs even when the host contains digons or loops. -/
theorem coveredMatching (D : Digraph V) (Y : Finset V)
    (hard : ∀ Z : Finset V, Z.card≤d → ¬Cheap D (Y \ Z) 1) :
    ∃ P : Finset V, ∃ f : V → V, Fleet (rev D).Adj P f ∧ Support P f ⊆ Y ∧ d<2*P.card := by
  let C := univ.filter fun P : Finset V => ∃ f, Fleet (rev D).Adj P f ∧ Support P f ⊆ Y
  have ne : (∅ : Finset V)∈C := mem_filter.mpr ⟨mem_univ _,id,by simp [Fleet],by simp [Support]⟩
  obtain ⟨P,hp,best⟩ := C.exists_max_image Finset.card ⟨_,ne⟩
  obtain ⟨f,valid,inc⟩ := (mem_filter.mp hp).2
  refine ⟨P,f,valid,inc,?_⟩
  by_contra! bound
  let W := Y \ Support P f
  have missing (x y) (hx : x∈W) (hy : y∈W) (ne' : x≠y) : ¬D.Adj y x := by
    intro ed
    obtain ⟨a,b'⟩ := mem_sdiff.mp hx
    obtain ⟨e',r'⟩ := mem_sdiff.mp hy
    obtain ⟨g,more,_,_,eq⟩ := addPair (rev D).Adj P f valid x y b' r' ne' ed
    have := best (insert x P) (mem_filter.mpr ⟨mem_univ _,g,more,by
      rw [eq];exact insert_subset a (insert_subset e' inc)⟩)
    rw [card_insert_of_notMem (show x∉P from fun z => b' (mem_union_left _ z))] at this
    omega
  apply hard (Support P f) ((supported _ _ _ valid).le.trans bound)
  refine ⟨Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
  intro x y edge
  obtain ⟨ne',arcs⟩ := (fromRel_adj _ _ _).mp edge
  have diff : x.val≠y.val := fun eq => ne' (Subtype.ext eq)
  exact (arcs.elim (missing y.val x.val y.property x.property diff.symm)
    (missing x.val y.val x.property y.property diff)).elim

theorem hiddenPairs (D : Digraph V) (T : Digraph (Fin k)) (ht : 1<t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (no : ¬ContainsSubdigraph D T) (S : Finset V) (pay : Cheap D S s)
    (room : s+d<t) (pos : 0<d) (lim : (d+1)*(d+1)<4*(2*t-s)) :
    ∃ x∉S, ¬Cheap D (Remote D x \ S) 2 ∧
      ∃ P : Finset V, ∃ f : V → V, Fleet (rev D).Adj P f ∧
        Support P f ⊆ Remote D x \ S ∧ d<2*P.card := by
  obtain ⟨x,hx,bad,hard⟩ := badCentre D T ht shape chi no S pay room pos lim
  exact ⟨x,hx,bad,coveredMatching D _ hard⟩

#print axioms spread
#print axioms maximal
#print axioms witness
#print axioms trim
#print axioms block
#print axioms budgeted
#print axioms colourBlocks
#print axioms reduceRows
#print axioms quadratic
#print axioms chooseRegion
#print axioms singleRow
#print axioms rebuild
#print axioms pushPaint
#print axioms coveredHost
#print axioms atBurr
#print axioms badCentre
#print axioms safeHall
#print axioms supported
#print axioms route
#print axioms deployFleet
#print axioms bypass
#print axioms universalLock
#print axioms splitLoss
#print axioms pureLoss
#print axioms addPair
#print axioms restrictPairs
#print axioms completePairs
#print axioms insidePatch
#print axioms mix
#print axioms fromPairs
#print axioms forcedMix
#print axioms mixSize
#print axioms useMixed
#print axioms mixedObstruction
#print axioms rowCap
#print axioms sharp
#print axioms coveredMatching
#print axioms hiddenPairs
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen
