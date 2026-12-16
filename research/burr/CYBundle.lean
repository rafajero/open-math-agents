import CXBundle
/- Burr P5, CY. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Local lists of colours and cross degrees. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
set_option maxHeartbeats 3000000

variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {c t k n m d s r b l h p : ℕ}

variable {a : Fin t → Fin c} {u : Fin 0 → Fin c} {w : Fin t → Fin t}
  {H X P F K M N : Finset V} {q : Fin c → V}

/- A vertex whose entire out-neighbourhood can be given distinct labels.
   One may choose the lists arbitrarily, subject to the local lower bounds.
   Use an integer common denominator for the reciprocal indegrees. -/
omit [Fintype V] [DecidableEq V] in
theorem rowHall {α : Type} [DecidableEq α] (U W : Finset V) (L : V → Finset α)
    (ul : U.Nonempty) (size : W.card ≤ U.card)
    (each : ∀ y∈W, (Incoming A U y).card ≤ (L y).card) :
    ∃ v∈U, HallOn L (out A W v) := by
  let C := U.card.factorial
  let d := fun y => (Incoming A U y).card
  let wgt := fun y => C / d y
  have pos : 0<C := Nat.factorial_pos _
  have exactW (y : V) (h : 0<d y) : d y * wgt y=C :=
    Nat.mul_div_cancel' (Nat.dvd_factorial h (card_le_card (filter_subset _ _)))
  have total : (∑ x∈U, ∑ y∈out A W x, wgt y) ≤ ∑ _∈W, C := by
    simp only [out,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    rw [←sum_filter,sum_const,smul_eq_mul]
    change d y * wgt y ≤ C
    exact Nat.mul_div_le _ _
  have small : ∃ x∈U, (∑ y∈out A W x, wgt y) ≤ C := by
    by_contra! bad
    have lt := sum_lt_sum_of_nonempty ul (f:=fun _ => C) bad
    have abs := lt.trans_le total
    simp only [sum_const,smul_eq_mul] at abs
    exact abs.not_ge (Nat.mul_le_mul_right _ size)
  obtain ⟨v,hv,cap⟩ := small
  refine ⟨v,hv,fun I sub => ?_⟩
  by_contra! bad
  have live := card_pos.mp (show 0<I.card by omega)
  have all (y) (hy : y∈I) : C < I.card * wgt y := by
    obtain ⟨yw,ed⟩ := mem_filter.mp (sub hy)
    have p : 0<d y := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,ed⟩⟩
    have eq := exactW y p
    have wp : 0<wgt y := Nat.pos_of_mul_pos_left (eq.symm ▸ pos : 0 < d y * wgt y)
    have lt : d y < I.card :=
      ((each _ yw).trans (card_le_card (subset_biUnion_of_mem L hy))).trans_lt bad
    exact eq.symm.trans_lt (Nat.mul_lt_mul_of_pos_right lt wp)
  have lt := sum_lt_sum_of_nonempty live all
  rw [sum_const,smul_eq_mul,←mul_sum] at lt
  have smallI := (sum_le_sum_of_subset sub (f:=wgt)).trans cap
  exact lt.not_ge (Nat.mul_le_mul_left _ smallI)

/- Pay the marks and one *whole row* with the same palette. -/
include ori in
omit [Fintype V] in
theorem tintRow (U W N : Finset V) (ul : U.Nonempty) (size : W.card ≤ U.card)
    (back : ∀ x∈N, ∀ y∈W, ¬A y x)
    (marks : N.card ≤ l)
    (cap : ∀ y∈W, (Incoming A U y).card+(Incoming A N y).card ≤ l) :
    ∃ v∈U, (out A W v).card≤l ∧ Paint A (N ∪ out A W v) l := by
  obtain ⟨f,fb,fc⟩ := paySet A ori N
  let L := fun y => range l \ (Incoming A N y).image f
  have enough (y) (hy : y∈W) : (Incoming A U y).card ≤ (L y).card := by
    have eq := card_sdiff_add_card_inter (range l) ((Incoming A N y).image f)
    have low := (card_le_card (inter_subset_right (s₁:=range l)
      (s₂:=(Incoming A N y).image f))).trans card_image_le
    have := cap y hy
    rw [card_range] at eq
    unfold L
    omega
  obtain ⟨v,hv,hall⟩ := rowHall A U W L ul size enough
  obtain ⟨g,gi,gl⟩ := assign L _ hall 0
  have ww (y) (hy : y∈out A W v) := (mem_filter.mp hy).1
  have ct := card_le_card_of_injOn (s:=out A W v) (t:=range l) g
    (fun x hx => (mem_sdiff.mp (gl x hx)).1) gi
  rw [card_range] at ct
  refine ⟨v,hv,ct,fun x => if x∈N then f x else g x,?_,?_⟩
  · intro x hx
    by_cases en : x∈N
    · simp only [if_pos en];exact (fb x en).trans_le marks
    simp only [if_neg en]
    exact mem_range.mp (mem_sdiff.mp (gl x ((mem_union.mp hx).resolve_left en))).1
  intro x hx y hy ed
  by_cases xn : x∈N <;> by_cases yn : y∈N
  · simp only [if_pos xn,if_pos yn];exact fc x xn y yn ed
  · simp only [if_pos xn,if_neg yn]
    exact fun eq => (mem_sdiff.mp (gl y ((mem_union.mp hy).resolve_left yn))).2
      (mem_image.mpr ⟨x,mem_filter.mpr ⟨xn,ed⟩,eq⟩)
  · exact (back y yn x (ww x ((mem_union.mp hx).resolve_left xn)) ed).elim
  simp only [if_neg xn,if_neg yn]
  intro eq
  have same := gi ((mem_union.mp hx).resolve_left xn) ((mem_union.mp hy).resolve_left yn) eq
  subst y
  exact ori _ _ ed ed

/- Local bound d+1, with d colours left for the non-neighbours in
   the opposite zone since at least one omitted mark is missed. -/
def LocalCap (d : ℕ) := ∀ (x : V) (K : Finset V), x∉K → Paint A (Blank A K x) (d+1)

variable {v : V} {J : Finset (Fin t)} {p₀ l₀ : Fin t → V}

theorem Level.localCaps (st : Level A a u w H X s) (thin : LocalCap A d) :
    Caps A H X (d+1) :=
  fun x hx => thin x H (Finset.disjoint_left.mp st.paid.1 hx)


/- Inspired by the low-degree count and the protected last leaf of
   @zxcipo753, PR 290001. Apply asymmetry in each Hall subset of parents.
   The other endpoints, which are outside Z, retain their full threshold. -/
def NeedRow (r : ℕ) := r+(r-1)/2

include ori in
omit [Fintype V] [DecidableEq V] in
theorem oneLight (I : Finset V) (live : I.Nonempty) :
    ∃ x∈I, (out A I x).card ≤ (I.card-1)/2 := by
  by_contra! high
  have := BurrP1.Batch.LocalMove.pressure (⟨A⟩ : Digraph V) true ori I live
    (r:=(I.card-1)/2+1) (fun x hx => by
      exact le_trans (Nat.succ_le_of_lt (high x hx)) (card_le_card fun _ hy =>
        mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩))
  omega

include ori in
omit [Fintype V] in
theorem rowSupply {D Z I : Finset V} (size : D.card ≤ r)
    (id' : I ⊆ D) (entry : ∀ x∈I, NeedRow r ≤ (out A Z x).card) :
    I.card ≤ (I.biUnion (out A (Z \ D))).card := by
  by_cases live : I.Nonempty
  · obtain ⟨x,hx,deg⟩ := oneLight A ori I live
    have inc : out A Z x ∩ D ⊆ (D \ I) ∪ out A I x := by
      intro y hy
      obtain ⟨e,yd⟩ := mem_inter.mp hy
      by_cases yi : y∈I
      · exact mem_union_right _ (mem_filter.mpr ⟨yi,(mem_filter.mp e).2⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨yd,yi⟩)
    have := (card_le_card inc).trans (card_union_le _ _)
    have := countOut A (Z:=Z) (T:=D) (x:=x)
    have := card_sdiff_add_card_eq_card id'
    have := card_le_card (subset_biUnion_of_mem (out A (Z \ D)) hx)
    have enough := entry x hx
    unfold NeedRow at enough
    omega
  simp [not_nonempty_iff_eq_empty.mp live]

include ori in
omit [Fintype V] in
theorem sharpHall {D Z Y : Finset V} (small : (D ∩ Z).card + Y.card ≤ r)
    (ct : D.card=r) (wide : ∀ x∈P, P.card+2*r ≤ (out A Z x).card)
    (entry : ∀ x∈D ∪ Y, 2*r ≤ (out A Z x).card ∨
      (x∈D ∩ Z ∧ NeedRow r ≤ (out A Z x).card)) :
    HallOn (out A (Z \ D)) ((P ∪ D) ∪ Y) := by
  intro I sub
  have hit (x) (hx : x∈I) : out A (Z \ D) x ⊆ I.biUnion (out A (Z \ D)) :=
    fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩
  have subZ (x) : out A Z x ∩ D ⊆ D ∩ Z := by
    intro v hv
    obtain ⟨e,dv⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨dv,(mem_filter.mp e).1⟩
  by_cases old : (I ∩ P).Nonempty
  · obtain ⟨x,hx⟩ := old
    obtain ⟨hi,hp⟩ := mem_inter.mp hx
    have := countOut A (Z:=Z) (T:=D) (x:=x)
    have := card_le_card (subZ x)
    have := wide x hp
    have := card_le_card (hit x hi)
    have := card_le_card sub
    have := card_union_le P D
    have := card_union_le (P ∪ D) Y
    omega
  have id' : I ⊆ D ∪ Y := by
    intro x hx
    rcases mem_union.mp (sub hx) with par|y
    · exact mem_union_left _ ((mem_union.mp par).resolve_left
        (fun xp => old ⟨x,mem_inter.mpr ⟨hx,xp⟩⟩))
    exact mem_union_right _ y
  by_cases rich : ∃ x∈I, 2*r ≤ (out A Z x).card
  · obtain ⟨x,hx,hi⟩ := rich
    have := countOut A (Z:=Z) (T:=D) (x:=x)
    have := card_le_card (hit x hx)
    have := card_le_card id'
    have := card_union_le D Y
    have := card_le_card (subZ x)
    omega
  push Not at rich
  have all (x) (hx : x∈I) := (entry x (id' hx)).resolve_left (not_le.mpr (rich x hx))
  exact rowSupply A ori ct.le (fun x hx => (mem_inter.mp (all x hx).1).1)
    (fun x hx => (all x hx).2)

def LightField (q : Fin c → V) (F P : Finset V) (r : ℕ) :=
  (Room q F P).filter fun x => NeedRow r ≤ (out A (Room q F P) x).card
noncomputable def LightPool (q : Fin c → V) (F P : Finset V) (J : Finset (Fin t))
    (p l : Fin t → V) (r : ℕ) :=
  LightField A q F P r ∪ Loose A q F P J p l r

/-- Actual residual sites. The donor set depends on the chosen path and support. -/
noncomputable def LightZone (a : Fin t → Fin c) (w : Fin t → Fin t)
    (H X P : Finset V) (r : ℕ) :=
  (Sends A H P).filter fun y =>
    ∃ (q : Fin c → V) (F : Finset V) (J : Finset (Fin t)) (p l : Fin t → V), StartPairs A a w X q F J p l ∧
      univ.image q ⊆ Sends A H P ∧ y∈LeftSites a q J ∧
      (Incoming A (LightPool A q F P J p l r) y).card < r

structure BlockSet (X M : Finset V) (r : ℕ) : Prop where
  sub : M ⊆ X
  size : M.card=r
  pos : 0<r
  half : 2*r≤X.card
  big : 5≤X.card

omit [Fintype V] in
theorem BlockSet.count (g : BlockSet X M r) : (X \ M).card+r=X.card := by
  rw [←g.size,card_sdiff_add_card_eq_card g.sub]


/- The extra hypothesis on the local budget is only needed to
   guarantee enough fresh leaves for every retained mark. -/
include ori in
theorem Level.flexCap (st : Level A a u w H X s) (hm : 5≤X.card)
    (thin : Caps A H X (d+1)) (cash : d+3+r≤2*X.card) (px : P ⊆ X) (pr : P.card+r=X.card)
    (pairs : StartPairs A a w X q F J p₀ l₀)
    (inside : univ.image q ⊆ Sends A H P)
    (high : r ≤ Dual (out A (LeftSites a q J)) (LightPool A q F P J p₀ l₀ r)) :
    Placed A a u w := by
  have base := pairs.toBase
  let S := LeftSites a q J
  let Z := Room q F P
  obtain ⟨C,cd,_,ok,eq⟩ := fullRank (out A S) (LightPool A q F P J p₀ l₀ r) ∅ (empty_subset _)
    (by intro B sub; simp [subset_empty.mp sub])
  obtain ⟨D,dc,ct⟩ := exists_subset_card_eq (high.trans eq.ge)
  let Y := (Repairs J l₀ D).image p₀
  have df (x) (hx : x∈D) (xf : x∈F) : x∈Loose A q F P J p₀ l₀ r :=
    (mem_union.mp (cd (dc hx))).resolve_left (fun z =>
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
    rcases mem_union.mp (cd (dc hv)) with a'|l
    · exact Or.inl (mem_filter.mp a').1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp l
    exact Or.inr (pairs.exactF.symm ▸ mem_union_right _ (mem_image_of_mem _ (mem_filter.mp hi).1))
  have dp : Disjoint P D := by
    refine Finset.disjoint_left.mpr ?_
    intro v hp hd
    rcases use v hd with z|f
    · exact (mem_sdiff.mp z).2 (mem_union_right _ hp)
    exact (mem_sdiff.mp (base.sub f)).2 (px hp)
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
    · rcases mem_union.mp (cd (dc d')) with z|l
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
  have all : Covers A P S := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (inside (mem_image_of_mem _ (mem_univ (a i))))).2 x hx
  have safe : Safe A (P ∪ D) S := by
    have ss : S.card=X.card := (card_image_of_injective _ (base.path.1.comp st.inj)).trans base.size
    apply (reduction A P D _ all (b:=0) (by omega)).mpr
    exact fun B bc _ => ok B (bc.trans dc)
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
        · exact Finset.disjoint_left.mp st.paid.1 (px hp) (mem_filter.mp (inside onq)).1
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
theorem Level.blockCap (st : Level A a u w H X s)
    (thin : Caps A H X (d+1)) (cash : d+3+r≤2*X.card) (no : ¬Placed A a u w) (g : BlockSet X M r)
    (pairs : StartPairs A a w X q F J p₀ l₀) (inside : univ.image q ⊆ Sends A H (X \ M)) :
    ∃ B ⊆ LeftSites a q J, B ⊆ LightZone A a w H X (X \ M) r ∧
      (X \ M).card+(Feed A (LightPool A q F (X \ M) J p₀ l₀ r) B).card < B.card := by
  have base := pairs.toBase
  let P := X \ M
  let D := LightPool A q F P J p₀ l₀ r
  have low : Dual (out A (LeftSites a q J)) D < r :=
    lt_of_not_ge fun hi => no (Level.flexCap A ori st g.big thin cash sdiff_subset g.count pairs inside hi)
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
theorem Level.rangeCap (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+2*r+2*NeedRow r≤3*X.card) (g : BlockSet X M r) (hv : v∈LightZone A a w H X (X \ M) r) :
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
theorem Level.omitCap (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (g : BlockSet X M r) (base : Base A a w X q F J)
    (inside : univ.image q ⊆ Sends A H (X \ M)) :
    M ⊆ LightField A q F (X \ M) r := by
  intro x hx
  have hx' := g.sub hx
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩
  · intro hit
    rcases mem_union.mp hit with h|h
    · rcases mem_union.mp h with onq|used
      · exact Finset.disjoint_left.mp st.paid.1 hx' (mem_filter.mp (inside onq)).1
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
theorem Level.missCap (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (g : BlockSet X M r) (hv : v∈LightZone A a w H X (X \ M) r) :
    ∃ x∈M, ¬A x v := by
  obtain ⟨_,q,F,J,p,l,pairs,inside,_,low⟩ := mem_filter.mp hv
  have sub := Level.omitCap A ori st thin cash g pairs.toBase inside
  by_contra! all
  have sm := card_le_card (show M ⊆ Incoming A (LightPool A q F (X \ M) J p l r) v from
    fun x hx => mem_filter.mpr ⟨mem_union_left _ (sub hx),all x hx⟩)
  exact low.not_ge (g.size ▸ sm)

include ori in
theorem Level.moveCap (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card) (_g : BlockSet X M r) (h : BlockSet X N r)
    (mn : Disjoint M N) (base : Base A a w X q F J)
    (inside : univ.image q ⊆ Sends A H (X \ M))
    {y : V} (hot : y∈LightZone A a w H X (X \ N) r) :
    y∉univ.image q ∧ y∉X \ M ∧ Mobile A q F (X \ M) r y := by
  have yh := (mem_filter.mp (mem_filter.mp hot).1).1
  obtain ⟨x,hx,lost⟩ := Level.missCap A ori st thin cash h hot
  have away : y∉univ.image q := fun yq => lost ((mem_filter.mp (inside yq)).2 x
    (mem_sdiff.mpr ⟨h.sub hx,Finset.disjoint_right.mp mn hx⟩))
  let P := X \ M
  refine ⟨away,fun xp => Finset.disjoint_left.mp st.paid.1 (mem_sdiff.mp xp).1 yh,?_⟩
  have lim := Level.rangeCap A ori st thin slack h hot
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
theorem Level.inCap (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card) (g : BlockSet X M r) (h : BlockSet X N r)
    (mn : Disjoint M N) (hv : v∈LightZone A a w H X (X \ M) r) :
    (Incoming A (LightZone A a w H X (X \ N) r) v).card + (Incoming A M v).card
      < r+(t-X.card) := by
  obtain ⟨_,q,F,J,p,l,pairs,inside,_,low⟩ := mem_filter.mp hv
  let P := X \ M
  let L := LightZone A a w H X (X \ N) r
  let D := LightPool A q F P J p l r
  let loss := fun i => if p i∈L then p i else l i
  have mobile (y) (hy : y∈L) := Level.moveCap A ori st thin cash slack g h mn pairs.toBase inside hy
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
  have sub := Level.omitCap A ori st thin cash g pairs.toBase inside
  let U := Incoming A (LightZone A a w H X (X \ N) r) v
  let W := Incoming A M v
  have apart : Disjoint U W := Finset.disjoint_left.mpr fun x hx xm =>
    Finset.disjoint_left.mp st.paid.1 (g.sub (mem_filter.mp xm).1)
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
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

include ori in
theorem Level.freeColour (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card)
    (g : BlockSet X M r) (mn : Disjoint M N)
    (hv : v∈LightZone A a w H X (X \ M) r) :
    Paint A (Blank A (LightZone A a w H X (X \ N) r) v) d := by
  let W := LightZone A a w H X (X \ N) r
  obtain ⟨x,hx,miss⟩ := Level.missCap A ori st thin cash g hv
  have xp : x∈X \ N := mem_sdiff.mpr ⟨g.sub hx,Finset.disjoint_left.mp mn hx⟩
  have send (y) (hy : y∈W) := (mem_filter.mp (mem_filter.mp hy).1).2 x xp
  have vh := (mem_filter.mp (mem_filter.mp hv).1).1
  have off : v∉insert x W := by
    intro hit
    rcases mem_insert.mp hit with rfl|vw
    · exact Finset.disjoint_left.mp st.paid.1 (g.sub hx) vh
    exact miss (send _ vw)
  refine dropColour A _ x (paySubset A _ _ ?_ (thin v _ off) le_rfl)
    (fun y hy => send _ (mem_filter.mp hy).1)
  intro y hy
  rcases mem_insert.mp hy with rfl|bl
  · exact mem_filter.mpr ⟨mem_insert_self _ _,st.back _ (g.sub hx) _ vh,miss⟩
  exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp bl).1,(mem_filter.mp bl).2⟩


/-- A set that can be omitted from the zone cover. The retained marks
    can absorb p vertices. The dropped marks supply any excess. -/
def Skip (N E : Finset V) (p : ℕ) :=
  ∀ B ⊆ E, B.card ≤ p+(Feed A N B).card

omit [Fintype V] [DecidableEq V] in
theorem smallSkip {E : Finset V} (h : E.card ≤ p) : Skip A N E p :=
  fun _ sub => (card_le_card sub).trans (by omega)

/- Every matching into I permits deleting its targets in addition
   to any p vertices. -/
omit [Fintype V] in
theorem rankedSkip (I N : Finset V) (p : ℕ) (high : h≤Dual (out A I) N) :
    ∃ E ⊆ I, Skip A N E p ∧ (I \ E).card ≤ I.card-p-h := by
  obtain ⟨S,sn,_,ok,sz⟩ := fullRank (out A I) N ∅ (empty_subset _)
    (by intro B sub; simp [subset_empty.mp sub])
  by_cases live : S.Nonempty
  · obtain ⟨v,_⟩ := live
    obtain ⟨f,fi,hit⟩ := assign _ _ ok v
    let R := S.image f
    have ri : R ⊆ I := image_subset_iff.mpr fun x hx => (mem_filter.mp (hit x hx)).1
    have rc : R.card=S.card := card_image_of_injOn fi
    obtain ⟨F,fs,fc⟩ := exists_subset_card_eq (min_le_left (I \ R).card p)
    refine ⟨R ∪ F,union_subset ri (fs.trans sdiff_subset),?_,?_⟩
    · intro B be
      have sub : B ⊆ F ∪ (Feed A N B).image f := by
        intro y hy
        rcases mem_union.mp (be hy) with hr|hf
        · obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
          exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr
            ⟨sn hx,_,hy,(mem_filter.mp (hit x hx)).2⟩,rfl⟩)
        exact mem_union_left _ hf
      exact (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (by omega) card_image_le))
    have := card_sdiff_add_card_eq_card ri
    have := card_sdiff_add_card_eq_card fs
    rw [show I \ (R ∪ F) = (I \ R) \ F by ext;simp;tauto]
    omega
  obtain ⟨E,ei,ec⟩ := exists_subset_card_eq (min_le_left I.card p)
  have := not_nonempty_iff_eq_empty.mp live
  rw [this,card_empty] at sz
  have := card_sdiff_add_card_eq_card ei
  exact ⟨E,ei,smallSkip A (by omega),by omega⟩

/- If even a small matching is impossible, cover its arcs instead.
   Away from the cover, the zone shares its palette with the marks. -/
include ori in
omit [Fintype V] in
theorem sparseJoin (I N : Finset V)
    (thin : LocalCap A d) (off : Disjoint N I) (back : ∀ x∈N, ∀ y∈I, ¬A y x)
    (lim : h≤N.card) (low : Dual (out A I) N<h) :
    Paint A (N ∪ I) (max N.card (d+1)+(h-1)) := by
  obtain ⟨U,un,T,ti,sz,cover⟩ := Duo.cut A N I low
  have := card_sdiff_add_card_eq_card un
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(N \ U).card by omega)
  have anti (z) (hz : z∈N \ U) (y) (hy : y∈I \ T) : ¬A z y ∧ ¬A y z := by
    obtain ⟨zn,zu⟩ := mem_sdiff.mp hz
    obtain ⟨yi,yt⟩ := mem_sdiff.mp hy
    exact ⟨fun ed => (cover z zn y yi ed).elim zu yt,back z zn y yi⟩
  have cheap : Paint A (I \ T) (d+1) := paySubset A _ _ (fun y hy =>
    mem_filter.mpr ⟨(mem_sdiff.mp hy).1,anti _ hx _ hy⟩)
    (thin x I (Finset.disjoint_left.mp off (mem_sdiff.mp hx).1)) le_rfl
  have join := reuseMax A _ _ (paySet A ori _) cheap anti
  refine paySubset A _ _ ?_ (paintUnion A _ _ join (paySet A ori (U ∪ T)))
    (by have := card_union_le U T;omega)
  intro z hz
  rcases mem_union.mp hz with zn|zi
  · by_cases zu : z∈U
    · exact mem_union_right _ (mem_union_left _ zu)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨zn,zu⟩))
  by_cases zt : z∈T
  · exact mem_union_right _ (mem_union_right _ zt)
  exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨zi,zt⟩))

/- The cover need not include all of the hot zone. A deficient set
   has strictly more vertices than the number of retained marks. -/
include ori in
theorem Level.cutPrice (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (no : ¬Placed A a u w) (g : BlockSet X M r)
    {E : Finset V} (skip : Skip A M E (X \ M).card)
    (zone : Paint A (M ∪ (LightZone A a w H X (X \ M) r \ E)) n) :
    2*(c+2*t)-2 < c+(s-X.card)+(d+1)*(X \ M).card+n := by
  let P := X \ M
  have rows := sharedUnion A ori H P (e:=d)
    (fun x hx => Level.localCaps A st thin x (mem_sdiff.mp hx).1)
  obtain ⟨_,j,cap,bill⟩ := st.paid
  have all := paintUnion A _ _ (paintUnion A _ _ bill rows) zone
  by_contra! small
  obtain ⟨p,path,off⟩ := freshPath A ori _ all st.hc
    (le_trans (by exact_mod_cast (show c+(j+(d+1)*P.card+n)≤2*(c+2*t)-2 by unfold P;omega))
      st.chi)
  have inside : univ.image p ⊆ Sends A H P := by
    intro v hv
    have safe := Finset.disjoint_left.mp off hv
    have vm : v∉M := fun h => safe (mem_union_right _ (mem_union_left _ h))
    have vh : v∈H := by
      by_contra out
      apply safe
      apply mem_union_left
      by_cases vx : v∈X
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨v,mem_sdiff.mpr ⟨vx,vm⟩,mem_insert_self _ _⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,out⟩,vx⟩)
    refine mem_filter.mpr ⟨vh,fun x hx => ?_⟩
    by_contra absent
    exact safe (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨x,hx,mem_insert_of_mem (mem_filter.mpr
        ⟨vh,absent,st.back x (mem_sdiff.mp hx).1 v vh⟩)⟩)))
  obtain ⟨J,ct,F,sub,fc,old⟩ := trimFirst A st.onto st.mt st.ready path X rfl
  have base : Base A a w X p F J := ⟨path,ct,sub,fc,old⟩
  obtain ⟨p₁,l₁,pairs⟩ := Base.name A base st.onto
  obtain ⟨B,bs,bz,more⟩ := Level.blockCap A ori st (Level.localCaps A st thin) cash no g
    pairs inside
  suffices sub : B ⊆ E by
    have om := Level.omitCap A ori st thin cash g base inside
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

/- The incoming vertices are the only vertices paid for individually.
   A matching of size h releases h additional vertices. -/
include ori in
omit [Fintype V] in
theorem trimRow (W N : Finset V) (v : V) (p : ℕ)
    (high : h≤Dual (out A (Incoming A W v)) N)
    (outward : Paint A (N ∪ out A W v) l)
    (blank : Paint A (Blank A W v) d) :
    ∃ E : Finset V, Skip A N E p ∧
      Paint A (N ∪ (W \ E)) (l+d+((Incoming A W v).card-p-h)) := by
  let I := Incoming A W v
  obtain ⟨E,_,ok,num⟩ := rankedSkip A I N p high
  refine ⟨E,ok,paySubset A _ _ ?_ (paintUnion A _ _
    (paintUnion A _ _ outward blank) (paySet A ori (I \ E))) (by unfold I at *;omega)⟩
  intro y hy
  rcases mem_union.mp hy with yn|ye
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ yn))
  obtain ⟨yw,off⟩ := mem_sdiff.mp ye
  by_cases edge : A v y
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yw,edge⟩)))
  by_cases back : A y v
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨yw,back⟩,off⟩)
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yw,edge,back⟩))

/- When the matching is small, delete p *outgoing* targets. -/
include ori in
omit [Fintype V] in
theorem flipRow (W N : Finset V) (v : V) (p : ℕ)
    (inward : Paint A (N ∪ Incoming A W v) l)
    (blank : Paint A (Blank A W v) d) :
    ∃ E : Finset V, Skip A N E p ∧
      Paint A (N ∪ (W \ E)) (l+d+((out A W v).card-p)) := by
  let O := out A W v
  obtain ⟨E,ei,ct⟩ := exists_subset_card_eq (min_le_left O.card p)
  have num := card_sdiff_add_card_eq_card ei
  refine ⟨E,smallSkip A (by omega),paySubset A _ _ ?_ (paintUnion A _ _
    (paintUnion A _ _ inward blank) (paySet A ori (O \ E))) (by unfold O at *;omega)⟩
  intro y hy
  rcases mem_union.mp hy with yn|ye
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ yn))
  obtain ⟨yw,off⟩ := mem_sdiff.mp ye
  by_cases edge : A v y
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨yw,edge⟩,off⟩)
  by_cases back : A y v
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yw,back⟩)))
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yw,edge,back⟩))

/-- Here d is the local bound minus one. j is a matching threshold. -/
def Fits (d t m r j : ℕ) :=
  let L := r+(t-m)-1
  let p := m-r
  j≤r ∧ (d+1)*p+max r L+d+(L-p-j)+2≤2*t+2*m ∧
    (0<j → (d+1)*p+(max r (d+1)+(j-1))+d+(max r L-p)+2≤2*t+2*m)

variable {j : ℕ}

include ori in
theorem Level.compare (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card)
    (g : BlockSet X M r) (h : BlockSet X N r) (mn : Disjoint M N)
    (fit : Fits d t X.card r j)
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
    have cost := Level.cutPrice A ori st thin cash no g (E:=∅) (smallSkip A (by simp)) col
    rw [card_sdiff_of_subset g.sub,g.size] at cost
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
    have cost := Level.cutPrice A ori st thin cash no h skip pay
    rw [card_sdiff_of_subset h.sub,h.size] at cost
    unfold L W at cost
    omega
  have off : Disjoint N (Incoming A W v) := Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp st.paid.1 (h.sub hx) (sub _ (mem_filter.mp hy).1)
  have cheap := sparseJoin A ori _ _ thin off
    (fun x hx y hy => st.back x (h.sub hx) y (sub _ (mem_filter.mp hy).1))
    (limit.trans h.size.ge) (lt_of_not_ge high)
  obtain ⟨E,skip,pay⟩ := flipRow A ori W N v (X \ N).card cheap blank
  have cost := Level.cutPrice A ori st thin cash no h skip pay
  rw [card_sdiff_of_subset h.sub,h.size] at cost
  have := strong (by omega)
  unfold L at num
  omega

include ori in
theorem Level.twoZones (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card)
    (hm : 5≤X.card) (pos : 0<r) (half : 2*r≤X.card)
    (fit : Fits d t X.card r j) : Placed A a u w := by
  obtain ⟨M,mx,cm⟩ := exists_subset_card_eq (show r≤X.card by omega)
  have := card_sdiff_add_card_eq_card mx
  obtain ⟨N,nx,cn⟩ := exists_subset_card_eq (show r≤(X \ M).card by omega)
  have mn : Disjoint M N := Finset.disjoint_right.mpr fun _ hy => (mem_sdiff.mp (nx hy)).2
  have g : BlockSet X M r := ⟨mx,cm,pos,half,hm⟩
  have h : BlockSet X N r := ⟨nx.trans sdiff_subset,cn,pos,half,hm⟩
  rcases le_total (LightZone A a w H X (X \ N) r).card (LightZone A a w H X (X \ M) r).card with sz|sz
  · exact Level.compare A ori st thin cash slack g h mn fit sz
  exact Level.compare A ori st thin cash slack h g mn.symm fit sz

/- The original schedule suffices for five colours. -/
include ori in
theorem fiveWidePlaced (hc : 1<c) (ht : 8≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (five : Five A) : Placed A a u w := by
  rw [show c+t+0+t=c+2*t by omega] at chi
  by_contra no
  obtain ⟨H,X,s,st⟩ := level A ori hc (by omega) inj onto chi no
  have := Level.lower A ori st five no
  have := st.bill
  have := st.mt
  apply no
  apply Level.twoZones A ori st (d:=4) (r:=X.card/2) (j:=0) five <;> (try simp only [Fits]) <;> (try unfold NeedRow) <;> omega
/- Six slots at the first three levels allow a simultaneous
   reservation. At large levels the original Level is recovered. -/
def StageSix (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t) (m : ℕ) :=
  ∀ (q : Fin c → V) (f : Fin l → V), Path A q → Ends A q u f →
  ∀ Z : Finset V, Z.card≤max m 6 →
  ∃ J, (univ \ J).card≤m ∧ Can A (Rest q f \ Z) (q ∘ a) (Duties w) J

theorem firstSix (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (start : ∃ q f, Path A q ∧ Ends A q u f) (no : ¬Placed A a u w) :
    ∃ m, 0<m ∧ m≤t ∧ StageSix A a u w m ∧ ¬StageSix A a u w (m-1) := by
  have base : StageSix A a u w t := by
    intro q f path ends Z lim
    exact ⟨∅,by simp,fun _ => ∅,by simp [Packed]⟩
  have existsR : ∃ n, StageSix A a u w n := ⟨t,base⟩
  let j := Nat.find existsR
  have ok : StageSix A a u w j := Nat.find_spec existsR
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
theorem stallSix (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (start : ∃ q f, Path A q ∧ Ends A q u f) (no : ¬Placed A a u w) :
    ∃ (m : ℕ) (q : Fin c → V) (f : Fin l → V) (Z : Finset V) (J : Finset (Fin t))
      (F : Fin t → Finset V), 0<m ∧ m≤t ∧ StageSix A a u w m ∧
      Path A q ∧ Ends A q u f ∧ Z.card≤max (m-1) 6 ∧ (univ \ J).card=m ∧
      Stalled A (Rest q f \ Z) (q ∘ a) w J F := by
  obtain ⟨m,pos,mt,ok,bad⟩ := firstSix A a u w start no
  unfold StageSix at bad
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
   For one leaf per site and m at least seven, this is k-m. -/
include ori in
theorem accountSix (a : Fin t → Fin c) (q : Fin c → V) (f : Fin l → V)
    (w : Fin b → Fin t) (onto : Function.Surjective w) (cost : Profile w 1 1 0)
    (Z : Finset V) (J : Finset (Fin t)) (F : Fin t → Finset V)
    (mp : 0<m) (lim : Z.card≤max (m-1) 6) (ct : (univ \ J).card=m)
    (bill : c+t+l+b+max (m-1) 6+1 ≤ n+2*m)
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

include ori in
theorem largeLevel (hc : 1<c) (ht : 17≤t) (hd : d≤6)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A d) (no : ¬Placed A a u w) :
    ∃ H X s, Level A a u w H X s ∧ 7≤X.card ∧ 2*(c+2*t)-2<c+s+d*X.card := by
  have start : ∃ q f, Path A q ∧ Ends A q u f := by
    obtain ⟨q,f,hq,hf,_⟩ := receiver A ori ∅ (nilPaint A) hc u
      (le_trans (by exact_mod_cast (show Need c 0+0 ≤ 2*(c+2*t)-2 by simp [Need];omega)) chi)
    exact ⟨q,f,hq,hf⟩
  obtain ⟨m,p,g,Z,J,F,pos,mt,ok,path,_,lim,ct,stuck⟩ :=
    stallSix A ori a u w start no
  let X := Marks p a J
  have sz : X.card=m := by
    unfold X Marks
    rw [card_image_of_injective _ (path.1.comp inj),ct]
  let s := c+t+t+max (m-1) 6+1-2*m
  have ones' : Profile w 1 1 0 := by simp [Profile,ones w onto]
  obtain ⟨H,_,pay,back⟩ := accountSix A ori a p g w onto ones' Z J F pos lim ct
    (n:=s) (by dsimp [s];omega) stuck
  change PaidOff A H X s at pay
  rw [←sz] at ok
  have bill : s+2*X.card=c+2*t+max (X.card-1) 6+1 := by unfold s;omega
  have cap : Caps A H X (d+1) := fun x hx => thin x H (Finset.disjoint_left.mp pay.1 hx)
  have ready : Deferred A a u w X.card := fun q f hq hf Y n =>
    ok q f hq hf Y (by omega)
  have cost : 2*(c+2*t)-2<c+s+d*X.card := by
    by_contra! cheap
    have fee := reuseColors A ori _ _ pay back X Subset.rfl (e:=d) cap
    obtain ⟨q,hq,avoid⟩ := freshPath A ori _ fee hc (le_trans
      (by exact_mod_cast (show c+(s+d*X.card)≤2*(c+2*t)-2 by omega)) chi)
    have region : univ.image q ⊆ Sends A H X := by
      intro y hy
      by_contra outside
      exact Finset.disjoint_left.mp avoid hy (mem_sdiff.mpr ⟨mem_univ _,outside⟩)
    have inside : univ.image q ⊆ H := region.trans (filter_subset _ _)
    have good : Safe A X (Sites a q) := by
      by_contra fail
      obtain ⟨x,y,B,bx,J',js,hx,hy,_,_,abs⟩ := ticketOfFailure A fail
      exact abs x hx y hy ((mem_filter.mp (region (onPath a q (js hy)))).2 x (bx hx))
    apply no
    by_cases low : X.card≤3
    · have early : Ready A a u w 1 0 X.card :=
        fun q f hq hf Y n => ok q f hq hf Y (by omega)
      have leaf := leafLists A ori pay back cap chi hq ∅ (by simp;omega)
      rw [union_empty] at leaf
      exact afterPath A a u w onto inj hc early H X pay.1 rfl q hq inside good leaf
    exact finish A ori onto inj hc (by omega) ready pay back cap chi hq inside good (by omega)
  have large : 7≤X.card := by
    by_contra! short
    have := Nat.mul_le_mul_right X.card hd
    omega
  exact ⟨H,X,s,⟨hc,by omega,inj,onto,chi,by omega,by omega,ready,pay,by omega,back⟩,large,cost⟩

include ori in
theorem sixPlaced (hc : 1<c) (ht : 18≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A 5) : Placed A a u w := by
  rw [show c+t+0+t=c+2*t by omega] at chi
  by_contra no
  obtain ⟨H,X,s,st,large,cost⟩ := largeLevel A ori hc (by omega) (by decide : 5≤6)
    inj onto chi thin no
  have := st.bill
  have := st.mt
  apply no
  by_cases tiny : X.card ≤ 11
  · apply Level.twoZones A ori st (r:=X.card/2) (j:=2) thin <;>
      (try simp only [Fits]) <;> (try unfold NeedRow) <;> omega
  apply Level.twoZones A ori st (r:=X.card/2) (j:=0) thin <;>
    (try simp only [Fits]) <;> (try unfold NeedRow) <;> omega
/- For seven colours any obstruction has a short initial packing. -/
include ori in
theorem sevenShort (hc : 1<c) (ht : 39≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A 6) (no : ¬Placed A a u w) :
    ∃ H X s, Level A a u w H X s ∧ t-X.card≤15 ∧
      (Even X.card → t-X.card≤11) := by
  obtain ⟨H,X,s,st,large,cost⟩ := largeLevel A ori hc (by omega) (by decide : 6≤6)
    inj onto chi thin no
  have := st.bill
  have := st.mt
  have big : 16≤X.card := by omega
  refine ⟨H,X,s,st,?_,?_⟩
  · by_contra! long
    apply no
    apply Level.twoZones A ori st (r:=X.card/2) (j:=8) thin <;>
      (try simp only [Fits]) <;> (try unfold NeedRow) <;> omega
  rintro ⟨z,eq⟩
  by_contra! long
  apply no
  apply Level.twoZones A ori st (r:=z) (j:=6) thin <;>
    (try simp only [Fits]) <;> (try unfold NeedRow) <;> omega

/- Back to the actual digraph. the parameter d is the cost minus one. -/
theorem liftCap (D : Digraph V) (T : Digraph (Fin k)) (ht : 1<t)
    (solve : ∀ (R : V → V → Prop) [DecidableRel R], (∀ x y, R x y → ¬R y x) →
      ∀ (a' : Fin t → Fin c) (u' : Fin 0 → Fin c) (w' : Fin t → Fin t),
      1<c → Function.Injective a' → Function.Surjective w' →
      ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel R).chromaticNumber →
      LocalCap R d → Placed R a' u' w')
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) (d+1)) : ContainsSubdigraph D T := by
  classical
  obtain ⟨_,_,sz,_⟩ := sizes T shape (by omega)
  obtain ⟨iso,a',u',w',inj,onto,arcs⟩ := shape
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a' (inj rfl)
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have es (x y) (edge : E.Adj x y) : D.Adj y x := sub _ _ edge
  rw [mirror D] at eq
  rw [←eq,show k=c+t+0+t by omega] at chi
  have thin : LocalCap E.Adj d := by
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
  obtain ⟨g,gi,ga⟩ := solve E.Adj asym a' u' w' (by omega) (inj rfl) onto chi thin
  exact ⟨g ∘ iso,gi.comp iso.injective,fun x y edge => es _ _ (ga _ _ (arcs _ _ edge))⟩

theorem fiveWideHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 8≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) 5) : ContainsSubdigraph D T := by
  apply liftCap D T (d:=4) (by omega : 1<t) _ shape chi small
  intro R inst asym a' u' w' hc inj onto col cap
  exact fiveWidePlaced R asym hc ht inj onto col cap

theorem needSix (D : Digraph V) (T : Digraph (Fin k)) (ht : 8≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (no : ¬ContainsSubdigraph D T) :
    ∃ x, ¬Cheap D (Remote D x) 5 := by
  by_contra! small
  exact no (fiveWideHost D T ht shape chi small)

theorem sixHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 18≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) 6) : ContainsSubdigraph D T := by
  apply liftCap D T (d:=5) (by omega : 1<t) _ shape chi small
  intro R inst asym a' u' w' hc inj onto col cap
  exact sixPlaced R asym hc ht inj onto col cap

theorem needSeven (D : Digraph V) (T : Digraph (Fin k)) (ht : 18≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (no : ¬ContainsSubdigraph D T) :
    ∃ x, ¬Cheap D (Remote D x) 6 := by
  by_contra! small
  exact no (sixHost D T ht shape chi small)

#print axioms rowHall
#print axioms tintRow
#print axioms Level.localCaps
#print axioms oneLight
#print axioms rowSupply
#print axioms sharpHall
#print axioms BlockSet.count
#print axioms Level.flexCap
#print axioms Level.blockCap
#print axioms Level.rangeCap
#print axioms Level.omitCap
#print axioms Level.missCap
#print axioms Level.moveCap
#print axioms Level.inCap
#print axioms Level.freeColour
#print axioms smallSkip
#print axioms rankedSkip
#print axioms sparseJoin
#print axioms Level.cutPrice
#print axioms trimRow
#print axioms flipRow
#print axioms Level.compare
#print axioms Level.twoZones
#print axioms fiveWidePlaced
#print axioms firstSix
#print axioms stallSix
#print axioms accountSix
#print axioms largeLevel
#print axioms sixPlaced
#print axioms sevenShort
#print axioms liftCap
#print axioms fiveWideHost
#print axioms needSix
#print axioms sixHost
#print axioms needSeven
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
