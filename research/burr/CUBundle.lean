import CTBundle
/- Burr P5, CU. Rafael Jerônimo de Lima e Silva with Codex.
   A deficit in the leaf lists yields a high-chromatic set of simultaneous misses.
   The site tests in this file only involve actual positions of a single path. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
set_option maxHeartbeats 4000000

variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {c t k n m d s r b h e : ℕ}

def Reach (H Q I : Finset V) := I.biUnion (out A (H \ Q))
def Shade (H Q I : Finset V) := (H \ Q) \ Reach A H Q I

theorem silent (H Q X I : Finset V) (inc : I ⊆ X)
    (back : ∀ x∈X,∀ y∈H,¬A y x) :
    ∀ x∈I,∀ y∈Shade A H Q I, ¬A x y ∧ ¬A y x := by
  intro x hx y hy
  obtain ⟨z,no⟩ := mem_sdiff.mp hy
  exact ⟨fun ed => no (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨z,ed⟩⟩),
    back x (inc hx) y (mem_sdiff.mp z).1⟩

variable [Fintype V]

omit [DecidableRel A] in
theorem impossible (all : Paint A univ s) (cost : s<n)
    (chi : ((n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : False := by
  have cap : Paint A (univ \ (∅ : Finset V)) (n-1) :=
    paySubset A _ _ sdiff_subset all (by omega)
  exact residualChi A ∅ (nilPaint A) (by omega : 0<n) (by simpa using chi) cap

/- The colours paid for I are available on the entire surviving region.
   The deleted vertices Q can themselves be charged by colour. -/
include ori in
theorem deficitBound (H Q X I : Finset V) (paid : PaidOff A H X s)
    (inc : I ⊆ X) (back : ∀ x∈X,∀ y∈H,¬A y x)
    (pq : Paint A Q h) (pz : Paint A (Shade A H Q I) b)
    (chi : ((n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    n + I.card ≤ s + h + (Reach A H Q I).card + max I.card b := by
  obtain ⟨_,j,lim,rest⟩ := paid
  have both := reuseMax A I _ (paySet A ori I) pz (silent A H Q X I inc back)
  have old := paintUnion A _ _ rest (paySet A ori (X \ I))
  have path := paintUnion A _ _ pq (paySet A ori (Reach A H Q I))
  have joint := paintUnion A _ _ (paintUnion A _ _ old path) both
  have eq := card_sdiff_add_card_eq_card inc
  by_contra! low
  refine impossible A (paySubset A _ _ ?_ joint le_rfl) (by omega) chi
  intro y uy
  by_cases yh : y∈H
  · by_cases yq : y∈Q
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _ yq))
    by_cases yr : y∈Reach A H Q I
    · exact mem_union_left _ (mem_union_right _ (mem_union_right _ yr))
    exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yh,yq⟩,yr⟩))
  by_cases yi : y∈I
  · exact mem_union_right _ (mem_union_left _ yi)
  apply mem_union_left
  apply mem_union_left
  by_cases yx : y∈X
  · exact mem_union_right _ (mem_sdiff.mpr ⟨yx,yi⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨uy,yh⟩,yx⟩)

/- B368 with an additional saving e in the colour cost of Q. -/
include ori in
theorem amplify (H Q X I : Finset V) (paid : PaidOff A H X (c+t+t-1))
    (inc : I ⊆ X) (xt : X.card ≤ t) (back : ∀ x∈X,∀ y∈H,¬A y x)
    (pq : Paint A Q h) (save : h+e≤c) (gap : (Reach A H Q I).card + d ≤ I.card)
    (pos : 0<d)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ¬Paint A (Shade A H Q I) (2*t+d+e-2) := by
  intro bad
  have := deficitBound A ori H Q X I paid inc back pq bad chi
  have := card_le_card inc
  omega

include ori in
theorem B368 (H Q X I : Finset V) (paid : PaidOff A H X (c+t+t-1))
    (inc : I ⊆ X) (xt : X.card ≤ t) (back : ∀ x∈X,∀ y∈H,¬A y x)
    (size : Q.card≤c) (gap : (Reach A H Q I).card + d ≤ I.card) (pos : 0<d)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ¬Paint A (Shade A H Q I) (2*t+d-2) :=
  amplify A ori H Q X I paid inc xt back (paySet A ori Q) (e:=0) size gap pos chi

/- Convert a local obstruction in Paint to an actual directed path.
   All edges of the cut are internal, so no isolated vertex can enter it. -/
include ori in
omit [DecidableRel A] in
theorem localPath (Z : Finset V) (hc : 1<c) (cost : ¬Paint A Z (c-1)) :
    ∃ q : Fin c → V, Path A q ∧ univ.image q ⊆ Z := by
  let E := univ \ Z
  have high : ((c-1+1 : ℕ) : ℕ∞) ≤ (fromRel (Cut A E)).chromaticNumber := by
    by_contra! low
    rw [ENat.natCast_add,Nat.cast_one,ENat.lt_add_one_iff (by simp)] at low
    obtain ⟨g⟩ := chromaticNumber_le_iff_colorable.mp low
    apply cost
    refine ⟨fun y => (g y).val,fun y _ => (g y).isLt,?_⟩
    intro y hy z hz ed eq
    apply g.valid _ (Fin.ext eq)
    rw [fromRel_adj]
    exact ⟨by rintro rfl;exact ori _ _ ed ed,
      .inl ⟨ed,fun h' => (mem_sdiff.mp h').2 hy,fun h' => (mem_sdiff.mp h').2 hz⟩⟩
  obtain ⟨q,qi,qp,_⟩ := Eight.Nine.longPath (Cut A E)
    (fun _ _ a b' => ori _ _ a.1 b'.1) (c:=c) (by omega) (by omega) high
  obtain ⟨path,off⟩ := cutPath A E q hc ⟨qi,qp⟩
  refine ⟨q,path,?_⟩
  intro y hy
  by_contra miss
  exact Finset.disjoint_left.mp off hy (mem_sdiff.mpr ⟨mem_univ _,miss⟩)

include ori in
omit [DecidableRel A] in
theorem avoiding (Z F : Finset V) (hc : 1<c) (pay : Paint A F h)
    (room : c+h≤n) (high : ¬Paint A Z (n-1)) :
    ∃ q : Fin c → V, Path A q ∧ univ.image q ⊆ Z \ F := by
  apply localPath A ori _ hc
  intro low
  apply high
  refine paySubset A _ _ ?_ (paintUnion A _ _ low pay) (by omega)
  intro y hy
  by_cases inside : y∈F
  · exact mem_union_right _ inside
  exact mem_union_left _ (mem_sdiff.mpr ⟨hy,inside⟩)

include ori in
theorem rebuildShade (H Q X I F : Finset V) (paid : PaidOff A H X (c+t+t-1))
    (inc : I ⊆ X) (xt : X.card ≤ t) (back : ∀ x∈X,∀ y∈H,¬A y x)
    (pq : Paint A Q h) (save : h+e≤c) (gap : (Reach A H Q I).card+d ≤ I.card)
    (pos : 0<d) (pf : Paint A F s) (room : n+s≤2*t+d+e-1) (hn : 1<n)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ q : Fin n → V, Path A q ∧ univ.image q ⊆ Shade A H Q I \ F ∧
      ∀ x∈I, ∀ j, ¬A x (q j) ∧ ¬A (q j) x := by
  have high := amplify A ori H Q X I paid inc xt back pq save gap pos chi
  obtain ⟨q,path,inside⟩ := avoiding A ori _ F hn pf room high
  exact ⟨q,path,inside,fun x hx j => silent A H Q X I inc back x hx _
    (mem_sdiff.mp (inside (mem_image_of_mem q (mem_univ j)))).1⟩

include ori in
theorem wholeShade (H Q X I : Finset V) (paid : PaidOff A H X (c+t+t-1))
    (inc : I ⊆ X) (xt : X.card ≤ t) (back : ∀ x∈X,∀ y∈H,¬A y x)
    (pq : Paint A Q h) (save : h≤c) (gap : (Reach A H Q I).card+d ≤ I.card)
    (pos : 0<d) (hc : 1<c) (room : h<2*t+d)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ q : Fin c → V, Path A q ∧ univ.image q ⊆ Shade A H Q I := by
  have high := amplify A ori H Q X I paid inc xt back pq (e:=c-h) (by omega) gap pos chi
  apply localPath A ori _ hc
  exact fun l => high (paySubset A _ _ Subset.rfl l (by omega))

include ori in
omit [DecidableRel A] in
theorem regionCost (H X : Finset V) (paid : PaidOff A H X (c+t+t-1))
    (hc : 1<c)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ¬ Paint A H (c+2*t-2) := by
  obtain ⟨_,j,cap,old⟩ := paid
  have fee := afterCost A ori (univ \ H) X old (n:=c+t+t-1) (by omega)
  intro low
  refine impossible A (paySubset A _ _ ?_ (paintUnion A _ _ fee low) le_rfl) (by omega) chi
  intro y hy
  by_cases yes : y∈H
  · exact mem_union_right _ yes
  exact mem_union_left _ (mem_sdiff.mpr ⟨hy,yes⟩)

/- A colourable set F of protected vertices may include old path
   vertices and previously selected leaves. Every new vertex is silent. -/
include ori in
theorem rebuildMixed (H Q X I F : Finset V) (paid : PaidOff A H X (c+t+t-1))
    (inc : I ⊆ X) (back : ∀ x∈X,∀ y∈H,¬A y x)
    (hc : 1<c) (pf : Paint A F h) (room : h+(Reach A H Q I \ F).card < 2*t)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ q : Fin c → V, Path A q ∧ univ.image q ⊆ H \ F ∧
      ∀ j, q j∉Q → q j∈Shade A H Q I ∧ ∀ x∈I, ¬A x (q j) ∧ ¬A (q j) x := by
  have high := regionCost A ori H X paid hc chi
  have fee := paintUnion A _ _ pf (paySet A ori (Reach A H Q I \ F))
  obtain ⟨q,path,inside⟩ := avoiding A ori H _ hc fee
    (n:=c+2*t-1) (by omega) high
  have row (j) := mem_sdiff.mp (inside (mem_image_of_mem q (mem_univ j)))
  have clear (j) : q j∉F := fun h' => (row j).2 (mem_union_left _ h')
  refine ⟨q,path,image_subset_iff.mpr (fun j _ => mem_sdiff.mpr ⟨(row j).1,clear j⟩),?_⟩
  intro j hj
  have z : q j∈Shade A H Q I := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(row j).1,hj⟩,
    fun h' => (row j).2 (mem_union_right _ (mem_sdiff.mpr ⟨h',clear j⟩))⟩
  exact ⟨z,fun x hx => silent A H Q X I inc back x hx _ z⟩

/- Only t actual targets participate. Vertices used as ordinary path
   positions remain forbidden for leaves but impose no Hall condition. -/
def Sites (a : Fin t → Fin c) (q : Fin c → V) := univ.image (q ∘ a)

omit [DecidableRel A] [Fintype V] in
theorem onPath (a : Fin t → Fin c) (q : Fin c → V) :
    Sites a q ⊆ univ.image q := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact mem_image_of_mem q (mem_univ _)

omit [Fintype V] [DecidableRel A] in
theorem siteCount (a : Fin t → Fin c) (q : Fin c → V)
    (inj : Function.Injective a) (path : Path A q) : (Sites a q).card=t := by
  unfold Sites
  rw [card_image_of_injective _ (path.1.comp inj)]
  simp

theorem atSites (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (onto : Function.Surjective w) (inj : Function.Injective a) (hc : 1<c)
    (ready : Ready A a u w 1 0 m) (P : Finset V) (f : V → V)
    (valid : Fleet A P f) (ct : P.card=m) (q : Fin c → V) (path : Path A q)
    (clear : Disjoint (Support P f) (univ.image q))
    (good : Safe A P (Sites a q)) : Placed A a u w := by
  let g : Fin 0 → V := Fin.elim0
  have ends : Ends A q u g := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have sub : Support P f ⊆ Rest q g := by
    intro y hy
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hit
    rcases mem_union.mp hit with e'|e'
    · exact Finset.disjoint_left.mp clear hy e'
    obtain ⟨i,_,_⟩ := mem_image.mp e'
    exact Fin.elim0 i
  obtain ⟨J,small,old⟩ := ready q g path ends (Support P f)
    (by rw [supported A _ _ valid,ct];omega)
  have add := route A P _ f valid good (q ∘ a) (path.1.comp inj)
    (fun i => mem_image_of_mem _ (mem_univ i)) (univ \ J)
    (by omega) (q ⟨0,by omega⟩)
  rw [←show Duties w = (fun _ => 1) from ones w onto] at add
  exact realize A q path a u w g ends (combine A _ _ _ _ _ J (univ \ J) old add
    sdiff_subset sub sdiff_disjoint (by ext;simp))

theorem afterPath (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (onto : Function.Surjective w) (inj : Function.Injective a) (hc : 1<c)
    (ready : Ready A a u w 1 0 m) (H X : Finset V) (hx : Disjoint X H)
    (ct : X.card=m) (q : Fin c → V) (path : Path A q) (inside : univ.image q ⊆ H)
    (good : Safe A X (Sites a q)) (leaves : HallOn (out A (H \ univ.image q)) X) :
    Placed A a u w := by
  obtain ⟨f,fi,ed⟩ := assign _ _ leaves (q ⟨0,by omega⟩)
  have mem (x) (h : x∈X) := mem_sdiff.mp (mem_filter.mp (ed x h)).1
  have valid : Fleet A X f := by
    refine ⟨fi,Finset.disjoint_left.mpr ?_,fun x h => (mem_filter.mp (ed x h)).2⟩
    intro y hy hit
    obtain ⟨x,h,rfl⟩ := mem_image.mp hit
    exact Finset.disjoint_left.mp hx hy (mem x h).1
  refine atSites A a u w onto inj hc ready X f valid ct q path (Finset.disjoint_left.mpr ?_) good
  intro y hy hit
  rcases mem_union.mp hy with h|h
  · exact Finset.disjoint_left.mp hx h (inside hit)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact (mem x hx).2 hit

/- A row set can miss at most m minus its size among the marked vertices. -/
omit [Fintype V] in
theorem profile (X S : Finset V) :
    Safe A X S ↔ ∀ B ⊆ X,B.Nonempty → (S \ B.biUnion (out A S)).card + B.card ≤ X.card := by
  constructor
  · intro good B bx ne
    let K := S \ B.biUnion (out A S)
    have off (x) (hx : x∈B) (y) (hy : y∈K) : ¬ A x y :=
      fun ed => (mem_sdiff.mp hy).2 (mem_biUnion.mpr
        ⟨x,hx,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,ed⟩⟩)
    have bound : K.card ≤ X.card := by
      by_contra! more
      obtain ⟨J,sub,eq⟩ := exists_subset_card_eq more.le
      have := good B bx J (sub.trans sdiff_subset) eq.le (fun x hx y hy => off x hx y (sub hy))
      have := card_pos.mpr ne
      omega
    exact (Nat.add_comm _ _).trans_le (good B bx K sdiff_subset bound off)
  intro bound B bx J js size off
  by_cases ne : B.Nonempty
  · have inc : J ⊆ S \ B.biUnion (out A S) := by
      intro y hy
      refine mem_sdiff.mpr ⟨js hy,?_⟩
      intro h
      obtain ⟨x,hx,ed⟩ := mem_biUnion.mp h
      exact off x hx y hy (mem_filter.mp ed).2
    have := bound _ bx ne
    have := card_le_card inc
    omega
  simpa [not_nonempty_iff_eq_empty.mp ne] using size

omit [Fintype V] in
theorem siteHall (X S : Finset V) (good : Safe A X S) (room : X.card ≤ S.card) :
    HallOn (out A S) X := by
  intro B bx
  by_cases ne : B.Nonempty
  · have lim := (profile A X S).mp good B bx ne
    have sub : B.biUnion (out A S) ⊆ S := by
      intro y hy
      obtain ⟨_,_,ed⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp ed).1
    have := card_sdiff_add_card_eq_card sub
    omega
  simp [not_nonempty_iff_eq_empty.mp ne]

omit [Fintype V] in
theorem precise (H Q X S I : Finset V) (good : Safe A X S) (sh : S ⊆ H)
    (inc : I ⊆ X) (gap : (Reach A H Q I).card+d ≤ I.card) (pos : 0<d) :
    S.card + d ≤ X.card + ((S ∩ Q) ∩ I.biUnion (out A S)).card := by
  have ne : I.Nonempty := card_pos.mp (by omega)
  have lim := (profile A X S).mp good I inc ne
  let L := I.biUnion (out A S)
  have sub : L ⊆ S := by
    intro y hy
    obtain ⟨_,_,ed⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp ed).1
  have cover : L ⊆ Reach A H Q I ∪ ((S ∩ Q) ∩ L) := by
    intro y hy
    by_cases yy : y∈Q
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨sub hy,yy⟩,hy⟩)
    obtain ⟨x,hx,ed⟩ := mem_biUnion.mp hy
    exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨sh (mem_filter.mp ed).1,yy⟩,(mem_filter.mp ed).2⟩⟩)
  have := (card_le_card cover).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card sub
  unfold L at *
  omega

/- Maximum deficiency and minimum use of old path vertices. -/
omit [Fintype V] in
theorem worst (H Q X : Finset V) (bad : ¬HallOn (out A (H \ Q)) X) :
    ∃ I ⊆ X, ∃ d : ℕ, 0<d ∧ (Reach A H Q I).card+d=I.card ∧
      (∀ B ⊆ X, B.card ≤ (Reach A H Q B).card+d) ∧
      Dual (out A (H \ Q)) X + d = X.card := by
  let R := out A (H \ Q)
  have v := min'_mem (X.powerset.image (fun I => (X \ I).card+(I.biUnion R).card))
    (by exact ⟨_,mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),rfl⟩⟩)
  obtain ⟨I,im,eq⟩ := mem_image.mp v
  have ix := mem_powerset.mp im
  have ct := card_sdiff_add_card_eq_card ix
  change (X \ I).card+(I.biUnion R).card = Dual R X at eq
  have loss (B) (bx : B ⊆ X) : B.card+(I.biUnion R).card ≤ (B.biUnion R).card+I.card := by
    have := dualBound R X B bx
    have := card_sdiff_add_card_eq_card bx
    omega
  have strict : (I.biUnion R).card < I.card := by
    by_contra! ge
    apply bad
    intro B bx
    change B.card ≤ (B.biUnion R).card
    have := loss B bx
    omega
  refine ⟨I,ix,I.card-(I.biUnion R).card,by omega,?_,?_,?_⟩
  · exact Nat.add_sub_of_le strict.le
  · intro B bx
    change B.card ≤ (B.biUnion R).card + _
    have := loss B bx
    omega
  change Dual R X + _ = _
  omega

omit [Fintype V] in
theorem cheapest (H Q X I : Finset V) (ix : I ⊆ X)
    (gap : (Reach A H Q I).card+d=I.card) (v : V)
    (rank : Dual (out A (H \ Q)) X+d=X.card) :
    ∃ P ⊆ X, ∃ f : V → V, Set.InjOn f ↑P ∧
      (∀ x∈P, f x∈H \ Q ∧ A x (f x)) ∧
      P.card+d=X.card ∧ Reach A H Q I ⊆ P.image f := by
  let R := out A (H \ Q)
  obtain ⟨P,px,_,hp,eq⟩ := fullRank R X ∅ (empty_subset _)
    (by intro B sub; simp [subset_empty.mp sub])
  obtain ⟨f,fi,mem⟩ := assign R P hp v
  have ct : P.card+d=X.card := by rw [eq];exact rank
  have inc : (P ∩ I).image f ⊆ Reach A H Q I := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).2,mem _ (mem_inter.mp hx).1⟩
  have card := card_image_of_injOn (s:=P ∩ I) (fi.mono
    (show (↑(P ∩ I) : Set V) ⊆ ↑P from inter_subset_left))
  have := card_union_add_card_inter P I
  have := card_le_card (union_subset px ix)
  have same := eq_of_subset_of_card_le inc (by omega)
  exact ⟨P,px,f,fi,fun x hx => mem_filter.mp (mem x hx),ct,
    same ▸ image_mono f inter_subset_left⟩

omit [Fintype V] in
theorem completeAtSites (H Q S X I : Finset V) (sh : S ⊆ Q) (qh : Q ⊆ H)
    (free : Disjoint X H) (good : Safe A X S) (room : X.card≤S.card)
    (ix : I ⊆ X) (gap : (Reach A H Q I).card+d=I.card)
    (rank : Dual (out A (H \ Q)) X+d=X.card) (v : V) :
    ∃ g : V → V, Fleet A X g ∧ X.image g ⊆ H ∧ Reach A H Q I ⊆ X.image g ∧
      X.image g ∩ Q ⊆ S ∧ (X.image g ∩ Q).card=d := by
  obtain ⟨P,px,f,fi,mem,ct,inc⟩ := cheapest A H Q X I ix gap v rank
  obtain ⟨z,zi,hz⟩ := assign _ _ (siteHall A X S good room) v
  have zs (x) (hx : x∈X) := mem_filter.mp (hz x hx)
  let g := fun x => if x∈P then f x else z x
  have into (x) (hx : x∈X) : g x∈H ∧ A x (g x) := by
    by_cases h' : x∈P
    · simp only [g,if_pos h']
      exact ⟨(mem_sdiff.mp (mem x h').1).1,(mem x h').2⟩
    simp only [g,if_neg h']
    exact ⟨qh (sh (zs x hx).1),(zs x hx).2⟩
  have imageH : X.image g ⊆ H := image_subset_iff.mpr (fun x h' => (into x h').1)
  have off (x) (hx : x∈P) : f x∉Q := (mem_sdiff.mp (mem x hx).1).2
  have split : X.image g ∩ Q = (X \ P).image z := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,b⟩ := mem_inter.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      by_cases h' : x∈P
      · simp only [g,if_pos h'] at b
        exact (off x h' b).elim
      exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,h'⟩,by simp [g,h']⟩
    intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h',b⟩ := mem_sdiff.mp hx
    exact mem_inter.mpr ⟨mem_image.mpr ⟨x,h',by simp [g,b]⟩,sh (zs x h').1⟩
  refine ⟨g,⟨?_,Disjoint.mono_right imageH free,fun x hx => (into x hx).2⟩,imageH,?_,?_,?_⟩
  · intro x hx y hy e
    by_cases xp : x∈P <;> by_cases yp : y∈P <;> simp only [g,xp,yp,↓reduceIte] at e
    · exact fi xp yp e
    · exact (off x xp (e.symm ▸ sh (zs _ hy).1)).elim
    · exact (off y yp (e ▸ sh (zs _ hx).1)).elim
    exact zi hx hy e
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (inc hy)
    exact mem_image.mpr ⟨x,px hx,by simp [g,hx]⟩
  · rw [split]
    exact image_subset_iff.mpr (fun x hx => (zs x (mem_sdiff.mp hx).1).1)
  rw [split,card_image_of_injOn (zi.mono (show (↑(X \ P):Set V) ⊆ ↑X from sdiff_subset))]
  have := card_sdiff_add_card_eq_card px
  omega

/- Every safe receiver must have enough actual targets in the first path,
   reached by the very same deficient rows. -/
omit [Fintype V] in
theorem twoPaths (a : Fin t → Fin c) (inj : Function.Injective a)
    (H X I : Finset V) (q r' : Fin c → V) (path : Path A r')
    (inside : univ.image r' ⊆ H) (safe : Safe A X (Sites a r'))
    (ix : I ⊆ X) (gap : (Reach A H (univ.image q) I).card+d ≤ I.card) (pos : 0<d) :
    t+d ≤ X.card + ((Sites a r' ∩ univ.image q) ∩ I.biUnion (out A (Sites a r'))).card := by
  have step := precise A H (univ.image q) X (Sites a r') I safe
    ((onPath a r').trans inside) ix gap pos
  rwa [siteCount A a r' inj path] at step

omit [Fintype V] [DecidableRel A] [DecidableEq V] in
theorem blocked (X S : Finset V) (bad : ¬Safe A X S) :
    ∃ B ⊆ X, ∃ J ⊆ S, B.Nonempty ∧ J.Nonempty ∧ J.card≤X.card ∧
      X.card < B.card+J.card ∧ ∀ x∈B,∀ y∈J,¬A x y := by
  unfold Safe at bad
  push Not at bad
  obtain ⟨B,bx,J,js,cap,none,lim⟩ := bad
  have := card_le_card bx
  exact ⟨B,bx,J,js,card_pos.mp (by omega),card_pos.mp (by omega),cap,lim,none⟩

/- No copy implies a transversal of the paths passing the actual-site test. -/
theorem hitAll (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (onto : Function.Surjective w) (inj : Function.Injective a) (hc : 1<c)
    (ready : Ready A a u w 1 0 m) (no : ¬ Placed A a u w)
    (H X : Finset V) (ct : X.card=m) (xh : Disjoint X H)
    (g : V → V) (ok : Fleet A X g) :
    ∀ r' : Fin c → V, Path A r' → univ.image r' ⊆ H \ X.image g →
      ¬Safe A X (Sites a r') := by
  intro r' path inside good
  apply no
  apply atSites A a u w onto inj hc ready X g ok ct r' path _ good
  apply Finset.disjoint_left.mpr
  intro y hy hr
  obtain ⟨yh,off⟩ := mem_sdiff.mp (inside hr)
  exact off ((mem_union.mp hy).resolve_left (fun yx => Finset.disjoint_left.mp xh yx yh))

/- With an old locally safe set, every obstruction on the replacement
   contains a vertex outside the old set of marked positions. We can prescribe any extra
   forbidden set F whose colour cost still fits. -/
def Witness (a : Fin t → Fin c) (H X Q L : Finset V) (v : V) :=
  ∃ r' : Fin c → V, Path A r' ∧ univ.image r' ⊆ H \ L ∧
    ∃ B ⊆ X, ∃ J ⊆ Sites a r', v∈J ∧ v∉Q ∧ J.card≤X.card ∧
      X.card < B.card+J.card ∧ ∀ x∈B,∀ y∈J,¬A x y ∧ ¬A y x

noncomputable def New (a : Fin t → Fin c) (H X Q L : Finset V) :=
  (H \ (Q ∪ L)).filter (Witness A a H X Q L)

include ori in
omit [DecidableRel A] in
theorem forceNew (a : Fin t → Fin c) (H X Q L : Finset V)
    (hc : 1<c) (high : ¬Paint A H (c+2*t-2))
    (back : ∀ x∈X,∀ y∈H,¬A y x)
    (old : Safe A X Q) (cost : Paint A L h) (room : h<2*t)
    (loss : ∀ r' : Fin c → V, Path A r' → univ.image r' ⊆ H \ L → ¬Safe A X (Sites a r')) :
    ¬Paint A (New A a H X Q L) (2*t-1-h) := by
  intro cheap
  have joint := paintUnion A _ _ cost cheap
  obtain ⟨p,path,sub⟩ := avoiding A ori H _ hc joint (n:=c+2*t-1) (by omega) high
  have inc : univ.image p ⊆ H \ L := sub.trans (sdiff_subset_sdiff Subset.rfl subset_union_left)
  obtain ⟨B,bx,J,js,_,_,cap,lim,none⟩ := blocked A _ _ (loss p path inc)
  have out : ¬J ⊆ Q := fun jq => lim.not_ge (old B bx J jq cap none)
  obtain ⟨v,hv,off⟩ := Finset.not_subset.mp out
  have vp := onPath a p (js hv)
  obtain ⟨vh,vl⟩ := mem_sdiff.mp (inc vp)
  have proof : Witness A a H X Q L v := ⟨p,path,inc,B,bx,J,js,hv,off,cap,lim,
    fun x hx y hy => ⟨none _ hx _ hy,back x (bx hx) y
      (mem_sdiff.mp (inc (onPath a p (js hy)))).1⟩⟩
  exact (mem_sdiff.mp (sub vp)).2 (mem_union_right _ (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨vh,fun h' => vl ((mem_union.mp h').resolve_left off)⟩,proof⟩))

theorem peak (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (onto : Function.Surjective w) (inj : Function.Injective a) (hc : 1<c)
    (ready : Ready A a u w 1 0 m) (no : ¬Placed A a u w)
    (H X : Finset V) (ct : X.card=m) (hx : Disjoint X H) (mt : m≤t)
    (q : Fin c → V) (path : Path A q) (inside : univ.image q ⊆ H)
    (good : Safe A X (Sites a q)) :
    ∃ I ⊆ X, ∃ d : ℕ, 0<d ∧ (Reach A H (univ.image q) I).card+d=I.card ∧
    (∀ B ⊆ X, B.card ≤ (Reach A H (univ.image q) B).card+d) ∧
    ∃ L ⊆ H, L.card=m ∧ Reach A H (univ.image q) I ⊆ L ∧
      L ∩ univ.image q ⊆ Sites a q ∧ (L ∩ univ.image q).card=d ∧
      ∀ p : Fin c → V, Path A p → univ.image p ⊆ H \ L → ¬Safe A X (Sites a p) := by
  have bad : ¬HallOn (out A (H \ univ.image q)) X :=
    fun yes => no (afterPath A a u w onto inj hc ready H X hx ct q path inside good yes)
  obtain ⟨I,ix,d,pos,gap,most,rank⟩ := worst A H _ X bad
  have room : X.card ≤ (Sites a q).card := by rw [ct,siteCount A _ _ inj path];exact mt
  obtain ⟨g,ok,sub,cover,sites,use⟩ := completeAtSites A H _ _ X I
    (onPath a q) inside hx good room ix gap rank (q ⟨0,by omega⟩)
  exact ⟨I,ix,d,pos,gap,most,X.image g,sub,(card_image_of_injOn ok.1).trans ct,cover,
    sites,use,hitAll A a u w onto inj hc ready no H X ct hx g ok⟩

/- Separate a change of role on the old path from a genuinely fresh vertex.
   Subtract only the colour cost of the unmarked part of q. -/
omit [Fintype V] in
theorem freshMarks (a : Fin t → Fin c) (q : Fin c → V) (H X I L : Finset V)
    (inc : Reach A H (univ.image q) I ⊆ L)
    (fee : Paint A (univ.image q \ Sites a q) h)
    (rich : ¬Paint A (New A a H X (Sites a q) L) (h+s)) :
    ¬Paint A (New A a H X (Sites a q) L ∩ Shade A H (univ.image q) I) s := by
  intro low
  apply rich
  refine paySubset A _ _ ?_ (paintUnion A _ _ fee low) le_rfl
  intro y hy
  obtain ⟨yh,off⟩ := mem_sdiff.mp (mem_filter.mp hy).1
  by_cases old : y∈univ.image q
  · exact mem_union_left _ (mem_sdiff.mpr ⟨old,fun a' => off (mem_union_left _ a')⟩)
  exact mem_union_right _ (mem_inter.mpr ⟨hy,mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨yh,old⟩,fun h' => off (mem_union_right _ (inc h'))⟩⟩)

include ori in
theorem repeatAt (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (onto : Function.Surjective w) (inj : Function.Injective a) (hc : 1<c)
    (ready : Ready A a u w 1 0 m) (no : ¬Placed A a u w)
    (H X : Finset V) (ct : X.card=m) (mt : m≤t)
    (paid : PaidOff A H X (c+t+t-1)) (back : ∀ x∈X,∀ y∈H,¬A y x)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (q : Fin c → V) (path : Path A q) (inside : univ.image q ⊆ H)
    (good : Safe A X (Sites a q)) :
    ∃ I ⊆ X, ∃ d : ℕ, 0<d ∧ (Reach A H (univ.image q) I).card+d=I.card ∧
      (∀ B ⊆ X, B.card ≤ (Reach A H (univ.image q) B).card+d) ∧
      ¬Paint A (Shade A H (univ.image q) I) (2*t+d-2) ∧
      ∃ L ⊆ H, L.card=m ∧ Reach A H (univ.image q) I ⊆ L ∧
        L ∩ univ.image q ⊆ Sites a q ∧ (L ∩ univ.image q).card=d ∧
        (¬Paint A (New A a H X (Sites a q) L) (2*t-1-m)) ∧
        ∀ F, Paint A F (2*t-1-m) →
          ∃ r' : Fin c → V, Path A r' ∧ univ.image r' ⊆ H \ (L ∪ F) ∧
            (¬Safe A X (Sites a r')) ∧
            ∀ j,r' j∉univ.image q → r' j∈Shade A H (univ.image q) I := by
  obtain ⟨I,ix,d,pos,gap,most,L,sub,num,cover,sites,use,hit⟩ :=
    peak A a u w onto inj hc ready no H X ct paid.1 mt q path inside good
  have qt : (univ.image q).card ≤ c := card_image_le.trans (by simp)
  have rich := B368 A ori H _ X I paid ix (by omega) back qt gap.le pos chi
  have high := regionCost A ori H X paid hc chi
  have it := card_le_card ix
  have new := forceNew A ori a H X (Sites a q) L hc high back good (paySet A ori L)
    (by omega) hit
  rw [num] at new
  refine ⟨I,ix,d,pos,gap,most,rich,L,sub,num,cover,sites,use,new,?_⟩
  intro F fee
  have cost := paintUnion A _ _ (paySet A ori L) fee
  obtain ⟨r',pr,isin⟩ := avoiding A ori H _ hc cost (n:=c+2*t-1) (by omega) high
  refine ⟨r',pr,isin,hit r' pr (isin.trans (sdiff_subset_sdiff Subset.rfl subset_union_left)),?_⟩
  intro j off
  obtain ⟨yh,miss⟩ := mem_sdiff.mp (isin (mem_image_of_mem r' (mem_univ j)))
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yh,off⟩,fun z => miss (mem_union_left _ (cover z))⟩

/- A dichotomy with no local host hypothesis. Either all paths already
   have a rectangle on actual sites, or the leaf deficit amplifies. -/
include ori in
theorem dichotomy (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (onto : Function.Surjective w) (inj : Function.Injective a) (hc : 1<c) (ht : 1<t)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (no : ¬Placed A a u w) :
    ∃ H X : Finset V, 0<X.card ∧ X.card≤t ∧ Ready A a u w 1 0 X.card ∧
      PaidOff A H X (c+t+t-1) ∧ (∀ x∈X,∀ y∈H,¬A y x) ∧
      (¬Paint A H (c+2*t-2)) ∧
      ((¬Paint A (New A a H X ∅ ∅) (2*t-1)) ∧
       (∀ q : Fin c → V, Path A q → univ.image q ⊆ H → ¬Safe A X (Sites a q)) ∨
       ∃ q : Fin c → V, Path A q ∧ univ.image q ⊆ H ∧ Safe A X (Sites a q) ∧
       ∃ I ⊆ X, ∃ d : ℕ, 0<d ∧ (Reach A H (univ.image q) I).card+d=I.card ∧
         ¬Paint A (Shade A H (univ.image q) I) (2*t+d-2) ∧
         ∃ L ⊆ H, L.card=X.card ∧ (L ∩ univ.image q).card=d ∧
          ¬Paint A (New A a H X (Sites a q) L) (2*t-1-X.card)) := by
  obtain ⟨m,p,J,H,mp,mt,ct,_,_,back,paid,ready,_⟩ :=
    universalLock A ori a u w hc ht onto inj chi no
  let X := Marks p a J
  change X.card=m at ct
  have high := regionCost A ori H X paid hc chi
  refine ⟨H,X,by omega,by omega,by rw [ct];exact ready,paid,back,high,?_⟩
  by_cases yes : ∃ q : Fin c → V, Path A q ∧ univ.image q ⊆ H ∧ Safe A X (Sites a q)
  · obtain ⟨q,path,inside,good⟩ := yes
    obtain ⟨I,ix,d,pos,gap,_,rich,L,lh,lc,_,_,use,new,_⟩ :=
      repeatAt A ori a u w onto inj hc ready no H X ct mt paid back chi q path inside good
    right
    exact ⟨q,path,inside,good,I,ix,d,pos,gap,rich,L,lh,lc.trans ct.symm,use,by rwa [ct]⟩
  push Not at yes
  refine Or.inl ⟨?_,yes⟩
  have trivial : Safe A X ∅ := by
    intro B bx J' js _ _
    rw [subset_empty.mp js,card_empty,Nat.add_zero]
    exact card_le_card bx
  exact forceNew A ori a H X ∅ ∅ hc high back trivial (nilPaint A) (by omega)
    (fun q pq sub => yes q pq (sub.trans sdiff_subset))

/- Application: three-colourable non-neighbourhoods. An active vertex
   is a prescribed target on a path served by all marks except x. -/
def Active (a : Fin t → Fin c) (H X : Finset V) (x y : V) :=
  ∃ q : Fin c → V, Path A q ∧ univ.image q ⊆ Sends A H (X.erase x) ∧ y∈Sites a q

noncomputable def Zone (a : Fin t → Fin c) (H X : Finset V) (x : V) :=
  H.filter (Active A a H X x)

def Outer (H X : Finset V) := (univ \ H) \ X

def Sparse := ∀ (x : V) (K : Finset V), x∉K → Paint A (Blank A K x) 3

structure State (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (H X : Finset V) : Prop where
  hc : 1<c
  ht : 1<t
  inj : Function.Injective a
  onto : Function.Surjective w
  chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber
  no : ¬Placed A a u w
  xt : X.card≤t
  ready : Ready A a u w 1 0 X.card
  paid : PaidOff A H X (c+t+t-1)
  back : ∀ x∈X,∀ y∈H,¬A y x
  sparse : Sparse A

variable {a : Fin t → Fin c} {u : Fin 0 → Fin c} {w : Fin t → Fin t}
  {H X : Finset V}

theorem State.localThree (st : State A a u w H X) (x : V) (hx : x∈X) :
    Paint A (Blank A H x) 3 :=
  st.sparse x H (Finset.disjoint_left.mp st.paid.1 hx)

include ori in
theorem State.enough (st : State A a u w H X) (q : Fin c → V)
    (path : Path A q) (Y F : Finset V) (yx : Y ⊆ X) (fy : F.card ≤ 1)
    (extra : 2<t ∨ ∀ y∈Y, ∀ z∈F, ¬A y z) :
    HallOn (out A (H \ (univ.image q ∪ F))) Y := by
  intro I iy
  by_cases ne : I.Nonempty
  · obtain ⟨x,hx⟩ := ne
    have ix := iy.trans yx
    have ht := st.ht
    have z := (silent A H (univ.image q ∪ F) X I ix st.back)
    have low : Paint A (Shade A H (univ.image q ∪ F) I) 3 :=
      paySubset A _ _ (fun y hy => mem_filter.mpr
        ⟨(mem_sdiff.mp (mem_sdiff.mp hy).1).1,z _ hx _ hy⟩)
        (State.localThree A st x (ix hx)) le_rfl
    have size := card_union_le (univ.image q) F
    have cs : (univ.image q).card = c := by rw [card_image_of_injective _ path.1]; simp
    have cap := (card_le_card ix).trans st.xt
    change I.card ≤ (Reach A H (univ.image q ∪ F) I).card
    rcases extra with ht'|off
    · have lim := deficitBound A ori H (univ.image q ∪ F) X I st.paid ix st.back
        (paySet A ori _) low st.chi
      omega
    have eq : Reach A H (univ.image q ∪ F) I = Reach A H (univ.image q) I := by
      apply biUnion_congr rfl
      intro v hv
      ext y
      simp only [out,mem_filter,mem_sdiff,mem_union]
      have := off v (iy hv) y
      tauto
    rw [eq]
    have z' := silent A H (univ.image q) X I ix st.back
    have low' : Paint A (Shade A H (univ.image q) I) 3 :=
      paySubset A _ _ (fun y hy => mem_filter.mpr
        ⟨(mem_sdiff.mp (mem_sdiff.mp hy).1).1,z' _ hx _ hy⟩)
        (State.localThree A st x (ix hx)) le_rfl
    have lim := deficitBound A ori H (univ.image q) X I st.paid ix st.back
      (paySet A ori _) low' st.chi
    omega
  simp [not_nonempty_iff_eq_empty.mp ne]

include ori in
theorem State.noSafe (st : State A a u w H X) (q : Fin c → V)
    (path : Path A q) (inside : univ.image q ⊆ H) : ¬ Safe A X (Sites a q) := by
  have leaf := State.enough A ori st q path X ∅ Subset.rfl (by simp) (Or.inr (by simp))
  rw [union_empty] at leaf
  exact fun ok => st.no (afterPath A a u w st.onto st.inj st.hc st.ready H X
    st.paid.1 rfl q path inside ok leaf)

include ori in
theorem State.noCommon (st : State A a u w H X) :
    ¬Paint A (univ \ Sends A H X) (c+4*t-2) := by
  intro cheap
  have ht := st.ht
  obtain ⟨q,path,off⟩ := freshPath A ori _ cheap st.hc
    (le_trans (by exact_mod_cast (show c+(c+4*t-2)≤2*(c+t+0+t)-2 by omega)) st.chi)
  have use (y) (hy : y∈univ.image q) : y∈Sends A H X :=
    Classical.byContradiction fun bad => Finset.disjoint_left.mp off hy
      (mem_sdiff.mpr ⟨mem_univ _,bad⟩)
  apply State.noSafe A ori st q path (fun y hy => (mem_filter.mp (use y hy)).1)
  by_contra bad
  obtain ⟨B,bx,J,js,⟨x,hx⟩,⟨y,hy⟩,_,_,none⟩ := blocked A _ _ bad
  exact none x hx y hy ((mem_filter.mp (use y (onPath a q (js hy)))).2 _ (bx hx))

include ori in
theorem State.full (st : State A a u w H X) : X.card=t := by
  have ht := st.ht
  have := st.xt
  by_contra bad
  have low := reuseColors A ori H X st.paid st.back X Subset.rfl
    (e:=2) (State.localThree A st)
  exact State.noCommon A ori st (paySubset A _ _ Subset.rfl low (by omega))

include ori in
theorem State.outerHigh (st : State A a u w H X) :
    ¬Paint A (Outer H X) (c+t-2) := by
  intro low
  have old : PaidOff A H X (c+t-2+X.card) := ⟨st.paid.1,_,by omega,low⟩
  have cap := reuseColors A ori H X old st.back X Subset.rfl (e:=2) (State.localThree A st)
  have := st.xt
  have := st.ht
  exact State.noCommon A ori st (paySubset A _ _ Subset.rfl cap (by omega))

include ori in
theorem State.only (st : State A a u w H X) (x y : V)
    (hx : x∈X) (hy : y∈Zone A a H X x) :
    ¬A x y ∧ ¬A y x ∧ ∀ z∈X, z≠x → A z y := by
  obtain ⟨yh,q,path,inside,hit⟩ := mem_filter.mp hy
  have send (v) (hd : v∈Sites a q) := (mem_filter.mp (inside (onPath a q hd))).2
  refine ⟨?_,st.back _ hx _ yh,fun z hz ne => send y hit z (mem_erase.mpr ⟨ne,hz⟩)⟩
  intro ed
  obtain ⟨B,bx,J,js,ne,⟨v,hv⟩,cap,lim,none⟩ := blocked A _ _
    (State.noSafe A ori st q path (fun z hz => (mem_filter.mp (inside hz)).1))
  have one (z) (hz : z∈B) : z=x := by
    by_contra bad
    exact none z hz v hv (send v (js hv) z (mem_erase.mpr ⟨bad,bx hz⟩))
  have le : B.card≤1 := by
    simpa using card_le_card (show B ⊆ {x} from fun z hz => mem_singleton.mpr (one z hz))
  have eq := eq_of_subset_of_card_le js (by
    rw [siteCount A a q st.inj path,←State.full A ori st];omega)
  obtain ⟨z,hz⟩ := ne
  exact none z hz y (eq.symm ▸ hit) (by rwa [one z hz])

/- For each omitted old parent x, all possible marked positions in its
   place form a non-bipartite set. This uses only actual positions. -/
include ori in
theorem State.zoneHigh (st : State A a u w H X) (x : V) (hx : x∈X) :
    ¬ Paint A (Zone A a H X x) 2 := by
  intro low
  let Y := X.erase x
  let W := Sends A H Y
  obtain ⟨_,j,lim,old⟩ := st.paid
  have rest := sharedUnion A ori H Y (e:=2) (fun z hz =>
    State.localThree A st z (mem_erase.mp hz).2)
  have free := reuseMax A {x} _ (paySet A ori {x}) low (by
    intro z hz v hv
    rw [mem_singleton.mp hz]
    have := State.only A ori st x v hx hv
    exact ⟨this.1,this.2.1⟩)
  have mix := paintUnion A _ _ (paintUnion A _ _ old rest) free
  have num := card_erase_add_one hx
  have xt := st.xt
  have ht := st.ht
  have fee : Paint A (univ \ (W \ Zone A a H X x)) (c+4*t-2) := by
    refine paySubset A _ _ ?_ mix (by rw [card_singleton];unfold Y;omega)
    intro y hy
    by_cases yz : y∈Zone A a H X x
    · exact mem_union_right _ (mem_union_right _ yz)
    by_cases same : y=x
    · exact mem_union_right _ (mem_union_left _ (mem_singleton.mpr same))
    apply mem_union_left
    by_cases yh : y∈H
    · have bad : ¬∀ z∈Y,A z y := fun e' => (mem_sdiff.mp hy).2
        (mem_sdiff.mpr ⟨mem_filter.mpr ⟨yh,e'⟩,yz⟩)
      push Not at bad
      obtain ⟨z,hz,no⟩ := bad
      exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_insert_of_mem (mem_filter.mpr
        ⟨yh,no,st.back _ (mem_erase.mp hz).2 _ yh⟩)⟩)
    by_cases yx : y∈X
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨y,mem_erase.mpr ⟨same,yx⟩,mem_insert_self _ _⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,yh⟩,yx⟩)
  obtain ⟨q,path,off⟩ := freshPath A ori _ fee st.hc
    (le_trans (by exact_mod_cast (show c+(c+4*t-2)≤2*(c+t+0+t)-2 by omega)) st.chi)
  have inside : univ.image q ⊆ W \ Zone A a H X x :=
    fun y hy => Classical.byContradiction fun hit =>
      Finset.disjoint_left.mp off hy (mem_sdiff.mpr ⟨mem_univ _,hit⟩)
  let i : Fin t := ⟨0,by omega⟩
  have mark := mem_image_of_mem (q ∘ a) (mem_univ i)
  obtain ⟨good,bad⟩ := mem_sdiff.mp (inside (onPath a q mark))
  exact bad (mem_filter.mpr ⟨(mem_filter.mp good).1,q,path,inside.trans sdiff_subset,mark⟩)

omit [Fintype V] [DecidableRel A] in
theorem lastSlot (P : Finset V) (v : V) (vp : v∉P) (S : Finset V)
    (room : S.card ≤ P.card+1)
    (all : ∀ x∈P,∀ y∈S,A x y) (reach : ∃ y∈S,A v y) :
    Safe A (insert v P) S := by
  by_contra bad
  obtain ⟨B,bx,J,js,ne,⟨z,hz⟩,_,lim,none⟩ := blocked A _ _ bad
  have single : B ⊆ {v} := fun y hy => mem_singleton.mpr
    ((mem_insert.mp (bx hy)).resolve_right (fun yp => none _ hy _ hz (all _ yp _ (js hz))))
  have b := card_le_card single
  rw [card_singleton] at b
  rw [card_insert_of_notMem vp] at lim
  have eq := eq_of_subset_of_card_le js (by omega)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,ed⟩ := reach
  exact none x hx y (eq.symm ▸ hy) (by rwa [mem_singleton.mp (single hx)])

/- A real replacement needs only one arc to a marked target. A leaf
   outside H can never collide with the leaves selected inside H. -/
include ori in
theorem State.swapOut (st : State A a u w H X) (x y : V)
    (hx : x∈X) (hy : y∈Zone A a H X x)
    (v z : V) (vx : v∉X) (zk : z∈Outer H X) (ed : A v z)
    (free : v∉Sends A H (X.erase x))
    (escape : 2<t ∨ v∉H ∨ ∀ p∈X.erase x,¬A p v) : ¬A v y := by
  intro hit
  obtain ⟨_,q,path,inside,site⟩ := mem_filter.mp hy
  let P := X.erase x
  let W := univ.image q
  have wh : W ⊆ H := fun _ h' => (mem_filter.mp (inside h')).1
  have vn : v∉W := fun h' => free (inside h')
  have zh : z∉H := (mem_sdiff.mp (mem_sdiff.mp zk).1).2
  have zx : z∉X := (mem_sdiff.mp zk).2
  have leaf : HallOn (out A (H \ (univ.image q ∪ {v}))) P := by
    by_cases hv : v∈H
    · exact State.enough A ori st q path P {v} (erase_subset _ _) (by simp)
        (escape.imp_right fun h' p hp y' hy' => by
          rw [mem_singleton.mp hy'];exact (h'.resolve_left (not_not.mpr hv)) _ hp)
    have l := State.enough A ori st q path P ∅ (erase_subset _ _) (by simp) (Or.inr (by simp))
    have e' : H \ (univ.image q ∪ {v}) = H \ (univ.image q ∪ ∅) := by
      ext y
      simp only [mem_sdiff,mem_union,mem_singleton,notMem_empty]
      have notboth : y∈H → y≠v := fun h' eq => hv (eq ▸ h')
      tauto
    rwa [e']
  obtain ⟨f,fi,edges⟩ := assign _ _ leaf y
  have mem (p) (hp : p∈P) := mem_filter.mp (edges p hp)
  have off : P.image f ⊆ H \ (W ∪ {v}) :=
    image_subset_iff.mpr (fun i hi => (mem _ hi).1)
  have fleet : Fleet A P f := ⟨fi,Disjoint.mono (erase_subset _ _)
    (off.trans sdiff_subset) st.paid.1,fun p hp => (mem _ hp).2⟩
  have vo : v∉Support P f := by
    intro hv
    exact (mem_sdiff.mp (off ((mem_union.mp hv).resolve_left
      (fun h' => vx (mem_erase.mp h').2)))).2 (mem_union_right _ (mem_singleton_self _))
  have zo : z∉Support P f := by
    intro hz
    exact zh (mem_sdiff.mp (off ((mem_union.mp hz).resolve_left
      (fun h' => zx (mem_erase.mp h').2)))).1
  obtain ⟨g,ok,_,_,eq⟩ := addPair A P f fleet v z vo zo
    (by rintro rfl;exact ori _ _ ed ed) ed
  have vp : v∉P := fun h' => vx (mem_erase.mp h').2
  have pc : P.card+1=X.card := card_erase_add_one hx
  have ct : (insert v P).card = X.card := (card_insert_of_notMem vp).trans pc
  apply st.no
  refine atSites A a u w st.onto st.inj st.hc st.ready (insert v P) g ok ct q path ?_
    (lastSlot A P v vp _ (by rw [pc,State.full A ori st,siteCount A a q st.inj path])
      (fun p hp j hj => (mem_filter.mp (inside (onPath a q hj))).2 p hp) ⟨_,site,hit⟩)
  rw [eq]
  apply Finset.disjoint_left.mpr
  intro b hb hw
  rcases mem_insert.mp hb with rfl|hb
  · exact vn hw
  rcases mem_insert.mp hb with rfl|hb
  · exact zh (wh hw)
  rcases mem_union.mp hb with hp|hf
  · exact Finset.disjoint_left.mp st.paid.1 (mem_erase.mp hp).2 (wh hw)
  exact (mem_sdiff.mp (off hf)).2 (mem_union_left _ hw)

include ori in
theorem State.exit (st : State A a u w H X) (large : 6≤c+t) (x y : V)
    (hx : x∈X) (hy : y∈Zone A a H X x) : ∃ z∈Outer H X, A y z := by
  by_contra! miss
  let K := Outer H X
  let T := K.filter (fun z => ∃ i∈K,A z i)
  have yh := (mem_filter.mp hy).1
  have low : Paint A T 3 := by
    refine paySubset A T _ ?_ (st.sparse y K (fun h' =>
      (mem_sdiff.mp (mem_sdiff.mp h').1).2 yh)) le_rfl
    intro v hv
    obtain ⟨mem,z,hz,ed⟩ := mem_filter.mp hv
    have vh : v∉H := (mem_sdiff.mp (mem_sdiff.mp mem).1).2
    have free : v∉Sends A H (X.erase x) := fun h' => vh (mem_filter.mp h').1
    exact mem_filter.mpr ⟨mem,miss v mem,State.swapOut A ori st x y hx hy v z
      (mem_sdiff.mp mem).2 hz ed free (Or.inr (Or.inl vh))⟩
  have sinks : Paint A (K \ T) 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro v hv z hz ed
    exact ((mem_sdiff.mp hv).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hv).1,z,(mem_sdiff.mp hz).1,ed⟩)).elim
  apply State.outerHigh A ori st
  refine paySubset A _ _ ?_ (paintUnion A _ _ low sinks) (by omega)
  intro v hv
  by_cases h' : v∈T
  · exact mem_union_left _ h'
  exact mem_union_right _ (mem_sdiff.mpr ⟨hv,h'⟩)

/- A set with a universal neighbour needs one more colour.
   Exchange its colour with the last one before restricting. -/
omit [Fintype V] [DecidableRel A] in
theorem takeColor (B : Finset V) (x : V) (cheap : Paint A (insert x B) 3)
    (all : ∀ y∈B,A x y) : Paint A B 2 := by
  obtain ⟨f,cap,proper⟩ := cheap
  have xc := cap x (mem_insert_self _ _)
  have diff (y) (hy : y∈B) :=
    proper x (mem_insert_self x B) y (mem_insert_of_mem hy) (all y hy)
  refine ⟨fun y => if f y=2 then f x else f y,?_,?_⟩
  · intro y hy
    have := cap y (mem_insert_of_mem hy)
    have := diff y hy
    dsimp only;split <;> omega
  intro y hy z hz ed
  have := proper y (mem_insert_of_mem hy) z (mem_insert_of_mem hz) ed
  have := diff y hy
  have := diff z hz
  dsimp only;split <;> split <;> omega

include ori in
theorem State.apart (st : State A a u w H X) {x y v : V} (hx : x∈X)
    (_hy : y∈X) (ne : x≠y) (hv : v∈Zone A a H X x) :
    v∉Sends A H (X.erase y) := by
  intro mem
  exact (State.only A ori st x v hx hv).1 ((mem_filter.mp mem).2 x (mem_erase.mpr ⟨ne,hx⟩))

include ori in
theorem State.contact (st : State A a u w H X) {x y v : V} (hx : x∈X)
    (hy : y∈X) (ne : x≠y) (hv : v∈Zone A a H X x) :
    ∃ z∈Zone A a H X y, A v z ∨ A z v := by
  have xx := State.only A ori st x v hx hv
  have all (z) (hz : z∈Zone A a H X y) :=
    (State.only A ori st y z hy hz).2.2 x hx ne
  by_contra! bad
  have off : v∉insert x (Zone A a H X y) := by
    intro h'
    rcases mem_insert.mp h' with rfl|h'
    · exact Finset.disjoint_left.mp st.paid.1 hx (mem_filter.mp hv).1
    exact xx.1 (all _ h')
  have col := st.sparse _ _ off
  apply State.zoneHigh A ori st y hy
  apply takeColor A _ x _ all
  refine paySubset A _ _ ?_ col le_rfl
  intro z hz
  refine mem_filter.mpr ⟨hz,?_⟩
  rcases mem_insert.mp hz with rfl|hz
  · exact ⟨xx.2.1,xx.1⟩
  exact bad _ hz

include ori in
theorem State.noCross (st : State A a u w H X) (large : 6≤c+t)
    {x y v z : V} (hx : x∈X) (hy : y∈X) (ne : x≠y)
    (hv : v∈Zone A a H X x) (hz : z∈Zone A a H X y) : ¬A v z := by
  obtain ⟨r',rk,ed⟩ := State.exit A ori st large x v hx hv
  have vx : v∉X := fun h' => Finset.disjoint_left.mp st.paid.1 h' (mem_filter.mp hv).1
  apply State.swapOut A ori st y z hy hz v r' vx rk ed (State.apart A ori st hx hy ne hv)
  by_cases big : 2<t
  · exact .inl big
  right;right
  intro p hp
  have xp := mem_erase.mpr ⟨ne,hx⟩
  have ct := card_erase_add_one hy
  have ht := st.ht
  have := st.xt
  have eq : X.erase y={x} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr xp) (by rw [card_singleton];omega)).symm
  rw [eq] at hp
  rw [mem_singleton.mp hp]
  exact (State.only A ori st _ _ hx hv).1

include ori in
theorem State.short (st : State A a u w H X) : c+t<6 := by
  by_contra! large
  have len : 1<X.card := (State.full A ori st).symm ▸ st.ht
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp len
  have live : (Zone A a H X x).Nonempty := by
    by_contra h'
    apply State.zoneHigh A ori st x hx
    exact paySubset A _ _ (by rw [not_nonempty_iff_eq_empty.mp h']) (nilPaint A) (by decide)
  obtain ⟨v,hv⟩ := live
  obtain ⟨z,hz,ed⟩ := State.contact A ori st hx hy ne hv
  exact ed.elim (State.noCross A ori st large hx hy ne hv hz)
    (State.noCross A ori st large hy hx (Ne.symm ne) hz hv)

/- When t is two, one marked position of each type suffices. -/
include ori in
theorem State.noBridge (st : State A a u w H X) (two : t=2)
    {x y v z : V} (hx : x∈X) (hy : y∈X) (ne : x≠y)
    (hv : v∈Zone A a H X x) (hz : z∈Zone A a H X y)
    (q : Fin c → V) (path : Path A q) (inside : univ.image q ⊆ H)
    (vq : v∈Sites a q) (zq : z∈Sites a q) : False := by
  have xv := State.only A ori st x v hx hv
  have yz := State.only A ori st y z hy hz
  have ev := xv.2.2 _ hy ne.symm
  have ez := yz.2.2 _ hx ne
  have diff : v≠z := by rintro rfl;exact xv.1 ez
  have sc := siteCount A a q st.inj path
  have eq : ({v,z} : Finset V)=Sites a q := by
    apply eq_of_subset_of_card_le (insert_subset vq (singleton_subset_iff.mpr zq))
    rw [card_insert_of_notMem (by simpa using diff),card_singleton,sc,two]
  obtain ⟨B,bx,J,js,bne,jne,_,lim,none⟩ := blocked A _ _ (State.noSafe A ori st q path inside)
  have little : B.card≤1 := by
    obtain ⟨d',dh⟩ := jne
    have sd := js dh
    rw [←eq,mem_insert,mem_singleton] at sd
    have ct := State.full A ori st
    rcases sd with rfl|rfl
    · have := card_le_card (show B ⊆ X.erase y from fun i hi =>
        mem_erase.mpr ⟨fun e' => none i hi _ dh (e' ▸ ev),bx hi⟩)
      have := card_erase_add_one hy
      omega
    have := card_le_card (show B ⊆ X.erase x from fun i hi =>
      mem_erase.mpr ⟨fun e' => none i hi _ dh (e' ▸ ez),bx hi⟩)
    have := card_erase_add_one hx
    omega
  have ct := State.full A ori st
  have same := eq_of_subset_of_card_le js (by omega)
  have first : x∈B ∨ y∈B := by
    obtain ⟨p,hp⟩ := bne
    have s' : ({x,y}:Finset V)=X :=
      eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
        (by rw [card_insert_of_notMem (by simpa using ne),card_singleton,ct,two])
    have pp := bx hp
    rw [←s',mem_insert,mem_singleton] at pp
    rcases pp with rfl|rfl <;> tauto
  rw [same] at none
  exact first.elim (fun a' => none x a' z zq ez) (fun b' => none y b' v vq ev)

include ori in
omit [Fintype V] [DecidableRel A] in
theorem segment (H : Finset V) {x y z : V} (hx : x∈H) (hy : y∈H) (hz : z∈H)
    (xy : A x y) (yz : A y z) :
    ∃ p : Fin 3 → V, Path A p ∧ univ.image p ⊆ H ∧ p 0=x ∧ p 1=y ∧ p 2=z := by
  have ne1 : x≠y := by rintro rfl;exact ori _ _ xy xy
  have ne2 : y≠z := by rintro rfl;exact ori _ _ yz yz
  have ne3 : x≠z := by rintro rfl;exact ori _ _ xy yz
  let p := fun i : Fin 3 => if i=0 then x else if i=1 then y else z
  have cases3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega
  refine ⟨p,⟨?_,?_⟩,?_,rfl,rfl,rfl⟩
  · intro i j e'
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      first | rfl | exact (ne1 e').elim | exact (ne1.symm e').elim |
        exact (ne2 e').elim | exact (ne2.symm e').elim | exact (ne3 e').elim |
        exact (ne3.symm e').elim
  · intro i j eq
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      first | exact xy | exact yz | omega
  apply image_subset_iff.mpr
  intro i _
  rcases cases3 i with rfl|rfl|rfl <;> first | exact hx | exact hy | exact hz

omit [Fintype V] [DecidableRel A] in
theorem tagged {n : ℕ} (a' : Fin 2 → Fin n) (p : Fin n → V) (i : Fin 2)
    (j : Fin n) (y : V) (eq : a' i=j) (hit : p j=y) : y∈Sites a' p :=
  mem_image.mpr ⟨i,mem_univ _,(congrArg p eq).trans hit⟩

include ori in
theorem twoTiny {a' : Fin 2 → Fin 2} {u' : Fin 0 → Fin 2} {w' : Fin 2 → Fin 2}
    (st : State A a' u' w' H X) {x y v z : V} (hx : x∈X) (hy : y∈X) (ne : x≠y)
    (hv : v∈Zone A a' H X x) (hz : z∈Zone A a' H X y) (ed : A v z) : False := by
  let p := fun i : Fin 2 => if i=0 then v else z
  have neq : v≠z := by rintro rfl;exact ori _ _ ed ed
  have path : Path A p := by
    constructor
    · intro i j eq
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
        rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
          first | rfl | exact (neq eq).elim | exact (neq.symm eq).elim
    intro i j eq
    rw [show i=0 by omega,show j=1 by omega]
    exact ed
  have onp : univ.image p ⊆ H := by
    apply image_subset_iff.mpr
    intro i _
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact (mem_filter.mp hv).1
    exact (mem_filter.mp hz).1
  have full : Sites a' p=univ.image p := eq_of_subset_of_card_le (onPath _ _)
    (by rw [siteCount A _ _ st.inj path,card_image_of_injective _ path.1];simp)
  refine State.noBridge A ori st rfl hx hy ne hv hz p path onp ?_ ?_
  · rw [full];exact mem_image_of_mem p (mem_univ 0)
  rw [full];exact mem_image_of_mem p (mem_univ 1)

include ori in
theorem threeEdge {a' : Fin 2 → Fin 3} {u' : Fin 0 → Fin 3} {w' : Fin 2 → Fin 2}
    (st : State A a' u' w' H X) {x y v z : V} (hx : x∈X) (hy : y∈X) (ne : x≠y)
    (hv : v∈Zone A a' H X x) (hz : z∈Zone A a' H X y) (ed : A v z)
    (i j : Fin 2) (ij : i≠j) (step : (a' i).val+1=(a' j).val) : False := by
  have all (b : Fin 2) : b=i ∨ b=j := by omega
  by_cases first : a' i=0
  · have second : a' j=1 := by omega
    obtain ⟨zh,q,path,inside,hit⟩ := mem_filter.mp hz
    obtain ⟨b,_,rfl⟩ := mem_image.mp hit
    have small : (a' b).val+1<3 := by rcases all b with rfl|rfl <;> omega
    let h' : Fin 3 := ⟨_,small⟩
    have last := (mem_filter.mp (inside (mem_image_of_mem q (mem_univ h')))).1
    obtain ⟨p,hp,ph,p0,p1,_⟩ := segment A ori H (mem_filter.mp hv).1 zh last ed
      (path.2 (a' b) h' rfl)
    exact State.noBridge A ori st rfl hx hy ne hv hz p hp ph
      (tagged a' p i 0 _ first p0) (tagged a' p j 1 _ second p1)
  have one : a' i=1 := by omega
  have two : a' j=2 := by omega
  obtain ⟨vh,q,path,inside,hit⟩ := mem_filter.mp hv
  obtain ⟨b,_,rfl⟩ := mem_image.mp hit
  have large : 0<(a' b).val := by rcases all b with rfl|rfl <;> omega
  let h' : Fin 3 := ⟨(a' b).val-1,by omega⟩
  have start := (mem_filter.mp (inside (mem_image_of_mem q (mem_univ h')))).1
  obtain ⟨p,hp,ph,_,p1,p2⟩ := segment A ori H start vh (mem_filter.mp hz).1
    (path.2 h' (a' b) (by dsimp [h'];omega)) ed
  exact State.noBridge A ori st rfl hx hy ne hv hz p hp ph
    (tagged a' p i 1 _ one p1) (tagged a' p j 2 _ two p2)

include ori in
theorem threeTiny {a' : Fin 2 → Fin 3} {u' : Fin 0 → Fin 3} {w' : Fin 2 → Fin 2}
    (st : State A a' u' w' H X) {x y : V} (hx : x∈X) (hy : y∈X) (ne : x≠y)
    (i j : Fin 2) (ij : i≠j) (lt : (a' i).val<(a' j).val) : False := by
  obtain ⟨q,path,inside⟩ := localPath A ori _ (c:=3) (by decide)
    (State.zoneHigh A ori st x hx)
  have row (i) := inside (mem_image_of_mem q (mem_univ i))
  obtain ⟨z,hz,ed⟩ := State.contact A ori st hx hy ne (row 1)
  by_cases step : (a' i).val+1=(a' j).val
  · exact ed.elim (fun e' => threeEdge A ori st hx hy ne (row 1) hz e' i j ij step)
      (fun e' => threeEdge A ori st hy hx ne.symm hz (row 1) e' i j ij step)
  have zero : a' i=0 := by omega
  have two : a' j=2 := by omega
  rcases ed with vz|zv
  · obtain ⟨p,hp,ph,p0,_,p2⟩ := segment A ori H (mem_filter.mp (row 0)).1
      (mem_filter.mp (row 1)).1 (mem_filter.mp hz).1 (path.2 0 1 rfl) vz
    exact State.noBridge A ori st rfl hx hy ne (row 0) hz p hp ph
      (tagged a' p i 0 _ zero p0) (tagged a' p j 2 _ two p2)
  obtain ⟨p,hp,ph,p0,_,p2⟩ := segment A ori H (mem_filter.mp hz).1
    (mem_filter.mp (row 1)).1 (mem_filter.mp (row 2)).1 zv (path.2 1 2 rfl)
  exact State.noBridge A ori st rfl hy hx ne.symm hz (row 2) p hp ph
    (tagged a' p i 0 _ zero p0) (tagged a' p j 2 _ two p2)

include ori in
theorem State.absurd (st : State A a u w H X) : False := by
  have few := State.short A ori st
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a st.inj
  have ht := st.ht
  have size := State.full A ori st
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1<X.card by omega)
  have te : t=2 := by omega
  subst te
  rcases (show c=2 ∨ c=3 by omega) with h|h
  · subst c
    obtain ⟨q,_,inside⟩ := localPath A ori _ (c:=3) (by decide)
      (State.zoneHigh A ori st x hx)
    have hv := inside (mem_image_of_mem q (mem_univ 0))
    obtain ⟨z,hz,ed⟩ := State.contact A ori st hx hy ne hv
    rcases ed with e|e
    · exact twoTiny A ori (a':=a) (u':=u) (w':=w) (X:=X) (H:=H) st
        (x:=x) (y:=y) (v:=q 0) (z:=z) hx hy ne hv hz e
    exact twoTiny A ori (a':=a) (u':=u) (w':=w) (X:=X) (H:=H) st
      (x:=y) (y:=x) (v:=z) (z:=q 0) hy hx ne.symm hz hv e
  subst c
  have neq := st.inj.ne (by decide : (0 : Fin 2)≠1)
  rcases lt_or_gt_of_ne neq with ab|ba
  · exact threeTiny A ori st hx hy ne 0 1 (by decide) ab
  exact threeTiny A ori st hx hy ne 1 0 (by decide) ba

include ori in
theorem threePlaced (hc : 1<c) (ht : 1<t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (small : Sparse A) : Placed A a u w := by
  by_contra no
  obtain ⟨H,X,_,xt,ready,paid,back,_⟩ := dichotomy A ori a u w onto inj hc ht chi no
  exact State.absurd A ori (show State A a u w H X from
    ⟨hc,ht,inj,onto,chi,no,xt,ready,paid,back,small⟩)

theorem threeHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 1<t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) 3) : ContainsSubdigraph D T := by
  classical
  obtain ⟨_,_,sz,_⟩ := sizes T shape (by omega)
  obtain ⟨iso,a',u',w',inj,onto,arcs⟩ := shape
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a' (inj rfl)
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have es (x y) (edge : E.Adj x y) : D.Adj y x := sub _ _ edge
  rw [mirror D] at eq
  rw [←eq,show k=c+t+0+t by omega] at chi
  have thin : Sparse E.Adj := by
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
  obtain ⟨g,gi,ga⟩ := threePlaced E.Adj asym (by omega) ht (inj rfl) onto (u:=u') chi thin
  exact ⟨g ∘ iso,gi.comp iso.injective,fun x y edge => es _ _ (ga _ _ (arcs _ _ edge))⟩

#print axioms silent
#print axioms impossible
#print axioms deficitBound
#print axioms amplify
#print axioms B368
#print axioms localPath
#print axioms avoiding
#print axioms rebuildShade
#print axioms wholeShade
#print axioms regionCost
#print axioms rebuildMixed
#print axioms onPath
#print axioms siteCount
#print axioms atSites
#print axioms afterPath
#print axioms profile
#print axioms siteHall
#print axioms precise
#print axioms worst
#print axioms cheapest
#print axioms completeAtSites
#print axioms twoPaths
#print axioms blocked
#print axioms hitAll
#print axioms forceNew
#print axioms peak
#print axioms freshMarks
#print axioms repeatAt
#print axioms dichotomy
#print axioms State.localThree
#print axioms State.enough
#print axioms State.noSafe
#print axioms State.noCommon
#print axioms State.full
#print axioms State.outerHigh
#print axioms State.only
#print axioms State.zoneHigh
#print axioms lastSlot
#print axioms State.swapOut
#print axioms State.exit
#print axioms takeColor
#print axioms State.apart
#print axioms State.contact
#print axioms State.noCross
#print axioms State.short
#print axioms State.noBridge
#print axioms segment
#print axioms tagged
#print axioms twoTiny
#print axioms threeEdge
#print axioms threeTiny
#print axioms State.absurd
#print axioms threePlaced
#print axioms threeHost
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize
