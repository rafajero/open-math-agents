import CWBundle
/- Burr P5, CX. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Variable local costs, actual Hall witnesses and simultaneous exchanges. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
set_option maxHeartbeats 3000000

variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {c t k n m d s r b l h p : ℕ}

variable {a : Fin t → Fin c} {u : Fin 0 → Fin c} {w : Fin t → Fin t}
  {H X P F K M N : Finset V} {q : Fin c → V}


/- Only the non-neighbours inside H of the reserved parents matter. -/
def Caps (H X : Finset V) (d : ℕ) := ∀ x∈X, Paint A (Blank A H x) d

include ori in
theorem leafLists (paid : PaidOff A H X s)
    (back : ∀ x∈X, ∀ y∈H, ¬A y x) (thin : Caps A H X d)
    (chi : ((n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (path : Path A q) (F : Finset V) (cost : s+c+F.card+max d X.card ≤ n) :
    HallOn (out A (H \ (univ.image q ∪ F))) X := by
  intro I ix
  by_cases live : I.Nonempty
  · obtain ⟨x,hx⟩ := live
    have miss := silent A H (univ.image q ∪ F) X I ix back
    have low : Paint A (Shade A H (univ.image q ∪ F) I) d :=
      paySubset A _ _ (fun y hy => mem_filter.mpr
        ⟨(mem_sdiff.mp (mem_sdiff.mp hy).1).1,miss _ hx _ hy⟩)
        (thin x (ix hx)) le_rfl
    have cut := deficitBound A ori H (univ.image q ∪ F) X I paid ix back
      (paySet A ori _) low chi
    have := card_union_le (univ.image q) F
    have size : (univ.image q).card=c := by rw [card_image_of_injective _ path.1];simp
    have cap := card_le_card ix
    change I.card ≤ (Reach A H (univ.image q ∪ F) I).card
    omega
  simp [not_nonempty_iff_eq_empty.mp live]

include ori in
theorem finish (onto : Function.Surjective w) (inj : Function.Injective a)
    (hc : 1<c) (mt : X.card≤t) (ready : Deferred A a u w X.card)
    (paid : PaidOff A H X s) (back : ∀ x∈X, ∀ y∈H, ¬A y x) (thin : Caps A H X d)
    (chi : ((n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (path : Path A q) (inside : univ.image q ⊆ H) (safe : Safe A X (Sites a q))
    (cost : s+c+2*(t-X.card)+max d X.card ≤ n) : Placed A a u w := by
  let g : Fin 0 → V := Fin.elim0
  have ends : Ends A q u g := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨J,ct,B,sub,bill,old⟩ := trimFirst A onto mt ready path X rfl
  have hall := leafLists A ori paid back thin chi path B (by omega)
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
theorem settle (onto : Function.Surjective w) (inj : Function.Injective a)
    (hc : 1<c) (mt : X.card≤t) (ready : Deferred A a u w X.card)
    (paid : PaidOff A H X s) (back : ∀ x∈X, ∀ y∈H, ¬A y x) (thin : Caps A H X d)
    (chi : ((n : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (path : Path A q) (inside : univ.image q ⊆ H) (safe : Safe A X (Sites a q))
    (cost : s+c+max d X.card ≤ n)
    (late : 2<X.card → s+c+2*(t-X.card)+max d X.card ≤ n) : Placed A a u w := by
  by_cases big : 2<X.card
  · exact finish A ori onto inj hc mt ready paid back thin chi path inside safe (late big)
  have early : Ready A a u w 1 0 X.card :=
    fun q f pq fg Z cap => ready q f pq fg Z (by omega)
  have leaf := leafLists A ori paid back thin chi path ∅ (by simpa using cost)
  rw [union_empty] at leaf
  exact afterPath A a u w onto inj hc early H X paid.1 rfl q path inside safe leaf

/- B390's exterior bill for m >= 5 gives exactly 3m-2. -/
include ori in
theorem variableLimit (onto : Function.Surjective w) (inj : Function.Injective a)
    (hc : 1<c) (hm : 5≤X.card) (mt : X.card≤t) (ready : Deferred A a u w X.card)
    (paid : PaidOff A H X (c+2*t-X.card)) (back : ∀ x∈X, ∀ y∈H, ¬A y x)
    (thin : Caps A H X (3*X.card-2))
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (path : Path A q) (inside : univ.image q ⊆ H) (safe : Safe A X (Sites a q)) :
    Placed A a u w :=
  finish A ori onto inj hc mt ready paid back thin chi path inside safe (by omega)

structure Level (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (H X : Finset V) (s : ℕ) : Prop where
  hc : 1<c
  ht : 6≤t
  inj : Function.Injective a
  onto : Function.Surjective w
  chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber
  pos : 0<X.card
  mt : X.card≤t
  ready : Deferred A a u w X.card
  paid : PaidOff A H X s
  bill : s+2*X.card=c+2*t+max (X.card-1) 4+1
  back : ∀ x∈X, ∀ y∈H, ¬A y x

include ori in
theorem level (hc : 1<c) (ht : 6≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (no : ¬Placed A a u w) :
    ∃ H X s, Level A a u w H X s := by
  have start : ∃ q f, Path A q ∧ Ends A q u f := by
    obtain ⟨q,f,hq,hf,_⟩ := receiver A ori ∅ (nilPaint A) hc u
      (le_trans (by exact_mod_cast (show Need c 0+0 ≤ 2*(c+2*t)-2 by simp [Need];omega)) chi)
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
  rw [←sz] at ok
  exact ⟨H,X,s,hc,ht,inj,onto,chi,by omega,by omega,ok,pay,by unfold s;omega,back⟩

include ori in
theorem Level.unsafePath (st : Level A a u w H X s) (thin : Caps A H X 5)
    (no : ¬Placed A a u w) (path : Path A q) (inside : univ.image q ⊆ H) :
    ¬Safe A X (Sites a q) := by
  have := st.bill
  have := st.ht
  have := st.mt
  have := st.pos
  exact fun good => no (settle A ori st.onto st.inj st.hc st.mt st.ready st.paid st.back
    thin st.chi path inside good (by omega) (by omega))

/- One edge of the missing rectangle per path suffices, irrespective
   of which deficient rectangle is used. -/
def Ticket (X S : Finset V) (x y : V) :=
  ∃ B ⊆ X, ∃ J ⊆ S, x∈B ∧ y∈J ∧ J.card≤X.card ∧
    X.card < B.card+J.card ∧ ∀ z∈B,∀ v∈J, ¬A z v

def Tickets (a : Fin t → Fin c) (H X : Finset V) (R : V → Finset V) :=
  ∀ q : Fin c → V, Path A q → univ.image q ⊆ H →
    ∃ x y, Ticket A X (Sites a q) x y ∧ y∈R x

omit [Fintype V] [DecidableRel A] [DecidableEq V] in
theorem ticketOfFailure {S : Finset V} (bad : ¬Safe A X S) :
    ∃ x y, Ticket A X S x y := by
  obtain ⟨B,bx,J,js,⟨x,hx⟩,⟨y,hy⟩,cap,lim,off⟩ := blocked A X S bad
  exact ⟨x,y,B,bx,J,js,hx,hy,cap,lim,off⟩

/- This predicate permits overlapping rows and zero costs. -/
include ori in
omit [Fintype V] in
theorem variableUnion (X : Finset V) (R : V → Finset V) (b : V → ℕ)
    (pay : ∀ x∈X, Paint A (R x) (b x))
    (lost : ∀ x∈X, ∀ v∈R x, ¬A x v ∧ ¬A v x) :
    Paint A (X.biUnion fun x => insert x (R x)) (X.card+∑ x∈X, (b x-1)) := by
  induction X using Finset.induction_on with
  | empty => simpa using nilPaint A
  | @insert x S off ih =>
    have sub : S ⊆ insert x S := subset_insert _ _
    have hx : x∈insert x S := mem_insert_self _ _
    have eq : Blank A (R x) x = R x :=
      filter_true_of_mem (lost _ hx)
    have p : Paint A (insert x (R x)) (b x-1+1) := by
      have h := share A (R x) x (e:=b x-1)
        (paySubset A _ _ (filter_subset _ _) (pay _ hx) (by omega))
        (fun g => ori x x g g)
      rwa [eq] at h
    rw [biUnion_insert,card_insert_of_notMem off,sum_insert off]
    exact paySubset A _ _ Subset.rfl (paintUnion A _ _ p
      (ih (fun z hz => pay z (sub hz)) (fun z hz => lost z (sub hz)))) (by omega)

include ori in
theorem Level.concentration (st : Level A a u w H X s)
    (R : V → Finset V) (hits : Tickets A a H X R)
    (b : V → ℕ) (pay : ∀ x∈X, Paint A (R x) (b x)) :
    2*(c+2*t)-2 < c+s+∑ x∈X, (b x-1) := by
  let T := fun x => R x ∩ Blank A H x
  have cost := variableUnion A ori X T b
    (fun x hx => paySubset A _ _ inter_subset_left (pay x hx) le_rfl)
    (fun _ _ _ hv => (mem_filter.mp (mem_inter.mp hv).2).2)
  obtain ⟨_,j,cap,base⟩ := st.paid
  have sum := paintUnion A _ _ base cost
  by_contra! small
  obtain ⟨p,path,off⟩ := freshPath A ori _ sum st.hc
    (le_trans (by exact_mod_cast (show c+(j+(X.card+∑ x∈X, (b x-1)))≤2*(c+2*t)-2 by omega)) st.chi)
  have inside : univ.image p ⊆ H := by
    intro v hv
    by_contra out
    apply Finset.disjoint_left.mp off hv
    by_cases vx : v∈X
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v,vx,mem_insert_self _ _⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,out⟩,vx⟩)
  obtain ⟨x,y,⟨B,bx,J,js,hx,hy,_,_,miss⟩,ry⟩ := hits p path inside
  have yp := onPath a p (js hy)
  exact Finset.disjoint_left.mp off yp (mem_union_right _ (mem_biUnion.mpr
    ⟨x,bx hx,mem_insert_of_mem (mem_inter.mpr ⟨ry,mem_filter.mpr
      ⟨inside yp,miss x hx y hy,st.back x (bx hx) y (inside yp)⟩⟩)⟩))

include ori in
theorem Level.oneShort (st : Level A a u w H X s) (short : X.card+1=t)
    (R : V → Finset V) (hits : Tickets A a H X R)
    (b : V → ℕ) (pay : ∀ x∈X, Paint A (R x) (b x)) :
    3*X.card+1 ≤ ∑ x∈X, (b x-1) := by
  have := st.bill
  have := st.ht
  have := Level.concentration A ori st R hits b pay
  omega

include ori in
theorem Level.fifth (st : Level A a u w H X s) (short : X.card+1=t)
    (R : V → Finset V) (hits : Tickets A a H X R) :
    ∃ x∈X, ¬Paint A (R x) 4 := by
  by_contra! all
  have cap := Level.oneShort A ori st short R hits (fun _ => 4) all
  simp only [sum_const,smul_eq_mul] at cap
  omega

/-- A simultaneous selection of just one ticket for every eligible path. -/
def Chosen (a : Fin t → Fin c) (H X : Finset V) (f : (Fin c → V) → V × V) :=
  ∀ q : Fin c → V, Path A q → univ.image q ⊆ H →
    Ticket A X (Sites a q) (f q).1 (f q).2

noncomputable def Row (a : Fin t → Fin c) (H : Finset V) (f : (Fin c → V) → V × V) (x : V) :=
  H.filter fun y => ∃ q : Fin c → V, Path A q ∧ univ.image q ⊆ H ∧
    f q = (x,y) ∧ y∈Sites a q

include ori in
theorem Level.choose (st : Level A a u w H X s) (thin : Caps A H X 5)
    (no : ¬Placed A a u w) :
    ∃ f, Chosen A a H X f := by
  have make (q : Fin c → V) : ∃ p : V × V,
      Path A q → univ.image q ⊆ H → Ticket A X (Sites a q) p.1 p.2 := by
    by_cases ok : Path A q ∧ univ.image q ⊆ H
    · obtain ⟨x,y,h⟩ := ticketOfFailure A (Level.unsafePath A ori st thin no ok.1 ok.2)
      exact ⟨(x,y),fun _ _ => h⟩
    exact ⟨(q ⟨0,by have := st.hc;omega⟩,q ⟨0,by have := st.hc;omega⟩),
      fun pq iq => (ok ⟨pq,iq⟩).elim⟩
  choose f hf using make
  exact ⟨f,hf⟩

omit [DecidableRel A] in
theorem chosenHits {f : (Fin c → V) → V × V} (ok : Chosen A a H X f) :
    Tickets A a H X (Row A a H f) := by
  intro q pq sub
  have h := ok q pq sub
  refine ⟨_,_,h,?_⟩
  obtain ⟨_,_,_,inc,_,hv,_⟩ := h
  exact mem_filter.mpr ⟨sub (onPath a q (inc hv)),q,pq,sub,rfl,inc hv⟩

include ori in
theorem Level.chosenFive (st : Level A a u w H X s) (short : X.card+1=t)
    (thin : Caps A H X 5) (no : ¬Placed A a u w) :
    (∃ f, Chosen A a H X f) ∧ ∀ f, Chosen A a H X f →
      ∃ x∈X, Paint A (Row A a H f x) 5 ∧ ¬Paint A (Row A a H f x) 4 := by
  refine ⟨Level.choose A ori st thin no,fun f ok => ?_⟩
  obtain ⟨x,hx,high⟩ := Level.fifth A ori st short _ (chosenHits A ok)
  refine ⟨x,hx,paySubset A _ _ ?_ (thin _ hx) le_rfl,high⟩
  intro y hy
  obtain ⟨yin,q,path,inside,eq,_⟩ := mem_filter.mp hy
  have tick := ok q path inside
  rw [eq] at tick
  obtain ⟨B,_,J,_,xx,yy,_,_,lost⟩ := tick
  exact mem_filter.mpr ⟨yin,lost _ xx _ yy,st.back _ hx _ yin⟩

/- Variable exchanges. Fix the first t-m branches BEFORE selecting
   the r parents. Only the actual path and that support are excluded. -/
def Room (q : Fin c → V) (F P : Finset V) := univ \ (univ.image q ∪ F ∪ P)
def Field (q : Fin c → V) (F P : Finset V) (r : ℕ) :=
  (Room q F P).filter fun x => 2*r-1 ≤ (out A (Room q F P) x).card

omit [Fintype V] in
theorem countOut {Z T : Finset V} {x : V} :
    (out A Z x).card ≤ (out A (Z \ T) x).card + (out A Z x ∩ T).card := by
  have eq : out A (Z \ T) x = out A Z x \ T := by ext v;simp [out];tauto
  rw [eq,card_sdiff_add_card_inter]

include ori in
omit [Fintype V] in
theorem leavesForGroup {D Z : Finset V} (ct : D.card=r) (pd : Disjoint P D)
    (wide : ∀ x∈P, r+(P.card+r) ≤ (out A Z x).card)
    (free : ∀ x∈D, 2*r-1 ≤ (out A Z x).card) :
    HallOn (out A (Z \ D)) (P ∪ D) := by
  intro I sub
  have hit (x) (hx : x∈I) : out A (Z \ D) x ⊆ I.biUnion (out A (Z \ D)) :=
    fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩
  by_cases old : (I ∩ P).Nonempty
  · obtain ⟨x,hx⟩ := old
    obtain ⟨hi,hp⟩ := mem_inter.mp hx
    have := countOut A (Z:=Z) (T:=D) (x:=x)
    have := card_le_card (show out A Z x ∩ D ⊆ D from inter_subset_right)
    have := wide x hp
    have := card_le_card (hit x hi)
    have bound := card_le_card sub
    rw [card_union_of_disjoint pd] at bound
    omega
  have id' : I ⊆ D := fun x hx => (mem_union.mp (sub hx)).resolve_left
    (fun xp => old ⟨x,mem_inter.mpr ⟨hx,xp⟩⟩)
  by_cases live : I.Nonempty
  · obtain ⟨x,hx⟩ := live
    have ss : out A Z x ∩ D ⊆ D.erase x := by
      intro y hy
      obtain ⟨yz,yd⟩ := mem_inter.mp hy
      refine mem_erase.mpr ⟨?_,yd⟩
      rintro rfl
      exact ori _ _ (mem_filter.mp yz).2 (mem_filter.mp yz).2
    have := countOut A (Z:=Z) (T:=D) (x:=x)
    have := (card_le_card ss).trans_lt (card_erase_lt_of_mem (id' hx))
    have := free x (id' hx)
    have := card_le_card (hit x hx)
    have := card_le_card id'
    omega
  simp [not_nonempty_iff_eq_empty.mp live]

include ori in
theorem Level.markRange (st : Level A a u w H X s)
    (thin : Caps A H X d) (px : P ⊆ X) (path : Path A q) (fc : F.card≤2*(t-X.card))
    {x : V} (hx : x∈X) :
    2*(c+2*t)-2 ≤ s+c+2*(t-X.card)+d+(out A (Room q F P) x).card := by
  have base := reuseColors A ori _ _ st.paid st.back ∅ (empty_subset _) (e:=0) (by simp)
  simp [Sends] at base
  have pay := paintUnion A _ _ (paintUnion A _ _ base (paySet A ori (univ.image q ∪ F)))
    (paintUnion A _ _ (thin x hx) (paySet A ori (out A (Room q F P) x)))
  have cover : univ ⊆ ((univ \ H) ∪ (univ.image q ∪ F)) ∪
      (Blank A H x ∪ out A (Room q F P) x) := by
    intro v hv
    by_cases vh : v∈H
    · by_cases occ : v∈univ.image q ∪ F
      · exact mem_union_left _ (mem_union_right _ occ)
      apply mem_union_right
      by_cases e : A x v
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,fun h =>
          (mem_union.mp h).elim occ (fun p => Finset.disjoint_left.mp st.paid.1 (px p) vh)⟩,e⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨vh,e,st.back x hx _ vh⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hv,vh⟩))
  have := card_union_le (univ.image q) F
  have cnt : (univ.image q).card=c := by rw [card_image_of_injective _ path.1];simp
  by_contra! low
  exact impossible A (paySubset A _ _ cover pay le_rfl) (by omega) st.chi

omit [Fintype V] in
theorem restrictedHall (P G : Finset V) (good : Safe A P G)
    (x : Fin t → V) (inj : Function.Injective x) (I : Finset (Fin t))
    (inside : ∀ i∈I,x i∈G) (size : I.card≤P.card) :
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
    (fun i hi => inside i (sub hi))) (by omega) (by
      intro y hy z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact fun edge => (mem_sdiff.mp hy).2
        (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,edge⟩⟩))
  change J.card ≤ U.card
  omega

omit [Fintype V] in
theorem restrictedRoute (P G : Finset V) (f : V → V) (valid : Fleet A P f) (good : Safe A P G)
    (x : Fin t → V) (inj : Function.Injective x) (I : Finset (Fin t))
    (inside : ∀ i∈I,x i∈G) (size : I.card≤P.card) (v : V) :
    Can A (Support P f) x (fun _ => 1) I := by
  obtain ⟨z,zi,edge⟩ := assign (fun i => P.filter fun y => A y (x i)) I (restrictedHall A P G good x inj I inside size) v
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

/-- The first placement leaves m slots. Its support avoids all of X. -/
structure Base (a : Fin t → Fin c) (w : Fin t → Fin t) (X : Finset V)
    (q : Fin c → V) (F : Finset V) (J : Finset (Fin t)) : Prop where
  path : Path A q
  size : (univ \ J).card = X.card
  sub : F ⊆ Rest q (Fin.elim0 : Fin 0 → V) \ X
  cost : F.card≤2*(t-X.card)
  pack : Can A F (q ∘ a) (Duties w) J

variable {J : Finset (Fin t)}
def LeftSites (a : Fin t → Fin c) (q : Fin c → V) (J : Finset (Fin t)) :=
  (univ \ J).image (q ∘ a)

include ori in
theorem Level.exchange (st : Level A a u w H X s) (hm : 5≤X.card)
    (thin : Caps A H X 5) (px : P ⊆ X) (pr : P.card+r=X.card)
    (half : 2*r≤X.card) (base : Base A a w X q F J)
    (inside : univ.image q ⊆ Sends A H P)
    (high : r ≤ Dual (out A (LeftSites a q J)) (Field A q F P r)) :
    Placed A a u w := by
  let S := LeftSites a q J
  let Z := Room q F P
  obtain ⟨C,cd,_,ok,eq⟩ := fullRank (out A S) (Field A q F P r) ∅ (empty_subset _)
    (by intro B sub; simp [subset_empty.mp sub])
  obtain ⟨D,dc,ct⟩ := exists_subset_card_eq (high.trans eq.ge)
  have dz : D ⊆ Z := dc.trans (cd.trans (filter_subset _ _))
  have dp : Disjoint P D := Finset.disjoint_left.mpr
    fun _ hp hd => (mem_sdiff.mp (dz hd)).2 (mem_union_right _ hp)
  have size : (P ∪ D).card=X.card := by rw [card_union_of_disjoint dp,ct,pr]
  have old (x) (hx : x∈P) : r+(P.card+r) ≤ (out A Z x).card := by
    have need := Level.markRange A ori st thin px base.path base.cost (px hx)
    have := st.bill
    have := st.mt
    unfold Z
    omega
  have leaves := leavesForGroup A ori ct dp old (fun x hx => (mem_filter.mp (cd (dc hx))).2)
  obtain ⟨f,fi,ed⟩ := assign _ _ leaves (q ⟨0,by have := st.hc;omega⟩)
  have loc (x) (hx : x∈P ∪ D) := mem_sdiff.mp (mem_filter.mp (ed x hx)).1
  have valid : Fleet A (P ∪ D) f := by
    refine ⟨fi,Finset.disjoint_left.mpr ?_,fun x hx => (mem_filter.mp (ed x hx)).2⟩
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
  have avoid (v) (hv : v∈Support (P ∪ D) f) : v∉univ.image q ∪ F := by
    intro hit
    rcases mem_union.mp hv with par|leaf
    · rcases mem_union.mp par with hp|hd
      · rcases mem_union.mp hit with onq|used
        · exact Finset.disjoint_left.mp st.paid.1 (px hp) (mem_filter.mp (inside onq)).1
        exact (mem_sdiff.mp (base.sub used)).2 (px hp)
      exact (mem_sdiff.mp (dz hd)).2 (mem_union_left _ hit)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp leaf
    exact (mem_sdiff.mp (loc x hx).1).2 (mem_union_left _ hit)
  have free : Support (P ∪ D) f ⊆ Rest q g := by
    intro v hv
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
    rcases mem_union.mp h with hq|bad
    · exact avoid v hv (mem_union_left _ hq)
    obtain ⟨i,_,_⟩ := mem_image.mp bad
    exact Fin.elim0 i
  exact realize A q base.path a u w g plain (combine A _ _ _ _ _ J (univ \ J)
    base.pack add (base.sub.trans sdiff_subset) free
    (Finset.disjoint_left.mpr fun v hv hs => avoid v hs (mem_union_right _ hv)) (by ext;simp))

/- A tight initial placement with named parents and leaves. -/
structure StartPairs (a : Fin t → Fin c) (w : Fin t → Fin t) (X : Finset V)
    (q : Fin c → V) (F : Finset V) (J : Finset (Fin t))
    (p l : Fin t → V) : Prop extends Base A a w X q F J where
  pi : Set.InjOn p ↑J
  li : Set.InjOn l ↑J
  off : Disjoint (J.image p) (J.image l)
  exactF : F = J.image p ∪ J.image l
  sites : ∀ i∈J, A (p i) (q (a i))
  leaves : ∀ i∈J, A (p i) (l i)

variable {p₀ l₀ : Fin t → V}

theorem Base.name (base : Base A a w X q F J) (onto : Function.Surjective w) :
    ∃ p l, StartPairs A a w X q F J p l := by
  obtain ⟨U,old,apart⟩ := base.pack
  have pairs (i : Fin t) (hi : i∈J) : ∃ x y, x∈U i ∧ y∈U i ∧ A x (q (a i)) ∧ A x y ∧ x≠y := by
    obtain ⟨ct,x,hx,reach,star⟩ := (old _ hi).2
    rw [ones w onto] at ct
    have nonempty : ((U i).erase x).Nonempty := by
      rw [←card_pos,card_erase_of_mem hx,ct];change 0<1;decide
    obtain ⟨y,hy⟩ := nonempty
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    exact ⟨x,y,hx,mem,(mem_filter.mp reach).2,star y mem ne,ne.symm⟩
  have all (i : Fin t) : ∃ x y, i∈J →
      x∈U i ∧ y∈U i ∧ A x (q (a i)) ∧ A x y ∧ x≠y := by
    by_cases hi : i∈J
    · obtain ⟨x,y,pair⟩ := pairs i hi
      exact ⟨x,y,fun _ => pair⟩
    exact ⟨q (a i),q (a i),fun h => (hi h).elim⟩
  choose p l pl using all
  have same {i j} (hi : i∈J) (hj : j∈J) {x y} (hx : x∈U i) (hy : y∈U j) (e : x=y) : i=j :=
    Classical.byContradiction fun ne => Finset.disjoint_left.mp (apart i hi j hj ne) hx (e.symm ▸ hy)
  have pi : Set.InjOn p ↑J := fun i hi j hj => same hi hj (pl i hi).1 (pl j hj).1
  have li : Set.InjOn l ↑J := fun i hi j hj => same hi hj (pl i hi).2.1 (pl j hj).2.1
  have off : Disjoint (J.image p) (J.image l) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,eq⟩ := mem_image.mp hy
    have e := same hi hj (pl i hi).1 (pl j hj).2.1 eq.symm
    subst j
    exact (pl i hi).2.2.2.2 eq.symm
  have sub : J.image p ∪ J.image l ⊆ F := union_subset
    (image_subset_iff.mpr fun i hi => (old i hi).1 (pl i hi).1)
    (image_subset_iff.mpr fun i hi => (old i hi).1 (pl i hi).2.1)
  have eq : J.image p ∪ J.image l = F := by
    apply eq_of_subset_of_card_le sub
    rw [card_union_of_disjoint off,card_image_of_injOn pi,card_image_of_injOn li]
    have cards := card_sdiff_add_card_eq_card (subset_univ J)
    rw [base.size,card_univ,Fintype.card_fin] at cards
    have := base.cost
    omega
  exact ⟨p,l,base,pi,li,off,eq.symm,fun i hi => (pl i hi).2.2.1,
    fun i hi => (pl i hi).2.2.2.1⟩

def Mobile (q : Fin c → V) (F P : Finset V) (r : ℕ) (x : V) :=
  2*r ≤ (out A (Room q F P) x).card

noncomputable def Loose (q : Fin c → V) (F P : Finset V) (J : Finset (Fin t))
    (p l : Fin t → V) (r : ℕ) :=
  (J.filter fun i => Mobile A q F P r (p i) ∧ Mobile A q F P r (l i)).image l

noncomputable def PoolPlus (q : Fin c → V) (F P : Finset V) (J : Finset (Fin t))
    (p l : Fin t → V) (r : ℕ) :=
  Field A q F P r ∪ Loose A q F P J p l r

/-- Match the replacement leaves and the ordinary leaves together.
    k released leaves used as parents save k forbidden vertices in Z. -/
def Repairs (J : Finset (Fin t)) (l : Fin t → V) (D : Finset V) := J.filter fun i => l i∈D

include ori in
omit [Fintype V] in
theorem flexibleHall {D Z Y : Finset V} (small : (D ∩ Z).card + Y.card ≤ r)
    (ct : D.card=r) (wide : ∀ x∈P, P.card+2*r ≤ (out A Z x).card)
    (entry : ∀ x∈D ∪ Y, 2*r ≤ (out A Z x).card ∨
      (x∈D ∩ Z ∧ 2*r-1 ≤ (out A Z x).card)) :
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
  by_cases live : I.Nonempty
  · obtain ⟨x,hx⟩ := live
    have := countOut A (Z:=Z) (T:=D) (x:=x)
    have := card_le_card (hit x hx)
    have := card_le_card id'
    have := card_union_le D Y
    rcases entry x (id' hx) with rich|⟨xz,almost⟩
    · have := card_le_card (subZ x)
      omega
    have ss : out A Z x ∩ D ⊆ (D ∩ Z).erase x := by
      intro y hy
      refine mem_erase.mpr ⟨?_,subZ _ hy⟩
      rintro rfl
      exact ori _ _ (mem_filter.mp (mem_inter.mp hy).1).2 (mem_filter.mp (mem_inter.mp hy).1).2
    have := (card_le_card ss).trans_lt (card_erase_lt_of_mem xz)
    omega
  simp [not_nonempty_iff_eq_empty.mp live]

theorem StartPairs.rebuild (pairs : StartPairs A a w X q F J p₀ l₀) (onto : Function.Surjective w)
    (px : P ⊆ X) (D : Finset V) (df : ∀ x∈D, x∈F → x∈J.image l₀)
    (f : V → V) (targets : Set.InjOn f ↑((P ∪ D) ∪ (Repairs J l₀ D).image p₀))
    (fresh : ∀ x∈(P ∪ D) ∪ (Repairs J l₀ D).image p₀, f x∈Room q F P \ D ∧ A x (f x)) :
    ∃ W ⊆ Rest q (Fin.elim0 : Fin 0 → V), Disjoint W (Support (P ∪ D) f) ∧
      Can A W (q ∘ a) (Duties w) J := by
  let E := (P ∪ D) ∪ (Repairs J l₀ D).image p₀
  let z := fun i => if l₀ i ∈ D then f (p₀ i) else l₀ i
  have res (i) (hi : i∈J) (used : l₀ i∈D) : p₀ i∈E :=
    mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,used⟩,rfl⟩)
  have pf (i) (hi : i∈J) : p₀ i∈F := pairs.exactF.symm ▸
    mem_union_left _ (mem_image_of_mem _ hi)
  have lf (i) (hi : i∈J) : l₀ i∈F := pairs.exactF.symm ▸
    mem_union_right _ (mem_image_of_mem _ hi)
  have free (x) (hx : x∈E) : f x∉F := fun h =>
    (mem_sdiff.mp (mem_sdiff.mp (fresh x hx).1).1).2 (mem_union_left _ (mem_union_right _ h))
  have pa (i) (hi : i∈J) : p₀ i ∉ D := fun hd =>
    Finset.disjoint_left.mp pairs.off (mem_image_of_mem _ hi) (df _ hd (pf i hi))
  have zo (i) (hi : i∈J) (j) (hj : j∈J) : p₀ i ≠ z j := by
    unfold z
    split
    · next used => exact fun eq => free _ (res j hj used) (eq ▸ pf i hi)
    · exact fun eq => Finset.disjoint_left.mp pairs.off (mem_image_of_mem _ hi)
        (mem_image.mpr ⟨j,hj,eq.symm⟩)
  have zi : Set.InjOn z ↑J := by
    intro i hi j hj eq
    unfold z at eq
    split at eq <;> split at eq
    · next e₁ e₂ => exact pairs.pi hi hj (targets (res i hi e₁) (res j hj e₂) eq)
    · next e₁ _ => exact (free _ (res i hi e₁) (eq.symm ▸ lf j hj)).elim
    · next _ e₂ => exact (free _ (res j hj e₂) (eq ▸ lf i hi)).elim
    · exact pairs.li hi hj eq
  let W := J.image p₀ ∪ J.image z
  have splitW (x) (hx : x∈W) : (x∈F ∧ x∉D) ∨ ∃ i∈J, l₀ i∈D ∧ f (p₀ i)=x := by
    rcases mem_union.mp hx with par|leaf
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp par
      exact Or.inl ⟨pf i hi,pa i hi⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp leaf
    unfold z
    split
    · next used => exact Or.inr ⟨i,hi,used,rfl⟩
    · next lost => exact Or.inl ⟨lf i hi,lost⟩
  refine ⟨W,?_,Finset.disjoint_left.mpr ?_,fun i => {p₀ i,z i},?_,?_⟩
  · intro x hx
    rcases splitW x hx with ⟨xf,_⟩|⟨i,hi,used,rfl⟩
    · exact (mem_sdiff.mp (pairs.sub xf)).1
    refine mem_sdiff.mpr ⟨mem_univ _,fun use => ?_⟩
    rcases mem_union.mp use with y|bad
    · exact (mem_sdiff.mp (mem_sdiff.mp (fresh _ (res i hi used)).1).1).2
        (mem_union_left _ (mem_union_left _ y))
    obtain ⟨i,_,_⟩ := mem_image.mp bad
    exact Fin.elim0 i
  · intro x hx hit
    rcases splitW x hx with ⟨xf,off⟩|⟨i,hi,used,rfl⟩
    · rcases mem_union.mp hit with parent|leaf
      · exact (mem_sdiff.mp (pairs.sub xf)).2 (px ((mem_union.mp parent).resolve_right off))
      obtain ⟨v,hv,rfl⟩ := mem_image.mp leaf
      exact free _ (mem_union_left _ hv) xf
    have e := res i hi used
    rcases mem_union.mp hit with parent|leaf
    · have m := mem_sdiff.mp (fresh _ e).1
      exact (mem_sdiff.mp m.1).2 (mem_union_right _ ((mem_union.mp parent).resolve_right m.2))
    obtain ⟨v,hv,eq⟩ := mem_image.mp leaf
    have same := targets (mem_union_left _ hv) e eq
    subst v
    exact (mem_sdiff.mp (pairs.sub (pf i hi))).2 (px ((mem_union.mp hv).resolve_right (pa i hi)))
  · intro i hi
    have pi : p₀ i∈W := mem_union_left _ (mem_image_of_mem _ hi)
    have li : z i∈W := mem_union_right _ (mem_image_of_mem _ hi)
    have edge : A (p₀ i) (z i) := by
      unfold z
      split
      · next used => exact (fresh _ (res i hi used)).2
      exact pairs.leaves i hi
    rw [ones w onto]
    exact ⟨insert_subset pi (singleton_subset_iff.mpr li),edgeGift A
      (mem_filter.mpr ⟨pi,pairs.sites i hi⟩) edge (zo i hi i hi)⟩
  · intro i hi j hj ne
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl
    · exact hy.elim (fun eq => ne (pairs.pi hi hj eq)) (zo i hi j hj)
    exact hy.elim (Ne.symm (zo j hj i hi)) (fun eq => ne (zi hi hj eq))

include ori in
theorem Level.flex (st : Level A a u w H X s) (hm : 5≤X.card)
    (thin : Caps A H X 5) (px : P ⊆ X) (pr : P.card+r=X.card)
    (half : 2*r≤X.card) (pairs : StartPairs A a w X q F J p₀ l₀)
    (inside : univ.image q ⊆ Sends A H P)
    (high : r ≤ Dual (out A (LeftSites a q J)) (PoolPlus A q F P J p₀ l₀ r)) :
    Placed A a u w := by
  have base := pairs.toBase
  let S := LeftSites a q J
  let Z := Room q F P
  obtain ⟨C,cd,_,ok,eq⟩ := fullRank (out A S) (PoolPlus A q F P J p₀ l₀ r) ∅ (empty_subset _)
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
    apply flexibleHall A ori cnt ct old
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

/-- Actual residual sites. The donor set depends on the chosen path and support. -/
noncomputable def Hot (a : Fin t → Fin c) (w : Fin t → Fin t)
    (H X P : Finset V) (r : ℕ) :=
  (Sends A H P).filter fun y =>
    ∃ (q : Fin c → V) (F : Finset V) (J : Finset (Fin t)) (p l : Fin t → V), StartPairs A a w X q F J p l ∧
      univ.image q ⊆ Sends A H P ∧ y∈LeftSites a q J ∧
      (Incoming A (PoolPlus A q F P J p l r) y).card < r

structure Batch (X M : Finset V) (r : ℕ) : Prop where
  sub : M ⊆ X
  size : M.card=r
  pos : 0<r
  half : 2*r+1≤X.card
  big : 5≤X.card

omit [Fintype V] in
theorem Batch.count (g : Batch X M r) : (X \ M).card+r=X.card := by
  rw [←g.size,card_sdiff_add_card_eq_card g.sub]

include ori in
theorem Level.blockedGroup (st : Level A a u w H X s)
    (thin : Caps A H X 5) (no : ¬Placed A a u w) (g : Batch X M r)
    (pairs : StartPairs A a w X q F J p₀ l₀) (inside : univ.image q ⊆ Sends A H (X \ M)) :
    ∃ B ⊆ LeftSites a q J, B ⊆ Hot A a w H X (X \ M) r ∧
      (X \ M).card+(Feed A (PoolPlus A q F (X \ M) J p₀ l₀ r) B).card < B.card := by
  have base := pairs.toBase
  let P := X \ M
  let D := PoolPlus A q F P J p₀ l₀ r
  have low : Dual (out A (LeftSites a q J)) D < r :=
    lt_of_not_ge fun hi => no (Level.flex A ori st g.big thin sdiff_subset g.count
      (by have := g.half;omega) pairs inside hi)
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

include ori in
theorem Level.zoneCost (st : Level A a u w H X s)
    (thin : Caps A H X 5) (no : ¬Placed A a u w) (g : Batch X M r)
    (marks : Paint A M h) (zone : Paint A (Hot A a w H X (X \ M) r) n) :
    2*(c+2*t)-2 < c+(s-X.card)+5*(X \ M).card+h+n := by
  let P := X \ M
  have rows := sharedUnion A ori H P (e:=4)
    (fun x hx => thin x (mem_sdiff.mp hx).1)
  obtain ⟨_,j,cap,bill⟩ := st.paid
  have all := paintUnion A _ _ (paintUnion A _ _ (paintUnion A _ _ bill rows) marks) zone
  by_contra! small
  obtain ⟨p,path,off⟩ := freshPath A ori _ all st.hc
    (le_trans (by exact_mod_cast (show c+(j+(4+1)*P.card+h+n)≤2*(c+2*t)-2 by unfold P;omega))
      st.chi)
  have inside : univ.image p ⊆ Sends A H P := by
    intro v hv
    have safe := Finset.disjoint_left.mp off hv
    have vm : v∉M := fun h => safe (mem_union_left _ (mem_union_right _ h))
    have vh : v∈H := by
      by_contra out
      apply safe
      apply mem_union_left
      apply mem_union_left
      by_cases vx : v∈X
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨v,mem_sdiff.mpr ⟨vx,vm⟩,mem_insert_self _ _⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,out⟩,vx⟩)
    refine mem_filter.mpr ⟨vh,fun x hx => ?_⟩
    by_contra absent
    exact safe (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨x,hx,mem_insert_of_mem (mem_filter.mpr
        ⟨vh,absent,st.back x (mem_sdiff.mp hx).1 v vh⟩)⟩))))
  obtain ⟨J,ct,F,sub,fc,old⟩ := trimFirst A st.onto st.mt st.ready path X rfl
  have base : Base A a w X p F J := ⟨path,ct,sub,fc,old⟩
  obtain ⟨p₁,l₁,pairs⟩ := Base.name A base st.onto
  obtain ⟨B,bs,bz,more⟩ := Level.blockedGroup A ori st thin no g
    pairs inside
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<B.card by omega)
  obtain ⟨i,_,eq⟩ := mem_image.mp (bs hv)
  have on : v∈univ.image p := mem_image.mpr ⟨_,mem_univ (a i),eq⟩
  exact Finset.disjoint_left.mp off on (mem_union_right _ (bz hv))

def Five := ∀ (x : V) (K : Finset V), x∉K → Paint A (Blank A K x) 5

variable {v : V}

include ori in
theorem Level.longRange (st : Level A a u w H X s)
    (five : Five A) (g : Batch X M r) (hv : v∈Hot A a w H X (X \ M) r) :
    c+2*(t-X.card)+2*r ≤ (out A univ v).card := by
  obtain ⟨_,q,F,J,p,l,pairs,_,vs,low⟩ := mem_filter.mp hv
  have base := pairs.toBase
  let P := X \ M
  let K := Room q F P
  let D := Field A q F P r
  let T := K.filter fun z => (out A K z).card < 2*r-1
  have pos := g.pos
  have deg (x) (hx : x∈T) : (out A T x).card < 2*r-1 :=
    lt_of_le_of_lt (card_le_card (filter_subset_filter _ (show T ⊆ K from filter_subset _ _)))
      (mem_filter.mp hx).2
  have sparse := colorCost A T (sparseContact A ori T (m:=2*r-1) (by omega) deg)
    (fun x e => ori x x e e)
  have vq : v∈univ.image q := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp vs
    exact mem_image_of_mem q (mem_univ _)
  have vk : v∉K := fun h => (mem_sdiff.mp h).2 (mem_union_left _ (mem_union_left _ vq))
  let L := univ.image q ∪ F ∪ P
  have fee := paintUnion A _ _ (paintUnion A _ _ (paySet A ori L) sparse)
    (paintUnion A _ _ (five v K vk) (paintUnion A _ _ (paySet A ori (Incoming A D v))
      (paySet A ori (out A univ v))))
  have cover : univ ⊆ (L ∪ T) ∪ (Blank A K v ∪ (Incoming A D v ∪ out A univ v)) := by
    intro z hz
    by_cases zl : z∈L
    · exact mem_union_left _ (mem_union_left _ zl)
    have zk : z∈K := mem_sdiff.mpr ⟨hz,zl⟩
    by_cases zt : z∈T
    · exact mem_union_left _ (mem_union_right _ zt)
    apply mem_union_right
    by_cases ed : A v z
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,ed⟩))
    by_cases rev : A z v
    · have zd : z∈D := mem_filter.mpr ⟨zk,le_of_not_gt fun h => zt (mem_filter.mpr ⟨zk,h⟩)⟩
      exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨zd,rev⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨zk,ed,rev⟩)
  have lc : L.card ≤ c+2*(t-X.card)+P.card := by
    have := card_union_le (univ.image q) F
    have eq : (univ.image q).card=c := by rw [card_image_of_injective _ base.path.1];simp
    have := base.cost
    apply (card_union_le _ _).trans
    omega
  have inc : Incoming A D v ⊆ Incoming A (PoolPlus A q F P J p l r) v :=
    filter_subset_filter _ subset_union_left
  have limit := (card_le_card inc).trans_lt low
  have ct : P.card+r=X.card := g.count
  have := st.mt
  have := g.half
  by_contra! few
  exact impossible A (paySubset A _ _ cover fee le_rfl) (by omega) st.chi

/- A vertex of a second zone is a usable donor unless it lies in
   the already occupied support. The two types of losses stay separate. -/
theorem Level.caps (st : Level A a u w H X s) (five : Five A) : Caps A H X 5 :=
  fun x hx => five x H (Finset.disjoint_left.mp st.paid.1 hx)

include ori in
theorem Level.omitted (st : Level A a u w H X s)
    (five : Five A) (g : Batch X M r) (base : Base A a w X q F J)
    (inside : univ.image q ⊆ Sends A H (X \ M)) :
    M ⊆ Field A q F (X \ M) r := by
  intro x hx
  have hx' := g.sub hx
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩
  · intro hit
    rcases mem_union.mp hit with h|h
    · rcases mem_union.mp h with onq|used
      · exact Finset.disjoint_left.mp st.paid.1 hx' (mem_filter.mp (inside onq)).1
      exact (mem_sdiff.mp (base.sub used)).2 hx'
    exact (mem_sdiff.mp h).2 hx
  have := Level.markRange A ori st (Level.caps A st five)
    (P:=X \ M) sdiff_subset base.path base.cost hx'
  have := st.bill
  have := st.mt
  have := g.half
  have := g.big
  omega

include ori in
theorem Level.missed (st : Level A a u w H X s)
    (five : Five A) (g : Batch X M r) (hv : v∈Hot A a w H X (X \ M) r) :
    ∃ x∈M, ¬A x v := by
  obtain ⟨_,q,F,J,p,l,pairs,inside,_,low⟩ := mem_filter.mp hv
  have sub := Level.omitted A ori st five g pairs.toBase inside
  by_contra! all
  have sm := card_le_card (show M ⊆ Incoming A (PoolPlus A q F (X \ M) J p l r) v from
    fun x hx => mem_filter.mpr ⟨mem_union_left _ (sub hx),all x hx⟩)
  exact low.not_ge (g.size ▸ sm)

include ori in
theorem Level.mobile (st : Level A a u w H X s)
    (five : Five A) (_g : Batch X M r) (h : Batch X N r)
    (mn : Disjoint M N) (base : Base A a w X q F J)
    (inside : univ.image q ⊆ Sends A H (X \ M))
    {y : V} (hot : y∈Hot A a w H X (X \ N) r) :
    y∉univ.image q ∧ y∉X \ M ∧ Mobile A q F (X \ M) r y := by
  have yh := (mem_filter.mp (mem_filter.mp hot).1).1
  obtain ⟨x,hx,lost⟩ := Level.missed A ori st five h hot
  have away : y∉univ.image q := fun yq => lost ((mem_filter.mp (inside yq)).2 x
    (mem_sdiff.mpr ⟨h.sub hx,Finset.disjoint_right.mp mn hx⟩))
  let P := X \ M
  refine ⟨away,fun xp => Finset.disjoint_left.mp st.paid.1 (mem_sdiff.mp xp).1 yh,?_⟩
  have lim := Level.longRange A ori st five h hot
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
theorem Level.incomingBound (st : Level A a u w H X s)
    (five : Five A) (g : Batch X M r) (h : Batch X N r)
    (mn : Disjoint M N) (hv : v∈Hot A a w H X (X \ M) r) :
    (Incoming A (Hot A a w H X (X \ N) r) v).card + (Incoming A M v).card
      < r+(t-X.card) := by
  obtain ⟨_,q,F,J,p,l,pairs,inside,_,low⟩ := mem_filter.mp hv
  let P := X \ M
  let L := Hot A a w H X (X \ N) r
  let D := PoolPlus A q F P J p l r
  let loss := fun i => if p i∈L then p i else l i
  have mobile (y) (hy : y∈L) := Level.mobile A ori st five g h mn pairs.toBase inside hy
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
        (Nat.sub_le _ _).trans all.2.2⟩
  have sub := Level.omitted A ori st five g pairs.toBase inside
  let U := Incoming A (Hot A a w H X (X \ N) r) v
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
theorem Level.markCost (st : Level A a u w H X s)
    (five : Five A) (g : Batch X M r) (hv : v∈Hot A a w H X (X \ M) r) :
    Paint A M ((Incoming A M v).card+5) := by
  have vh := (mem_filter.mp (mem_filter.mp hv).1).1
  have vx := fun h => Finset.disjoint_left.mp st.paid.1 (g.sub h) vh
  refine paySubset A _ _ ?_ (paintUnion A _ _ (paySet A ori (Incoming A M v)) (five v M vx)) le_rfl
  intro x hx
  by_cases edge : A x v
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,edge⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hx,st.back _ (g.sub hx) _ vh,edge⟩)


/- Counting arcs, with no assumption on the sizes of the two parts. -/
omit [Fintype V] [DecidableEq V] in
theorem countAcross (U W : Finset V) (ul : U.Nonempty) (wl : W.Nonempty)
    (more : ∀ v∈U, ∀ z∈W, (Incoming A U z).card < (out A W v).card) :
    U.card < W.card := by
  obtain ⟨y,hy,mx⟩ := W.exists_max_image (fun z => (Incoming A U z).card) wl
  let b := (Incoming A U y).card
  have count : (∑ x∈U, (out A W x).card) = ∑ z∈W, (Incoming A U z).card := by
    simp only [Incoming,out,card_filter]
    exact sum_comm
  have cmp : (∑ _∈U, b) < ∑ _∈W, b := calc
    _ < ∑ x∈U, (out A W x).card := sum_lt_sum_of_nonempty ul fun x hx => more x hx y hy
    _ = _ := count
    _ ≤ _ := sum_le_sum mx
  simp only [sum_const,smul_eq_mul] at cmp
  exact Nat.lt_of_mul_lt_mul_right cmp

include ori in
theorem Level.apart (st : Level A a u w H X s) (five : Five A)
    (g : Batch X M r) (mn : Disjoint M N)
    (hv : v∈Hot A a w H X (X \ M) r) : v∉Sends A H (X \ N) := by
  obtain ⟨x,hx,miss⟩ := Level.missed A ori st five g hv
  exact fun hit => miss ((mem_filter.mp hit).2 x (mem_sdiff.mpr
    ⟨g.sub hx,Finset.disjoint_left.mp mn hx⟩))


/- The marks omitted on one side and the opposite zone use disjoint
   palettes inside the same non-neighbourhood. -/
omit [Fintype V] [DecidableRel A] [DecidableEq V] in
theorem compress (S : Finset V) (f : V → ℕ)
    (good : ∀ x∈S,∀ y∈S, A x y → f x ≠ f y) :
    Paint A S (S.image f).card := by
  let G := S.image f
  let u := fun x => if hx : x∈S then
    ((G.equivFin) ⟨f x,mem_image_of_mem _ hx⟩).val else 0
  refine ⟨u,?_,?_⟩
  · intro x hx
    unfold u
    rw [dif_pos hx]
    exact Fin.isLt _
  intro x hx y hy ed eq
  unfold u at eq
  rw [dif_pos hx,dif_pos hy] at eq
  exact good x hx y hy ed (congrArg Subtype.val (G.equivFin.injective (Fin.ext eq)))

omit [Fintype V] [DecidableRel A] in
theorem palettes (L R : Finset V) (paint : Paint A (L ∪ R) d)
    (join : ∀ x∈L, ∀ y∈R, A x y) :
    ∃ i j, Paint A L i ∧ Paint A R j ∧ i+j≤d := by
  obtain ⟨f,cap,good⟩ := paint
  have off : Disjoint (L.image f) (R.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hit
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,eq⟩ := mem_image.mp hit
    exact good _ (mem_union_left _ hx) _ (mem_union_right _ hy) (join _ hx _ hy) eq.symm
  refine ⟨_,_,compress A L f (fun x hx y hy => good x (mem_union_left _ hx) y (mem_union_left _ hy)),
    compress A R f (fun x hx y hy => good x (mem_union_right _ hx) y (mem_union_right _ hy)),?_⟩
  rw [←card_union_of_disjoint off,←image_union]
  exact (card_le_card (image_subset_iff.mpr (show ∀ x∈L ∪ R, f x∈range d from
    fun x hx => mem_range.mpr (cap _ hx)))).trans (card_range _).le

/- A balanced split of 2r objects for any integer statistic changing
    by at most one under a replacement. -/
omit [Fintype V] in
theorem balance (f : Finset V → ℕ)
    (lip : ∀ (S : Finset V) (x y : V), f (insert x (S.erase y))≤f S+1)
    (M N : Finset V) (sz : M.card=N.card) (mn : Disjoint M N) :
    ∃ U W, U ∪ W=M ∪ N ∧ U.card=M.card ∧ W.card=N.card ∧ Disjoint U W ∧
      f U ≤ f W+1 ∧ f W ≤ f U+1 := by
  have go (L R : Finset V) (eq : L.card=R.card) (off : Disjoint L R) (init : f L ≤ f R) :
      ∃ U W, U ∪ W=L ∪ R ∧ U.card=L.card ∧ W.card=R.card ∧ Disjoint U W ∧
        f U ≤ f W+1 ∧ f W ≤ f U+1 := by
    suffices ∀ k : ℕ, ∀ U W : Finset V, (U \ R).card=k → U ∪ W=L ∪ R →
        U.card=L.card → W.card=R.card → Disjoint U W → f U≤f W+1 →
        ∃ U W, U ∪ W=L ∪ R ∧ U.card=L.card ∧ W.card=R.card ∧ Disjoint U W ∧
          f U ≤ f W+1 ∧ f W ≤ f U+1 from
      this _ L R rfl rfl rfl rfl off (by omega)
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U W ct un uc wc apart ord
      by_cases done : f W ≤ f U+1
      · exact ⟨U,W,un,uc,wc,apart,ord,done⟩
      have nz : (U \ R).Nonempty := by
        by_contra bad
        have sub : U ⊆ R := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp bad)
        have same := eq_of_subset_of_card_le sub (by omega)
        subst U
        have sub' : W ⊆ L := by
          intro z hz
          have mem : z∈L ∪ R := un ▸ mem_union_right _ hz
          exact (mem_union.mp mem).resolve_right (Finset.disjoint_right.mp apart hz)
        have := eq_of_subset_of_card_le sub' (by omega)
        subst W
        omega
      obtain ⟨x,hx⟩ := nz
      obtain ⟨xu,xr⟩ := mem_sdiff.mp hx
      have xw := Finset.disjoint_left.mp apart xu
      have pos := card_pos.mpr (show (U \ R).Nonempty from ⟨x,hx⟩)
      rw [card_sdiff_comm (show U.card=R.card by omega)] at pos
      obtain ⟨y,hy⟩ := card_pos.mp pos
      obtain ⟨yr,yu⟩ := mem_sdiff.mp hy
      have yw : y∈W := (mem_union.mp (show y∈U ∪ W from un.symm ▸ mem_union_right _ yr)).resolve_left yu
      let B := insert y (U.erase x)
      let D := insert x (W.erase y)
      have dec : (B \ R).card<k := by
        rw [←ct]
        apply card_lt_card
        refine ⟨?_,fun sub => ?_⟩
        · intro v hv
          obtain ⟨vb,vr⟩ := mem_sdiff.mp hv
          exact mem_sdiff.mpr ⟨(mem_erase.mp ((mem_insert.mp vb).resolve_left
            (fun e => vr (e.symm ▸ yr)))).2,vr⟩
        have a' := (mem_sdiff.mp (sub hx)).1
        exact (mem_insert.mp a').elim (fun e => yu (e ▸ xu)) (fun z => (mem_erase.mp z).1 rfl)
      have ne : x≠y := fun e => yu (e ▸ xu)
      have bu : B ∪ D=L ∪ R := by
        rw [←un]
        ext v
        by_cases vx : v=x
        · subst v;simp [B,D,xu]
        by_cases vy : v=y
        · subst v;simp [B,D,yw]
        simp [B,D,vx,vy]
      have bsz : B.card=L.card := by
        rw [show B=insert y (U.erase x) from rfl,card_insert_of_notMem
          (fun v => yu (mem_erase.mp v).2),card_erase_add_one xu,uc]
      have dsz : D.card=R.card := by
        rw [show D=insert x (W.erase y) from rfl,card_insert_of_notMem
          (fun v => xw (mem_erase.mp v).2),card_erase_add_one yw,wc]
      have sep : Disjoint B D := by
        refine Finset.disjoint_left.mpr ?_
        intro z hb hd
        rcases mem_insert.mp hb with rfl|uz
        · exact (mem_insert.mp hd).elim ne.symm (fun v => (mem_erase.mp v).1 rfl)
        exact (mem_insert.mp hd).elim (mem_erase.mp uz).1
          (fun v => Finset.disjoint_left.mp apart (mem_erase.mp uz).2 (mem_erase.mp v).2)
      have inv : insert y (D.erase x)=W := by
        ext v
        by_cases vy : v=y
        · subst v;simp [yw]
        by_cases vx : v=x
        · subst v;simp [ne,xw]
        simp [D,vx,vy]
      have up : f B≤f U+1 := lip _ _ _
      have lo := lip D y x
      rw [inv] at lo
      exact ih _ dec B D rfl bu bsz dsz sep (by omega)
  rcases le_total (f M) (f N) with le|le
  · exact go M N sz mn le
  obtain ⟨U,W,un,uc,wc,apart,a',b'⟩ := go N M sz.symm mn.symm le
  exact ⟨U,W,un.trans (union_comm _ _),uc.trans sz.symm,wc.trans sz,apart,a',b'⟩

include ori in
omit [Fintype V] [DecidableRel A] in
theorem prices :
    ∃ f : Finset V → ℕ, (∀ S, Paint A S (f S)) ∧
      (∀ S j, Paint A S j → f S ≤ j) ∧
      ∀ (S : Finset V) (x y : V), f (insert x (S.erase y))≤f S+1 := by
  have h (S : Finset V) : ∃ n, Paint A S n := ⟨_,paySet A ori S⟩
  refine ⟨fun S => Nat.find (h S),fun S => Nat.find_spec (h S),
    fun S _ ok => Nat.find_min' (h S) ok,?_⟩
  intro S x y
  exact Nat.find_min' _ (paintMark A ori _ _
    (paySubset A _ _ (erase_subset y S) (Nat.find_spec (h S)) le_rfl))

include ori in
theorem Level.splitCost (st : Level A a u w H X s) (five : Five A)
    (g : Batch X M r) (mn : Disjoint M N) (hv : v∈Hot A a w H X (X \ M) r) :
    ∃ i j, Paint A M ((Incoming A M v).card+i) ∧
      Paint A (Blank A (Hot A a w H X (X \ N) r) v) j ∧ i+j≤5 := by
  let W := Hot A a w H X (X \ N) r
  have vh := (mem_filter.mp (mem_filter.mp hv).1).1
  have off : v∉M ∪ W := fun hit => (mem_union.mp hit).elim
    (fun vm => Finset.disjoint_left.mp st.paid.1 (g.sub vm) vh)
    (fun vw => Level.apart A ori st five g mn hv (mem_filter.mp vw).1)
  have paint : Paint A (Blank A M v ∪ Blank A W v) 5 := by
    apply paySubset A _ _ _ (five v _ off) le_rfl
    exact union_subset (filter_subset_filter _ subset_union_left)
      (filter_subset_filter _ subset_union_right)
  obtain ⟨i,j,mc,wc,sum⟩ := palettes A _ _ paint (by
    intro x hx y hy
    have xm := (mem_filter.mp hx).1
    have yp := (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
    exact yp x (mem_sdiff.mpr ⟨g.sub xm,Finset.disjoint_left.mp mn xm⟩))
  refine ⟨i,j,paySubset A _ _ ?_ (paintUnion A _ _ (paySet A ori (Incoming A M v)) mc)
    le_rfl,wc,sum⟩
  intro x hx
  by_cases edge : A x v
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,edge⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hx,st.back _ (g.sub hx) _ vh,edge⟩)

include ori in
theorem Level.more (st : Level A a u w H X s)
    (five : Five A) (no : ¬Placed A a u w)
    (g : Batch X M r) (h : Batch X N r) (mn : Disjoint M N)
    (room : X.card+6≤3*r)
    (tie : ∀ i, Paint A M i → Paint A N (i+1))
    {y : V} (hv : v∈Hot A a w H X (X \ M) r) (hy : y∈Hot A a w H X (X \ N) r) :
    (Incoming A (Hot A a w H X (X \ M) r) y).card <
      (out A (Hot A a w H X (X \ N) r) v).card := by
  let W := Hot A a w H X (X \ N) r
  obtain ⟨i,j,mc,wc,sum⟩ := Level.splitCost A ori st five g mn hv
  have bound : Paint A W (j+((Incoming A W v).card+(out A W v).card)) := by
    refine paySubset A _ _ ?_ (paintUnion A _ _ wc
      (paintUnion A _ _ (paySet A ori (Incoming A W v)) (paySet A ori (out A W v)))) le_rfl
    intro z hz
    by_cases f : A v z
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,f⟩))
    by_cases b' : A z v
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,b'⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hz,f,b'⟩)
  have low := Level.zoneCost A ori st (Level.caps A st five) no h
    (tie _ mc) bound
  have one := Level.incomingBound A ori st five g h mn hv
  have two := Level.incomingBound A ori st five h g mn.symm hy
  have := st.mt
  have := st.bill
  have := h.big
  have := h.count
  unfold W at *
  omega

include ori in
theorem Level.live (st : Level A a u w H X s)
    (five : Five A) (no : ¬Placed A a u w) (g : Batch X M r)
    (room : X.card+6≤3*r) :
    (Hot A a w H X (X \ M) r).Nonempty := by
  by_contra em
  have z : Paint A (Hot A a w H X (X \ M) r) 0 := by
    rw [not_nonempty_iff_eq_empty.mp em];exact nilPaint A
  have := Level.zoneCost A ori st (Level.caps A st five) no g (paySet A ori M) z
  have := st.mt
  have := st.bill
  have := g.big
  have := g.size
  have := g.count
  omega

include ori in
theorem Level.exclude (st : Level A a u w H X s) (five : Five A)
    (g : Batch X M r) (h : Batch X N r) (mn : Disjoint M N)
    (room : X.card+6≤3*r)
    (tie : ∀ i, Paint A M i → Paint A N (i+1))
    (rev : ∀ i, Paint A N i → Paint A M (i+1)) : Placed A a u w := by
  by_contra no
  have l := Level.live A ori st five no g room
  have j := Level.live A ori st five no h room
  have lim := countAcross A _ _ l j
    (fun _ hv _ hy => Level.more A ori st five no g h mn room tie hv hy)
  exact lim.not_ge (countAcross A _ _ j l
    (fun _ hy _ hv => Level.more A ori st five no h g mn.symm room rev hy hv)).le

include ori in
theorem Level.bound (st : Level A a u w H X s) (five : Five A)
    (no : ¬Placed A a u w) : X.card≤16 := by
  by_contra! large
  let r := (X.card-1)/2
  have mt := st.mt
  have ht := st.ht
  have h1 : 2*r+1≤X.card := by unfold r;omega
  obtain ⟨M,mx,cm⟩ := exists_subset_card_eq (show r≤X.card by omega)
  have := card_sdiff_add_card_eq_card mx
  obtain ⟨N,nx,cn⟩ := exists_subset_card_eq (show r≤(X \ M).card by omega)
  have mn : Disjoint M N := Finset.disjoint_right.mpr fun _ hy => (mem_sdiff.mp (nx hy)).2
  have pos : 0<r := by unfold r;omega
  obtain ⟨f,paint,best,lip⟩ := prices A ori
  obtain ⟨U,W,un,uc,wc,off,lo,hi⟩ := balance f lip M N (by omega) mn
  have sub : U ∪ W ⊆ X := by rw [un];exact union_subset mx (nx.trans sdiff_subset)
  refine no (Level.exclude A ori st five (r:=r)
    ⟨subset_union_left.trans sub,by omega,pos,h1,by omega⟩
    ⟨subset_union_right.trans sub,by omega,pos,h1,by omega⟩ off (by unfold r;omega) ?_ ?_)
  · intro i price
    have := best U i price
    exact paySubset A _ _ Subset.rfl (paint W) (by omega)
  intro i price
  have := best W i price
  exact paySubset A _ _ Subset.rfl (paint U) (by omega)

/- The same weighted inequality also excludes the small values of m. -/
include ori in
theorem Level.lower (st : Level A a u w H X s) (five : Five A)
    (no : ¬Placed A a u w) :
    2*(c+2*t)-2 < c+s+4*X.card := by
  have thin := Level.caps A st five
  have hits : Tickets A a H X (Blank A H) := by
    intro q path inside
    obtain ⟨x,y,h⟩ := ticketOfFailure A (Level.unsafePath A ori st thin no path inside)
    refine ⟨x,y,h,?_⟩
    obtain ⟨B,bx,_,js,hx,hy,_,_,off⟩ := h
    have yh := inside (onPath a q (js hy))
    exact mem_filter.mpr ⟨yh,off _ hx _ hy,st.back x (bx hx) y yh⟩
  have lim := Level.concentration A ori st _ hits (fun _ => 5) thin
  simp only [sum_const,smul_eq_mul] at lim
  omega

include ori in
theorem fivePlaced (hc : 1<c) (ht : 25≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (five : Five A) : Placed A a u w := by
  rw [show c+t+0+t=c+2*t by omega] at chi
  by_contra no
  obtain ⟨H,X,s,st⟩ := level A ori hc (by omega) inj onto chi no
  have := Level.bound A ori st five no
  have := Level.lower A ori st five no
  have := st.bill
  omega

theorem fiveHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 25≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) 5) : ContainsSubdigraph D T := by
  classical
  obtain ⟨_,_,sz,_⟩ := sizes T shape (by omega)
  obtain ⟨iso,a',u',w',inj,onto,arcs⟩ := shape
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a' (inj rfl)
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have es (x y) (edge : E.Adj x y) : D.Adj y x := sub _ _ edge
  rw [mirror D] at eq
  rw [←eq,show k=c+t+0+t by omega] at chi
  have thin : Five E.Adj := by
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
  obtain ⟨g,gi,ga⟩ := fivePlaced E.Adj asym (by omega) ht (inj rfl) onto (u:=u') chi thin
  exact ⟨g ∘ iso,gi.comp iso.injective,fun x y edge => es _ _ (ga _ _ (arcs _ _ edge))⟩

theorem sixthColour (D : Digraph V) (T : Digraph (Fin k)) (ht : 25≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (no : ¬ContainsSubdigraph D T) :
    ∃ x, ¬Cheap D (Remote D x) 5 := by
  by_contra! small
  exact no (fiveHost D T ht shape chi small)

#print axioms leafLists
#print axioms finish
#print axioms settle
#print axioms variableLimit
#print axioms level
#print axioms Level.unsafePath
#print axioms ticketOfFailure
#print axioms variableUnion
#print axioms Level.concentration
#print axioms Level.oneShort
#print axioms Level.fifth
#print axioms Level.choose
#print axioms chosenHits
#print axioms Level.chosenFive
#print axioms countOut
#print axioms leavesForGroup
#print axioms Level.markRange
#print axioms restrictedHall
#print axioms restrictedRoute
#print axioms Level.exchange
#print axioms Base.name
#print axioms flexibleHall
#print axioms StartPairs.rebuild
#print axioms Level.flex
#print axioms Batch.count
#print axioms Level.blockedGroup
#print axioms Level.zoneCost
#print axioms Level.longRange
#print axioms Level.caps
#print axioms Level.omitted
#print axioms Level.missed
#print axioms Level.mobile
#print axioms Level.incomingBound
#print axioms Level.markCost
#print axioms countAcross
#print axioms Level.apart
#print axioms compress
#print axioms palettes
#print axioms balance
#print axioms prices
#print axioms Level.splitCost
#print axioms Level.more
#print axioms Level.live
#print axioms Level.exclude
#print axioms Level.bound
#print axioms Level.lower
#print axioms fivePlaced
#print axioms fiveHost
#print axioms sixthColour
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
