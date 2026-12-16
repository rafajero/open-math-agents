import COBundle
/- Burr L13.5 CP. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Two simultaneous replacements after rebuilding the spine. The receiver
   is fixed, and all candidates are tested outside its occupied vertices.
   A is an asymmetric orientation of the reverse of the host. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c t b k l m n r d h s : ℕ}
set_option maxHeartbeats 2000000

/- A parent from X, together with exactly m private leaves. -/
def Gift (X : Finset V) (m : ℕ) (U : Finset V) :=
  U.card=m+1 ∧ ∃ y∈U, y∈X ∧ ∀ z∈U, z≠y → A y z

def Offers (W X : Finset V) (m : ℕ) := ∃ U ⊆ W, Gift A X m U

def Joint (W X Y : Finset V) (m n : ℕ) :=
  ∃ U ⊆ W, ∃ T ⊆ W, Gift A X m U ∧ Gift A Y n T ∧ Disjoint U T

omit [DecidableRel A] [DecidableEq V] in
theorem giftMono (X Y U : Finset V) (sub : X ⊆ Y) (g : Gift A X m U) :
    Gift A Y m U := by
  obtain ⟨ct,x,hx,inX,a⟩ := g
  exact ⟨ct,x,hx,sub inX,a⟩

omit [DecidableRel A] [DecidableEq V] in
theorem swap (W X Y : Finset V) (g : Joint A W X Y m n) :
    Joint A W Y X n m := by
  obtain ⟨U,u,T,v,p,q,dis⟩ := g
  exact ⟨T,v,U,u,q,p,dis.symm⟩

omit [DecidableRel A] [DecidableEq V] in
theorem paySubset (X Y : Finset V) (sub : X ⊆ Y) (p : Paint A Y m) (le : m≤n) :
    Paint A X n := by
  obtain ⟨f,r,g⟩ := p
  exact ⟨f,fun x hx => lt_of_lt_of_le (r _ (sub hx)) le,
    fun x hx y hy => g x (sub hx) y (sub hy)⟩

include ori in
omit [DecidableRel A] in
theorem paySet (X : Finset V) : Paint A X X.card := by
  induction X using Finset.induction_on with
  | empty => exact nilPaint _
  | @insert x X hx ih =>
    rw [card_insert_of_notMem hx]
    exact paintMark A ori _ _ ih

include ori in
omit [DecidableRel A] in
theorem afterCost (X K : Finset V) (p : Paint A (X \ K) m) (cap : m+K.card≤n) :
    Paint A X n := by
  apply paySubset A X _ _ (paintUnion A _ _ p (paySet A ori K)) cap
  intro z hz
  by_cases q : z∈K
  · exact mem_union_right _ q
  exact mem_union_left _ (mem_sdiff.mpr ⟨hz,q⟩)

/- The two singleton conditions and the union condition suffice even
    for unequal loads. The new parents may be donors from different paths. -/
omit [DecidableRel A] in
theorem allocate (L R : Finset V) (a : m≤L.card) (b' : n≤R.card)
    (total : m+n≤(L ∪ R).card) :
    ∃ I ⊆ L, ∃ J ⊆ R, I.card=m ∧ J.card=n ∧ Disjoint I J := by
  by_cases hL : m ≤ (L \ R).card
  · obtain ⟨I,sub,sz⟩ := exists_subset_card_eq hL
    obtain ⟨J,j,sj⟩ := exists_subset_card_eq b'
    exact ⟨I,sub.trans sdiff_subset,J,j,sz,sj,
      Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (sub hx)).2 (j hy)⟩
  have div : (L \ R).card + (L ∩ R).card = L.card := by
    rw [show L \ R = L \ (L ∩ R) by ext; simp]
    exact card_sdiff_add_card_eq_card inter_subset_left
  obtain ⟨D,ds,sd⟩ := exists_subset_card_eq (s:=L ∩ R) (n:=m-(L \ R).card) (by omega)
  have dr := ds.trans (show L ∩ R ⊆ R from inter_subset_right)
  have cap := card_sdiff_add_card_eq_card dr
  have sum := card_union_add_card_inter L R
  obtain ⟨J,j,sj⟩ := exists_subset_card_eq (s:=R \ D) (n:=n) (by omega)
  have clear : Disjoint (L \ R) D := Finset.disjoint_left.mpr
    fun _ hx hy => (mem_sdiff.mp hx).2 (dr hy)
  refine ⟨(L \ R) ∪ D,union_subset sdiff_subset (ds.trans inter_subset_left),J,
    j.trans sdiff_subset,?_,sj,?_⟩
  · rw [card_union_of_disjoint clear];omega
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨xr,xd⟩ := mem_sdiff.mp (j hy)
  exact (mem_union.mp hx).elim (fun a => (mem_sdiff.mp a).2 xr) xd

omit [DecidableRel A] in
theorem makeGift (X I : Finset V) (x : V) (hx : x∈X) (off : x∉I)
    (a : ∀ i∈I,A x i) (sz : I.card=m) : Gift A X m (insert x I) := by
  refine ⟨by rw [card_insert_of_notMem off,sz],x,mem_insert_self _ _,hx,?_⟩
  intro i hi ne
  exact a i ((mem_insert.mp hi).resolve_left ne)

omit [DecidableRel A] in
theorem twoParents (W X Y : Finset V) (x y : V)
    (xw : x∈W) (yw : y∈W) (ne : x≠y) (hx : x∈X) (hy : y∈Y)
    (L R : Finset V) (ls : L ⊆ W \ {x,y}) (rs : R ⊆ W \ {x,y})
    (left : ∀ v∈L,A x v) (right : ∀ v∈R,A y v)
    (a : m≤L.card) (q : n≤R.card) (total : m+n≤(L ∪ R).card) :
    Joint A W X Y m n := by
  obtain ⟨I,is,J,js,si,sj,dis⟩ := allocate L R a q total
  have p := is.trans ls
  have r' := js.trans rs
  have pi {z} (h : z∈I) : z∉({x,y} : Finset V) := (mem_sdiff.mp (p h)).2
  have pj {z} (h : z∈J) : z∉({x,y} : Finset V) := (mem_sdiff.mp (r' h)).2
  have xx : x∉I := fun h => pi h (by simp)
  have yy : y∉J := fun h => pj h (by simp)
  refine ⟨insert x I,insert_subset xw (p.trans sdiff_subset),
    insert y J,insert_subset yw (r'.trans sdiff_subset),
    makeGift A _ _ _ hx xx (fun _ h => left _ (is h)) si,
    makeGift A _ _ _ hy yy (fun _ h => right _ (js h)) sj,?_⟩
  exact disjoint_insert_left.mpr ⟨fun h => (mem_insert.mp h).elim ne
    (fun e => pj e (by simp)),disjoint_insert_right.mpr ⟨fun h => pi h (by simp),dis⟩⟩

include ori in
theorem thin (W X : Finset V) (sub : X ⊆ W) (pos : 0<m)
    (stop : ¬ Offers A W X m) : Paint A X (2*m-1) := by
  apply colorCost A X _ (fun x h => ori _ _ h h)
  apply sparseContact A ori X pos
  intro x hx
  by_contra! high
  obtain ⟨L,ls,cnt⟩ := exists_subset_card_eq high
  have off : x∉L := fun h => let e := (mem_filter.mp (ls h)).2;ori x x e e
  exact stop ⟨insert x L,insert_subset (sub hx) ((ls.trans (filter_subset _ _)).trans sub),
    makeGift A _ _ _ hx off (fun _ h => (mem_filter.mp (ls h)).2) cnt⟩

/- A donor star for one site must meet every donor star for the other.
    In particular n+2 disjoint first stars and one second star suffice. -/
omit [DecidableRel A] in
theorem crowdedDonors (W X Y : Finset V) (first : Fin (n+2) → Finset V)
    (valid : ∀ i, first i ⊆ W ∧ Gift A X m (first i))
    (diff : ∀ i j, i≠j → Disjoint (first i) (first j))
    (other : Offers A W Y n) : Joint A W X Y m n := by
  obtain ⟨T,tw,g⟩ := other
  by_contra no
  have hit (i) : ∃ x : ↥T, x.val∈first i := by
    by_contra! bad
    have dis : Disjoint (first i) T := Finset.disjoint_left.mpr fun x h u => bad ⟨x,u⟩ h
    exact no ⟨first i,(valid i).1,T,tw,(valid i).2,g,dis⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    exact Finset.disjoint_left.mp (diff i j ne) (hf i) (e.symm ▸ hf j)
  have := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe,g.1] at this
  omega


omit [DecidableRel A] in
theorem edgeGift {X : Finset V} {x y : V} (hx : x∈X) (a : A x y) (e : x≠y) :
    Gift A X 1 {x,y} :=
  makeGift A X {y} x hx (by simpa) (by simpa) (card_singleton _)

include ori in
theorem exclusive (W X Y : Finset V) (sx : X ⊆ W) (sy : Y ⊆ W)
    (left : Offers A (X \ Y) X 1) (right : Offers A W Y 1)
    (fail : ¬Joint A W X Y 1 1) : Paint A (X ∪ Y) 3 := by
  obtain ⟨S,ss,sg⟩ := left
  obtain ⟨T,ts,tg⟩ := right
  have sw : S ⊆ W := ss.trans (sdiff_subset.trans sx)
  have yp : Paint A Y 1 := by
    apply thin A ori Y Y (Subset.refl _) (m:=1) (by decide)
    rintro ⟨U,us,hg⟩
    exact fail ⟨S,sw,U,us.trans sy,sg,hg,Finset.disjoint_left.mpr fun _ s v =>
      (mem_sdiff.mp (ss s)).2 (us v)⟩
  let L := (X \ Y) \ T
  have sub : L ⊆ W := sdiff_subset.trans (sdiff_subset.trans sx)
  have lp : Paint A L 1 := by
    apply thin A ori L L (Subset.refl _) (m:=1) (by decide)
    rintro ⟨U,us,hg⟩
    exact fail ⟨U,us.trans sub,T,ts,giftMono A _ _ _ (sdiff_subset.trans sdiff_subset) hg,tg,
      Finset.disjoint_left.mpr fun _ s v => (mem_sdiff.mp (us s)).2 v⟩
  obtain ⟨ct,y,yt,yy,_⟩ := tg
  have cnt := card_erase_add_one yt
  have cover : X ∪ Y ⊆ (L ∪ Y) ∪ T.erase y := by
    intro x hx
    by_cases b' : x∈Y
    · exact mem_union_left _ (mem_union_right _ b')
    have ax := (mem_union.mp hx).resolve_right b'
    by_cases hit : x∈T
    · exact mem_union_right _ (mem_erase.mpr ⟨fun e => b' (e ▸ yy),hit⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ax,b'⟩,hit⟩))
  exact paySubset A _ _ cover (paintUnion A _ _ (paintUnion A _ _ lp yp)
    (paySet A ori _)) (by omega)

/- If both branches can be served individually, a failure forces a
   three-colouring of the UNION of the two predecessor sets. -/
include ori in
theorem three (W X Y : Finset V) (sx : X ⊆ W) (sy : Y ⊆ W)
    (left : Offers A W X 1) (right : Offers A W Y 1)
    (fail : ¬Joint A W X Y 1 1) : Paint A (X ∪ Y) 3 := by
  by_cases l : Offers A (X \ Y) X 1
  · exact exclusive A ori _ _ _ sx sy l right fail
  by_cases r' : Offers A (Y \ X) Y 1
  · rw [union_comm]
    exact exclusive A ori _ _ _ sy sx r' left fun j => fail (swap A _ _ _ j)
  by_cases h : Offers A (X ∩ Y) (X ∩ Y) 1
  · obtain ⟨T,ts,tg⟩ := h
    have tw := ts.trans (inter_subset_left.trans sx)
    have xg := giftMono A _ X _ inter_subset_left tg
    have yg := giftMono A _ Y _ inter_subset_right tg
    let Z := (X ∪ Y) \ T
    have zw : Z ⊆ W := sdiff_subset.trans (union_subset sx sy)
    have zp : Paint A Z 1 := by
      apply thin A ori Z Z (Subset.refl _) (m:=1) (by decide)
      rintro ⟨U,us,ct,x,xu,xz,e⟩
      have dis : Disjoint U T := Finset.disjoint_left.mpr fun _ h1 h2 =>
        (mem_sdiff.mp (us h1)).2 h2
      rcases mem_union.mp (mem_sdiff.mp xz).1 with hx|hy
      · exact fail ⟨U,us.trans zw,T,tw,⟨ct,x,xu,hx,e⟩,yg,dis⟩
      exact fail ⟨T,tw,U,us.trans zw,xg,⟨ct,x,xu,hy,e⟩,dis.symm⟩
    exact afterCost A ori _ T zp (by rw [tg.1])
  have xp : Paint A (X \ Y) 1 := by
    apply thin A ori _ _ (Subset.refl _) (m:=1) (by decide)
    rintro ⟨T,ts,tg⟩
    exact l ⟨T,ts,giftMono A _ _ _ sdiff_subset tg⟩
  have yp : Paint A (Y \ X) 1 := by
    apply thin A ori _ _ (Subset.refl _) (m:=1) (by decide)
    rintro ⟨T,ts,tg⟩
    exact r' ⟨T,ts,giftMono A _ _ _ sdiff_subset tg⟩
  have zp : Paint A (X ∩ Y) 1 := thin A ori _ _ (Subset.refl _) (m:=1) (by decide) h
  apply paySubset A _ _ _ (paintUnion A _ _ (paintUnion A _ _ xp yp) zp) le_rfl
  intro x hx
  simp only [mem_union,mem_inter,mem_sdiff] at *
  tauto

include ori in
theorem unitPair (W X Y : Finset V) (sx : X ⊆ W) (sy : Y ⊆ W)
    (x : ¬Paint A X 1) (y : ¬Paint A Y 1) (both : ¬Paint A (X ∪ Y) 3) :
    Joint A W X Y 1 1 := by
  by_contra fail
  apply both
  exact three A ori _ _ _ sx sy
    (by by_contra e;exact x (thin A ori _ _ sx (m:=1) (by decide) e))
    (by by_contra e;exact y (thin A ori _ _ sy (m:=1) (by decide) e)) fail

/-- Exactly the free tails which can send an arc to x. -/
def Reach (W : Finset V) (x : V) := W.filter fun y => A y x

/- Donors from an older spine: three disjoint consecutive arcs with
   tails hitting x suffice in the presence of a single offer for y. -/
theorem fromTrack (W : Finset V) (p : Fin c → V) (path : Path A p)
    (x y : V) (hits : Track p (fun q => q∈W ∧ A q x) 4)
    (right : Offers A W (Reach A W y) 1) :
    Joint A W (Reach A W x) (Reach A W y) 1 1 := by
  obtain ⟨k',big,a,b',ai,bi,apart,steps⟩ := hits
  let f : Fin 3 → Fin k' := Fin.castLE (by omega)
  have inj : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val k') e)
  let D : Fin 3 → Finset V := fun i => {p (a (f i)),p (b' (f i))}
  apply crowdedDonors A W _ _ D _ _ right
  · intro i
    obtain ⟨eq,⟨q,arc⟩,r',_⟩ := steps (f i)
    exact ⟨insert_subset q (singleton_subset_iff.mpr r'),
      edgeGift A (mem_filter.mpr ⟨q,arc⟩) (path.2 _ _ eq)
        (fun h => apart _ _ (path.1 h))⟩
  intro i j ne
  have aa : p (a (f i)) ≠ p (a (f j)) := fun e => ne (inj (ai (path.1 e)))
  have bb : p (b' (f i)) ≠ p (b' (f j)) := fun e => ne (inj (bi (path.1 e)))
  have ab (s t) : p (a (f s)) ≠ p (b' (f t)) := fun e => apart _ _ (path.1 e)
  simp [D,aa.symm,bb.symm,ab,Ne.symm (ab i j)]


/-- The entire branch is treated as one set of occupied vertices.
    No reserve condition is required once all the branches are placed. -/
def Packed (W : Finset V) (x : Fin t → V) (d : Fin t → ℕ)
    (I : Finset (Fin t)) (U : Fin t → Finset V) :=
  (∀ i∈I, U i ⊆ W ∧ Gift A (Reach A W (x i)) (d i) (U i)) ∧
  ∀ i∈I, ∀ j∈I, i≠j → Disjoint (U i) (U j)

def Can (W : Finset V) (x : Fin t → V) (d : Fin t → ℕ)
    (I : Finset (Fin t)) := ∃ U, Packed A W x d I U

theorem addStar (W : Finset V) (x : Fin t → V) (d : Fin t → ℕ)
    (I : Finset (Fin t)) (U : Fin t → Finset V) (old : Packed A W x d I U)
    (i : Fin t) (fresh : i∉I) (T : Finset V) (sub : T ⊆ W)
    (g : Gift A (Reach A W (x i)) (d i) T) (dis : Disjoint T (I.biUnion U)) :
    Packed A W x d (insert i I) (Function.update U i T) := by
  let B := Function.update U i T
  have b : B i=T := Function.update_self _ _ _
  have prev (z) (hz : z∈I) : B z=U z :=
    Function.update_of_ne (fun (e : z=i) => fresh (e ▸ hz)) _ _
  have away (z) (hz : z∈I) : Disjoint T (U z) :=
    dis.mono_right fun _ h' => mem_biUnion.mpr ⟨z,hz,h'⟩
  change Packed A W x d (insert i I) B
  constructor
  · intro z hz
    rcases mem_insert.mp hz with rfl|h'
    · rw [b];exact ⟨sub,g⟩
    rw [prev _ h'];exact old.1 _ h'
  intro z hz v hv ne
  rcases mem_insert.mp hz with rfl|h'
  · have v' := (mem_insert.mp hv).resolve_left (Ne.symm ne)
    rw [b,prev _ v'];exact away _ v'
  rw [prev _ h']
  rcases mem_insert.mp hv with rfl|v'
  · rw [b];exact (away _ h').symm
  rw [prev _ v'];exact old.2 _ h' _ v' ne

theorem putTwo (W : Finset V) (x : Fin t → V) (d : Fin t → ℕ)
    (I : Finset (Fin t)) (U : Fin t → Finset V) (old : Packed A W x d I U)
    (i j : Fin t) (ii : i∉I) (jj : j∉I) (ne : i≠j)
    (go : let Z := W \ I.biUnion U
          Joint A Z (Reach A Z (x i)) (Reach A Z (x j)) (d i) (d j)) :
    Can A W x d (insert i (insert j I)) := by
  let Z := W \ I.biUnion U
  obtain ⟨T,ts,H,hs,tg,hg,dis⟩ := go
  have mono (v) : Reach A Z v ⊆ Reach A W v := filter_subset_filter _ sdiff_subset
  have clear (L : Finset V) (hl : L ⊆ Z) : Disjoint L (I.biUnion U) :=
    Finset.disjoint_left.mpr fun _ z p => (mem_sdiff.mp (hl z)).2 p
  have one := addStar A W x d I U old j jj H (hs.trans sdiff_subset)
    (giftMono A _ _ _ (mono _) hg) (clear H hs)
  refine ⟨_,addStar A W x d _ _ one i (by simp [ne,ii]) T (ts.trans sdiff_subset)
    (giftMono A _ _ _ (mono _) tg) ?_⟩
  apply Finset.disjoint_left.mpr
  intro v hv h'
  obtain ⟨a,ha,hv'⟩ := mem_biUnion.mp h'
  rcases mem_insert.mp ha with rfl|ha
  · rw [Function.update_self] at hv'
    exact Finset.disjoint_left.mp dis hv hv'
  rw [Function.update_of_ne (fun (e : a=j) => jj (e ▸ ha))] at hv'
  exact Finset.disjoint_left.mp (clear _ ts) hv (mem_biUnion.mpr ⟨a,ha,hv'⟩)

theorem price (W : Finset V) (x : Fin t → V) (d : Fin t → ℕ)
    (I : Finset (Fin t)) (U : Fin t → Finset V) (old : Packed A W x d I U)
    (bound : ∀ i∈I, d i≤r) :
    (I.biUnion U).card ≤ I.card*(r+1) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ I, (r+1) := Finset.sum_le_sum fun i hi => by
      rw [(old.1 i hi).2.1];exact Nat.add_le_add_right (bound _ hi) _
    _ = _ := by simp

omit [DecidableEq V] in
theorem reachSub (W : Finset V) (x : V) : Reach A W x ⊆ W := filter_subset _ _

theorem reachCut (W K : Finset V) (x : V) :
    Reach A W x \ K = Reach A (W \ K) x := by
  ext y
  simp [Reach];tauto

include ori in
theorem stillRich (W K : Finset V) (x : V)
    (rich : ¬Paint A (Reach A W x) n) (room : m+K.card≤n) :
    ¬Paint A (Reach A (W \ K) x) m := by
  intro p
  rw [← reachCut] at p
  exact rich (afterCost A ori _ K p room)

include ori in
theorem greedy (W : Finset V) (x : Fin t → V) (d : Fin t → ℕ)
    (I : Finset (Fin t)) (pos : ∀ i∈I, 0<d i) (bound : ∀ i∈I, d i≤r)
    (rich : ∀ i∈I, ¬Paint A (Reach A W (x i)) ((I.card-1)*(r+1)+(2*d i-1))) :
    Can A W x d I := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp [Packed]⟩
  | @insert a I ha ih =>
    rw [card_insert_of_notMem ha,Nat.add_sub_cancel] at rich
    have mono : I ⊆ insert a I := subset_insert _ _
    have small (i) (hi : i∈I) := bound i (mono hi)
    have prev (i) (hi : i∈I) : ¬ Paint A (Reach A W (x i)) ((I.card-1)*(r+1)+(2*d i-1)) :=
      fun g => rich i (mono hi) (paySubset A _ _ (Subset.refl _) g
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    obtain ⟨U,old⟩ := ih (fun i hi => pos _ (mono hi)) small prev
    have bill := price A W x d I U old small
    let Z := W \ I.biUnion U
    have good := stillRich A ori W (I.biUnion U) (x a) (m:=2*d a-1)
      (rich a (mem_insert_self _ _)) (by omega)
    have existsOffer : Offers A Z (Reach A Z (x a)) (d a) := by
      by_contra e
      exact good (thin A ori Z _ (reachSub A Z _) (pos a (mem_insert_self _ _)) e)
    obtain ⟨T,ts,g⟩ := existsOffer
    exact ⟨_,addStar A W x d I U old a ha _ (ts.trans sdiff_subset)
      (giftMono A _ _ _ (filter_subset_filter _ sdiff_subset) g)
      (Finset.disjoint_left.mpr fun _ h' e => (mem_sdiff.mp (ts h')).2 e)⟩

/- Every site gets a two-colour discount compared with greedy packing.
   Only one pair has to have high joint chromatic number. -/
include ori in
theorem allUnit (W : Finset V) (x : Fin t → V) (i j : Fin t) (ne : i≠j)
    (rich : ∀ z, ¬Paint A (Reach A W (x z)) (2*t-3))
    (both : ¬Paint A (Reach A W (x i) ∪ Reach A W (x j)) (2*t-1)) :
    Can A W x (fun _ => 1) univ := by
  let I := (univ.erase i).erase j
  have mem : j∈univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have sz : I.card+2=t := by
    have u := card_erase_add_one (mem_univ i)
    rw [card_univ,Fintype.card_fin] at u
    have q := card_erase_add_one mem
    change I.card+1=_ at q
    omega
  have left : i∉I := fun e => (mem_erase.mp (mem_erase.mp e).2).1 rfl
  have right : j∉I := notMem_erase _ _
  have restore : insert i (insert j I) = univ := by
    unfold I;rw [insert_erase mem,insert_erase (mem_univ _)]
  obtain ⟨U,old⟩ := greedy A ori W x (fun _ => 1) I (r:=1)
    (fun _ _ => by decide) (fun _ _ => le_rfl)
    (fun z _ a => rich z (paySubset A _ _ (Subset.refl _) a (by omega)))
  have bill := price A W x _ I U old (r:=1) (fun _ _ => le_rfl)
  let K := I.biUnion U
  let Z := W \ K
  have bound : K.card ≤ I.card*2 := bill
  rw [←restore]
  apply putTwo A W x _ _ _ old i j left right ne
  apply unitPair A ori Z _ _ (reachSub A _ _) (reachSub A _ _)
    (stillRich A ori W K _ (rich i) (by omega)) (stillRich A ori W K _ (rich j) (by omega))
  intro p
  apply both
  apply afterCost A ori _ K (m:=3) _ (by omega)
  rw [union_sdiff_distrib,reachCut,reachCut]
  exact p


/- Ordered families of whole branches. For each site, the intervals
   occupied by its successive offers are strictly separated. Intervals
   for DIFFERENT sites may overlap arbitrarily. -/
def Queue (W : Finset V) (x : Fin t → V) (d : Fin t → ℕ)
    (I : Finset (Fin t)) (rank : V → ℕ) (e : Fin t → ℕ → ℕ)
    (Z : Fin t → ℕ → Finset V) :=
  ∀ i∈I, ∀ j<I.card, Z i j ⊆ W ∧ Gift A (Reach A W (x i)) (d i) (Z i j) ∧
    (∀ v∈Z i j, rank v ≤ e i j) ∧ (∀ k<j, ∀ v∈Z i j, e i k < rank v)

theorem earliest (W : Finset V) (x : Fin t → V) (d : Fin t → ℕ)
    (I : Finset (Fin t)) (rank : V → ℕ) (e : Fin t → ℕ → ℕ)
    (Z : Fin t → ℕ → Finset V) (q : Queue A W x d I rank e Z) : Can A W x d I := by
  induction I using Finset.strongInductionOn generalizing W e Z with
  | _ I ih =>
    by_cases ne : I.Nonempty
    · obtain ⟨i,ii,least⟩ := I.exists_min_image (fun z => e z 0) ne
      have sz := card_erase_add_one ii
      let R := W.filter fun v => e i 0 < rank v
      let e' := fun z j => e z (j+1)
      let Z' := fun z j => Z z (j+1)
      have next : Queue A R x d (I.erase i) rank e' Z' := by
        intro z hz j hj
        have zI := (mem_erase.mp hz).2
        obtain ⟨sub,g,up,lo⟩ := q z zI (j+1) (by omega)
        have incl : Z z (j+1) ⊆ R := fun v hv =>
          mem_filter.mpr ⟨sub hv,lt_of_le_of_lt (least z zI) (lo 0 (by omega) v hv)⟩
        obtain ⟨s',y,ys,yr,hits⟩ := g
        exact ⟨incl,⟨s',y,ys,mem_filter.mpr ⟨incl ys,(mem_filter.mp yr).2⟩,hits⟩,up,
          fun k hk => lo (k+1) (by omega)⟩
      obtain ⟨U,ok⟩ := ih (I.erase i) (erase_ssubset ii) R e' Z' next
      have sub : R ⊆ W := filter_subset _ _
      have old : Packed A W x d (I.erase i) U :=
        ⟨fun z hz => ⟨(ok.1 z hz).1.trans sub,
          giftMono A _ _ _ (filter_subset_filter _ sub) (ok.1 z hz).2⟩,ok.2⟩
      obtain ⟨s',g,up,_⟩ := q i ii 0 (card_pos.mpr ne)
      have dis : Disjoint (Z i 0) ((I.erase i).biUnion U) := by
        apply Finset.disjoint_left.mpr
        intro v h' hv
        obtain ⟨z,hz,hh⟩ := mem_biUnion.mp hv
        exact (up _ h').not_gt (mem_filter.mp ((ok.1 z hz).1 hh)).2
      have pack := addStar A W x d _ _ old i (notMem_erase _ _) _ s' g dis
      rw [insert_erase ii] at pack
      exact ⟨_,pack⟩
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨fun _ => ∅,by simp [Packed]⟩

/-- The head of every old arc is kept as a private leaf. Only
    its tail must reach the new site. -/
def Links (W : Finset V) (p : Fin c → V) (x : V) (n : ℕ) :=
  ∃ a b' : ℕ → Fin c, (∀ i<n, (a i).val+1=(b' i).val ∧
    p (a i)∈W ∧ p (b' i)∈W ∧ A (p (a i)) x) ∧
    ∀ i<n, ∀ j < i, (b' j).val < (a i).val

theorem fromPath (W : Finset V) (p : Fin c → V) (path : Path A p)
    (x : Fin t → V) (I : Finset (Fin t)) (links : ∀ z∈I, Links A W p (x z) I.card) :
    Can A W x (fun _ => 1) I := by
  classical
  by_cases ne : I.Nonempty
  · obtain ⟨z,hz⟩ := ne
    obtain ⟨a0,_,_⟩ := links z hz
    have aux (i : Fin t) : ∃ a b' : ℕ → Fin c, i∈I →
        (∀ j<I.card, (a j).val+1=(b' j).val ∧ p (a j)∈W ∧ p (b' j)∈W ∧ A (p (a j)) (x i)) ∧
        ∀ j<I.card, ∀ k<j, (b' k).val < (a j).val := by
      by_cases hi : i∈I
      · obtain ⟨a,b',ok⟩ := links i hi
        exact ⟨a,b',fun _ => ok⟩
      exact ⟨a0,a0,fun h => False.elim (hi h)⟩
    choose a b' hh using aux
    let rank := fun v => if h : ∃ i,p i=v then h.choose.val else 0
    have atP (i) : rank (p i) = i.val := by
      have e : ∃ j,p j=p i := ⟨i,rfl⟩
      simp only [rank,dif_pos e]
      exact congrArg Fin.val (path.1 e.choose_spec)
    apply earliest A W x (fun _ => 1) I rank (fun i j => (b' i j).val)
      (fun i j => {p (a i j),p (b' i j)})
    intro i hi j hj
    obtain ⟨eq,aw,bw,send⟩ := (hh i hi).1 j hj
    have diff : p (a i j) ≠ p (b' i j) := by
      intro e
      have := congrArg Fin.val (path.1 e)
      omega
    refine ⟨insert_subset aw (singleton_subset_iff.mpr bw),edgeGift A
      (mem_filter.mpr ⟨aw,send⟩) (path.2 _ _ eq) diff,?_,?_⟩
    · intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl <;> simp only [atP] <;> omega
    intro k hk v hv
    have := (hh i hi).2 j hj k hk
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl <;> simp only [atP] <;> omega
  rw [not_nonempty_iff_eq_empty.mp ne]
  exact ⟨fun _ => ∅,by simp [Packed]⟩

variable [Fintype V]

def Duties (w : Fin b → Fin t) (z : Fin t) :=
  (univ.filter fun i => w i=z).card

def Rest (p : Fin c → V) (f : Fin l → V) := univ \ (univ.image p ∪ univ.image f)

def Ends (p : Fin c → V) (u : Fin l → Fin c) (f : Fin l → V) :=
  Function.Injective f ∧ ∀ i, f i∉univ.image p ∧ A (f i) (p (u i))

theorem realize (p : Fin c → V) (path : Path A p) (a : Fin t → Fin c)
    (u : Fin l → Fin c) (w : Fin b → Fin t) (f : Fin l → V) (plain : Ends A p u f)
    (ok : Can A (Rest p f) (p ∘ a) (Duties w) univ) :
    Placed A a u w := by
  obtain ⟨U,valid,apart⟩ := ok
  let W := Rest p f
  have sub (z) : U z ⊆ W := (valid z (mem_univ _)).1
  have free (z) {x} (h : x∈U z) : x∉univ.image p ∪ univ.image f := (mem_sdiff.mp (sub z h)).2
  have parts (z) := (valid z (mem_univ _)).2.2
  choose y yy yx ya using parts
  have different {i j} {x} (h : x∈U i) (e : x∈U j) : i=j := by
    by_contra ne
    exact Finset.disjoint_left.mp (apart _ (mem_univ _) _ (mem_univ _) ne) h e
  let g : Branch t l → V := Sum.elim y f
  have guardF (z) {x} (h : x∈U z) (j) : f j≠x := fun e =>
    free z h (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,e⟩))
  have parents : Parents A univ (univ.image p) (p ∘ Sum.elim a u) g := by
    refine ⟨?_,?_,fun _ => mem_univ _⟩
    · rintro (i|i) (j|j) eq
      · exact congrArg Sum.inl (different (yy i) (show y i∈U j by rw [show y i=y j from eq];exact yy j))
      · exact False.elim (guardF _ (yy i) j eq.symm)
      · exact False.elim (guardF _ (yy j) i eq)
      exact congrArg Sum.inr (plain.1 eq)
    rintro (z|i)
    · exact ⟨fun h => free z (yy z) (mem_union_left _ h),(mem_filter.mp (yx z)).2⟩
    exact plain.2 i
  apply finish A univ p path a u w
  refine ⟨g,parents,?_⟩
  intro J _
  let F := fun z => (U z).erase (y z)
  have count (z) : (J.filter fun i => w i=z).card ≤ (F z).card := by
    have a1 := card_erase_add_one (yy z)
    have a2 := (valid z (mem_univ _)).2.1
    have b1 := card_le_card (filter_subset_filter (fun i => w i=z) (subset_univ J))
    change _ ≤ Duties w z at b1
    unfold F;omega
  have size : J.card ≤ ∑ z ∈ J.image w, (F z).card := by
    have q := sum_fiberwise J w (fun _ => (1:ℕ))
    simp at q
    rw [← q,← sum_subset (subset_univ (J.image w)) (f:=fun z => (J.filter fun i => w i=z).card)
      (by intro z _ hz;exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi =>
        hz (mem_image.mpr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)))]
    exact sum_le_sum fun z _ => count z
  have sep : (↑(J.image w) : Set (Fin t)).PairwiseDisjoint F := by
    intro i _ j _ ne
    exact (apart i (mem_univ _) j (mem_univ _) ne).mono (erase_subset _ _) (erase_subset _ _)
  rw [←card_biUnion sep] at size
  apply size.trans
  apply card_le_card
  intro x hx
  obtain ⟨z,hz,hf⟩ := mem_biUnion.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨ne,mem⟩ := mem_erase.mp hf
  refine mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ya _ _ mem ne⟩,?_⟩⟩
  intro bad
  rcases mem_union.mp bad with inP|inG
  · exact free _ mem (mem_union_left _ inP)
  obtain ⟨j,_,eq⟩ := mem_image.mp inG
  rcases j with z|j
  · change y z=x at eq
    have eq' := different (yy z) (show y z∈U (w i) by rw [eq];exact mem)
    exact ne (eq' ▸ eq.symm)
  exact guardF _ mem _ eq


omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem ones (w : Fin t → Fin t) (onto : Function.Surjective w) :
    Duties w = fun _ => 1 := by
  funext z
  obtain ⟨a,az⟩ := onto z
  have inj := ((Fintype.bijective_iff_surjective_and_card w).mpr ⟨onto,rfl⟩).1
  have eq : (univ.filter fun i => w i=z)={a} := by ext i; simp [← az,inj.eq_iff]
  unfold Duties
  rw [eq,card_singleton]

/-- A usable old arc is counted by its tail. Both endpoints must be
    available. A single cross-arc is needed from its tail. -/
def Senders (W : Finset V) (p : Fin c → V) (x : V) :=
  univ.filter fun i => p i∈W ∧ A (p i) x ∧ ∃ j : Fin c, i.val+1=j.val ∧ p j∈W

omit [Fintype V] in
theorem extractLinks (W : Finset V) (p : Fin c → V) (x : V)
    (I : Finset (Fin c)) (sub : I ⊆ Senders A W p x)
    (room : 2*n≤I.card+1) (live : 0<n) :
    ∃ a b' : ℕ → Fin c, (∀ j<n, a j∈I ∧ (a j).val+1=(b' j).val ∧ p (b' j)∈W) ∧
      ∀ j<n, ∀ k<j, (b' k).val < (a j).val := by
  induction n generalizing I with
  | zero => omega
  | succ n ih =>
    obtain ⟨i,ii,least⟩ := I.exists_min_image Fin.val (card_pos.mp (by omega))
    obtain ⟨_,_,j,ij,wj⟩ := (mem_filter.mp (sub ii)).2
    by_cases pos : 0<n
    · let J := (I.erase i).erase j
      have into : J ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
      have sz : 2*n≤J.card+1 := by
        have := card_erase_add_one ii
        unfold J
        rw [card_erase_eq_ite];split <;> omega
      obtain ⟨a,b',together,seq⟩ := ih J (into.trans sub) sz pos
      refine ⟨(fun z => Nat.casesOn (motive:=fun _ => Fin c) z i a),(fun z => Nat.casesOn (motive:=fun _ => Fin c) z j b'),?_,?_⟩
      · rintro (_|q) hq
        · exact ⟨ii,ij,wj⟩
        obtain ⟨aa,bb⟩ := together q (by omega)
        exact ⟨into aa,bb⟩
      rintro (_|q) hq k hk
      · omega
      cases k with
      | zero =>
        have mem := (together q (by omega)).1
        have low := least _ (into mem)
        have one := (mem_erase.mp mem).1
        have two := (mem_erase.mp (mem_erase.mp mem).2).1
        change j.val < (a q).val
        omega
      | succ k => exact seq q (by omega) k (by omega)
    refine ⟨fun _ => i,fun _ => j,fun _ _ => ⟨ii,ij,wj⟩,?_⟩
    intro z hz k hk
    omega

omit [Fintype V] in
theorem linksOfCount (W : Finset V) (p : Fin c → V) (x : V)
    (room : 2*n≤(Senders A W p x).card+1) (live : 0<n) : Links A W p x n := by
  obtain ⟨a,b',data,seq⟩ := extractLinks A W p x _ (Subset.refl _) room live
  refine ⟨a,b',?_,seq⟩
  intro i hi
  obtain ⟨ai,eq,hit⟩ := data i hi
  obtain ⟨free,arc,_⟩ := (mem_filter.mp ai).2
  exact ⟨eq,free,hit,arc⟩

/- A repair of TWO specified branches. Every other branch is kept.
   p is the old path, q is the receiving path. The loads of the frozen
   branches can be arbitrary. -/
theorem repair (p : Fin n → V) (earlier : Path A p)
    (q : Fin c → V) (later : Path A q) (a : Fin t → Fin c) (u : Fin l → Fin c)
    (w : Fin b → Fin t) (f : Fin l → V) (plain : Ends A q u f)
    (i j : Fin t) (ne : i≠j) (one : Duties w i=1) (two : Duties w j=1)
    (U : Fin t → Finset V)
    (others : Packed A (Rest q f) (q ∘ a) (Duties w) ((univ.erase i).erase j) U)
    (links : let W := Rest q f \ ((univ.erase i).erase j).biUnion U
             Links A W p (q (a i)) 2 ∧ Links A W p (q (a j)) 2) :
    Placed A a u w := by
  let I := (univ.erase i).erase j
  let Z := Rest q f \ I.biUnion U
  let J : Finset (Fin t) := {i,j}
  have sz : J.card=2 := by simp [J,ne]
  have hits (z) (hz : z∈J) : Links A Z p ((q ∘ a) z) J.card := by
    rw [sz]
    rcases mem_insert.mp hz with rfl|mem
    · exact links.1
    rw [mem_singleton.mp mem];exact links.2
  obtain ⟨D,valid,apart⟩ := fromPath A Z p earlier _ J hits
  have hi : i∈J := by simp [J]
  have hj : j∈J := by simp [J]
  have mem : j∈univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have eq : insert i (insert j I)=univ := by
    unfold I;rw [insert_erase mem,insert_erase (mem_univ _)]
  apply realize A q later a u w f plain
  rw [←eq]
  apply putTwo A _ _ _ _ _ others i j (fun e => (mem_erase.mp (mem_erase.mp e).2).1 rfl)
    (notMem_erase _ _) ne
  change Joint A Z _ _ _ _
  rw [one,two]
  exact ⟨D i,(valid i hi).1,D j,(valid j hj).1,(valid i hi).2,(valid j hj).2,apart _ hi _ hj ne⟩

theorem transplant (p : Fin n → V) (earlier : Path A p)
    (q : Fin c → V) (later : Path A q) (a : Fin t → Fin c) (u : Fin l → Fin c)
    (w : Fin t → Fin t) (onto : Function.Surjective w) (f : Fin l → V) (plain : Ends A q u f)
    (links : ∀ i, Links A (Rest q f) p (q (a i)) t) :
    Placed A a u w := by
  apply realize A q later a u w f plain
  rw [ones w onto]
  apply fromPath A _ p earlier
  intro i _
  rw [card_univ,Fintype.card_fin]
  exact links i

include ori in
theorem richCopy (q : Fin c → V) (later : Path A q) (a : Fin t → Fin c) (u : Fin l → Fin c)
    (w : Fin t → Fin t) (onto : Function.Surjective w) (f : Fin l → V) (plain : Ends A q u f)
    (i j : Fin t) (ne : i ≠ j)
    (rich : ∀ z, ¬Paint A (Reach A (Rest q f) (q (a z))) (2*t-3))
    (both : ¬Paint A (Reach A (Rest q f) (q (a i)) ∪ Reach A (Rest q f) (q (a j))) (2*t-1)) :
    Placed A a u w := by
  apply realize A q later a u w f plain
  rw [ones w onto]
  exact allUnit A ori _ _ i j ne rich both


/- At the boundary of the counting test we obtain rigidity. If every
   site has at least 2t-2 usable tails, failure forces IDENTICAL lists.
   This argument uses the same old path for every target. -/
omit [Fintype V] in
theorem pivot (p : Fin n → V) (path : Path A p) (W : Finset V)
    (x : Fin t → V) (I : Finset (Fin t)) (i : Fin t) (hi : i∈I)
    (a b' : Fin n) (ab : a.val+1=b'.val) (aw : p a∈W) (bw : p b'∈W)
    (ax : A (p a) (x i))
    (tail : Can A (W \ {p a,p b'}) x (fun _ => 1) (I.erase i)) :
    Can A W x (fun _ => 1) I := by
  obtain ⟨U,good,apart⟩ := tail
  have old : Packed A W x (fun _ => 1) (I.erase i) U :=
    ⟨fun z hz => ⟨(good _ hz).1.trans sdiff_subset,
      giftMono A _ _ _ (filter_subset_filter _ sdiff_subset) (good _ hz).2⟩,apart⟩
  have ne : p a≠p b' := by
    intro e
    have := path.1 e
    omega
  have off : Disjoint ({p a,p b'} : Finset V) ((I.erase i).biUnion U) := by
    apply Finset.disjoint_left.mpr
    intro v hv h'
    obtain ⟨z,hz,hv'⟩ := mem_biUnion.mp h'
    exact (mem_sdiff.mp ((good _ hz).1 hv')).2 hv
  have done' := addStar A W x _ _ _ old i (notMem_erase _ _) _
    (insert_subset aw (singleton_subset_iff.mpr bw))
    (edgeGift A (mem_filter.mpr ⟨aw,ax⟩) (path.2 _ _ ab) ne) off
  rw [insert_erase hi] at done'
  exact ⟨_,done'⟩

omit [Fintype V] in
theorem removeFirst (p : Fin n → V) (path : Path A p) (W : Finset V) (z : V)
    (a b' : Fin n) (ab : a.val+1=b'.val)
    (early : ∀ q∈Senders A W p z, a.val≤q.val) :
    Senders A (W \ {p a,p b'}) p z = Senders A W p z \ {a,b'} := by
  ext q
  constructor
  · intro h'
    obtain ⟨qW,arc,j,eq,wj⟩ := (mem_filter.mp h').2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp qW).1,arc,
      j,eq,(mem_sdiff.mp wj).1⟩,?_⟩
    intro h'
    apply (mem_sdiff.mp qW).2
    rcases mem_insert.mp h' with rfl|m'
    · exact mem_insert_self _ _
    rw [mem_singleton.mp m'];simp
  intro h'
  obtain ⟨old,off⟩ := mem_sdiff.mp h'
  obtain ⟨qw,arc,j,eq,jw⟩ := (mem_filter.mp old).2
  have lo := early q old
  simp only [mem_insert,mem_singleton,not_or] at off
  have qn : q ≠ a := off.1
  have qn' : q ≠ b' := off.2
  have fresh (i : Fin n) (ia : i≠a) (ib : i≠b') : p i∉({p a,p b'} : Finset V) := by
    simp [path.1.eq_iff,ia,ib]
  exact mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨qw,fresh q qn qn'⟩,
    arc,j,eq,mem_sdiff.mpr ⟨jw,fresh j (by omega) (by omega)⟩⟩

omit [Fintype V] [DecidableRel A] [DecidableEq V] in
theorem restorePair (S : Finset (Fin n)) (a b' : Fin n) (ne : a≠b')
    (low : m+2≤S.card) (sz : (S \ {a,b'}).card=m) :
    S.card=m+2 ∧ S=insert a (insert b' (S \ {a,b'})) := by
  let T := insert a (insert b' (S \ {a,b'}))
  have sub : S ⊆ T := by
    intro z hz
    simp [T,hz];tauto
  have cap : T.card=m+2 := by
    unfold T
    rw [card_insert_of_notMem (by simp [ne]),card_insert_of_notMem (by simp),sz]
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨by rw [eq,cap],eq⟩

omit [Fintype V] in
theorem rigid (p : Fin n → V) (path : Path A p) (W : Finset V)
    (x : Fin t → V) (I : Finset (Fin t))
    (many : ∀ i∈I, 2*I.card-2 ≤ (Senders A W p (x i)).card)
    (fail : ¬Can A W x (fun _ => 1) I) :
    ∃ S : Finset (Fin n), S.card=2*I.card-2 ∧ ∀ i∈I, Senders A W p (x i)=S := by
  induction I using Finset.strongInductionOn generalizing W with
  | _ I ih =>
    by_cases big : 1<I.card
    · let L := fun i => Senders A W p (x i)
      obtain ⟨z,hz,y,hy,zy⟩ := one_lt_card.mp big
      have ne : (I.biUnion L).Nonempty := by
        obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (L z).card from lt_of_lt_of_le (by omega) (many z hz))
        exact ⟨j,mem_biUnion.mpr ⟨z,hz,hj⟩⟩
      obtain ⟨a,ha,earliest'⟩ := (I.biUnion L).exists_min_image Fin.val ne
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
      obtain ⟨aw,_,b',ab,bw⟩ := (mem_filter.mp hit).2
      have diff : a≠b' := by omega
      let R := W \ {p a,p b'}
      let M := fun k => Senders A R p (x k)
      have cut (k) (hk : k∈I) : M k = L k \ {a,b'} :=
        removeFirst A p path W _ _ _ ab fun q hq => earliest' _ (mem_biUnion.mpr ⟨k,hk,hq⟩)
      have low (k) (hk : k∈I) : 2*I.card-4 ≤ (M k).card := by
        rw [cut k hk]
        have sz := card_union_add_card_inter (L k) ({a,b'} : Finset (Fin n))
        have sm : ({a,b'} : Finset (Fin n)).card=2 := by simp [diff]
        have le : (L k ∩ {a,b'}).card ≤ 2 := (card_le_card inter_subset_right).trans sm.le
        have e := card_sdiff_add_card_eq_card (show L k ∩ {a,b'} ⊆ L k from inter_subset_left)
        rw [show L k \ (L k ∩ {a,b'})=L k \ {a,b'} by ext;simp] at e
        have l0 : 2*I.card-2≤(L k).card := many k hk
        omega
      have step (u) (hu : u∈I) (ax : a∈L u) :
          ∃ S : Finset (Fin n), S.card=2*I.card-2 ∧ a∈S ∧ b'∈S ∧
          ∀ k∈I, k≠u → L k=S := by
        have sz := card_erase_add_one hu
        have no : ¬Can A R x (fun _ => 1) (I.erase u) :=
          fun h' => fail (pivot A _ path W x I u hu _ _ ab aw bw (mem_filter.mp ax).2.2.1 h')
        obtain ⟨D,ct,eq⟩ := ih (I.erase u) (erase_ssubset hu) R (fun k hk =>
          le_trans (by omega) (low k (mem_erase.mp hk).2)) no
        refine ⟨insert a (insert b' D),?_,mem_insert_self _ _,by simp,?_⟩
        · have ds : a∉D ∧ b'∉D := by
            obtain ⟨k,hk⟩ := card_pos.mp (show 0<(I.erase u).card by omega)
            rw [←eq k hk,show Senders A R p (x k) = _ from cut k (mem_erase.mp hk).2]
            simp
          rw [card_insert_of_notMem (by simp [ds.1,diff]),card_insert_of_notMem ds.2]
          omega
        intro k hk ku
        have s : L k \ {a,b'}=D := (cut k hk).symm.trans (eq k (mem_erase.mpr ⟨ku,hk⟩))
        have l0 : 2*I.card-2≤(L k).card := many k hk
        rw [←s]
        exact (restorePair (L k) _ _ diff (m:=2*I.card-4) (by omega) (by rw [s];omega)).2
      obtain ⟨S,sz,sa,sb,eq⟩ := step i hi hit
      have all (k) (hk : k∈I) : a∈L k := by
        by_cases ki : k=i
        · exact ki.symm ▸ hit
        rw [eq k hk ki];exact sa
      obtain ⟨j,hj,ji⟩ : ∃ j∈I,j≠i :=
        if h' : z=i then ⟨y,hy,h' ▸ zy.symm⟩ else ⟨z,hz,h'⟩
      obtain ⟨T,ts,ta,tb,eq'⟩ := step j hj (all j hj)
      have same : T=S := by
        by_cases h' : ((I.erase i).erase j).Nonempty
        · obtain ⟨k,hk⟩ := h'
          obtain ⟨kj,kk⟩ := mem_erase.mp hk
          obtain ⟨ki,ki'⟩ := mem_erase.mp kk
          exact (eq' k ki' kj).symm.trans (eq k ki' ki)
        have a1 := card_erase_add_one hi
        have a2 := card_erase_add_one (show j∈I.erase i from mem_erase.mpr ⟨ji,hj⟩)
        rw [not_nonempty_iff_eq_empty.mp h',card_empty] at a2
        have small : I.card=2 := by omega
        have ct : ({a,b'} : Finset (Fin n)).card=2 := by simp [diff]
        have et : ({a,b'} : Finset (Fin n))=T := eq_of_subset_of_card_le
          (insert_subset ta (singleton_subset_iff.mpr tb)) (by omega)
        have es : ({a,b'} : Finset (Fin n))=S := eq_of_subset_of_card_le
          (insert_subset sa (singleton_subset_iff.mpr sb)) (by omega)
        exact et.symm.trans es
      refine ⟨S,sz,fun k hk => ?_⟩
      by_cases h' : k=i
      · subst k;exact (eq' i hi ji.symm).trans same
      exact eq k hk h'
    by_cases ne : I.Nonempty
    · have one : I.card=1 := by have := card_pos.mpr ne;omega
      obtain ⟨z,hz⟩ := ne
      have single : I={z} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hz)
        (by rw [one,card_singleton])).symm
      have zero : (Senders A W p (x z)).card=0 := by
        by_contra! wrong
        apply fail
        apply fromPath A W p path
        intro i mem
        rw [single,mem_singleton] at mem
        subst i
        exact linksOfCount A _ _ _ (by omega) (by omega)
      refine ⟨∅,by rw [one];rfl,fun i mem => ?_⟩
      rw [single,mem_singleton] at mem
      subst i;exact card_eq_zero.mp zero
    have empty := not_nonempty_iff_eq_empty.mp ne
    exact False.elim (fail ⟨fun _ => ∅,by simp [empty,Packed]⟩)


/- A third path can supply an extra leaf. At equality the earliest
   usable tail can be left out of a packing of any t-1 branches. Thus
   every one of its free outputs has to lie in those 2t-2 vertices. -/
include ori in
omit [Fintype V] in
theorem tightFirst (p : Fin n → V) (path : Path A p) (W : Finset V)
    (x : Fin t → V) (ht : 1<t)
    (fail : ¬Can A W x (fun _ => 1) univ)
    (S : Finset (Fin n)) (ct : S.card=2*t-2) (eq : ∀ i, Senders A W p (x i)=S) :
    ∃ a∈S, (∀ j∈S, a.val≤j.val) ∧ ∀ i : Fin t,
      ∃ U, let I := univ.erase i
           Packed A ((W ∩ univ.image p).erase (p a)) x (fun _ => 1) I U ∧
           out A W (p a) ⊆ I.biUnion U ∧ (I.biUnion U).card ≤ 2*t-2 := by
  obtain ⟨a,ha,lo⟩ := S.exists_min_image Fin.val (card_pos.mp (by omega))
  refine ⟨a,ha,lo,fun i => ?_⟩
  let I := univ.erase i
  have size : I.card+1=t := by simpa [I] using card_erase_add_one (mem_univ i)
  let R := (W ∩ univ.image p).erase (p a)
  have hits (z) (_ : z∈I) : Links A R p (x z) I.card := by
    have sub : S.erase a ⊆ Senders A R p (x z) := by
      intro b' e
      obtain ⟨ne,bs⟩ := mem_erase.mp e
      have low := lo _ bs
      obtain ⟨bW,arc,j,ab,jw⟩ := (mem_filter.mp (show b'∈Senders A W p (x z) from
        (eq z).symm ▸ bs)).2
      exact mem_filter.mpr ⟨mem_univ _,mem_erase.mpr ⟨path.1.ne ne,mem_inter.mpr ⟨bW,mem_image_of_mem _ (mem_univ _)⟩⟩,
        arc,j,ab,mem_erase.mpr ⟨path.1.ne (by omega),mem_inter.mpr ⟨jw,mem_image_of_mem _ (mem_univ _)⟩⟩⟩
    have := card_le_card sub
    have := card_erase_add_one ha
    exact linksOfCount A R p _ (by omega) (by omega)
  obtain ⟨U,good⟩ := fromPath A R p path x I hits
  have bill := price A _ _ _ _ _ good (r:=1) (fun _ _ => le_rfl)
  refine ⟨U,good,?_,by change (I.biUnion U).card ≤ _;omega⟩
  have rwSub : R ⊆ W := (erase_subset _ _).trans inter_subset_left
  have old : Packed A W x (fun _ => 1) I U :=
    ⟨fun z hz => ⟨(good.1 z hz).1.trans rwSub,
      giftMono A _ _ _ (filter_subset_filter _ rwSub) (good.1 z hz).2⟩,good.2⟩
  have free : p a ∉ I.biUnion U := by
    intro mem
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp mem
    exact (mem_erase.mp ((good.1 z hz).1 h)).1 rfl
  have now : a∈Senders A W p (x i) := by rw [eq];exact ha
  obtain ⟨aw,ax,_⟩ := (mem_filter.mp now).2
  intro y hy
  obtain ⟨yw,ay⟩ := mem_filter.mp hy
  by_contra miss
  have neq : p a≠y := by rintro rfl;exact ori _ _ ay ay
  have added := addStar A W x _ I U old i (notMem_erase _ _) _
    (insert_subset aw (singleton_subset_iff.mpr yw))
    (edgeGift A (mem_filter.mpr ⟨aw,ax⟩) ay neq)
    (disjoint_insert_left.mpr ⟨free,disjoint_singleton_left.mpr miss⟩)
  unfold I at added
  rw [insert_erase (mem_univ _)] at added
  exact fail ⟨_,added⟩

/-- A necessary restriction on the arcs from an earlier path p into
    the private sites of q, after paying for the direct leaves f. -/
def Scarce (p : Fin n → V) (q : Fin c → V) (a : Fin t → Fin c) (f : Fin l → V) :=
  let W := Rest q f
  let x := q ∘ a
  (∃ z, (Senders A W p (x z)).card < 2*t-2) ∨
  ∃ S : Finset (Fin n), S.card=2*t-2 ∧ (∀ z, Senders A W p (x z)=S) ∧
    ∃ v∈S, (∀ j∈S,v.val≤j.val) ∧ (out A W (p v)).card ≤ 2*t-2 ∧
      out A W (p v) ⊆ univ.image p ∧
      ∀ i : Fin t, ∃ U, let I := univ.erase i
        Packed A ((W ∩ univ.image p).erase (p v)) x (fun _ => 1) I U ∧ out A W (p v) ⊆ I.biUnion U

include ori in
theorem crossing (p : Fin n → V) (earlier : Path A p)
    (q : Fin c → V) (later : Path A q) (a : Fin t → Fin c) (u : Fin l → Fin c)
    (w : Fin t → Fin t) (onto : Function.Surjective w) (f : Fin l → V) (plain : Ends A q u f)
    (ht : 1<t) (fail : ¬Placed A a u w) : Scarce A p q a f := by
  let W := Rest q f
  let x := q ∘ a
  have no : ¬Can A W x (fun _ => 1) univ := by
    intro ok
    apply fail
    apply realize A q later a u w f plain
    rw [ones w onto];exact ok
  by_cases small : ∃ z, (Senders A W p (x z)).card < 2*t-2
  · exact .inl small
  push Not at small
  obtain ⟨S,ct,eq⟩ := rigid A p earlier W x univ (fun z _ => by
    rw [card_univ,Fintype.card_fin];exact small z) no
  rw [card_univ,Fintype.card_fin] at ct
  have same (z) := eq z (mem_univ _)
  obtain ⟨v,hv,lo,all⟩ := tightFirst A ori p earlier W x ht no S ct same
  obtain ⟨U,uok,sub,sz⟩ := all ⟨0,by omega⟩
  refine .inr ⟨S,ct,same,v,hv,lo,(card_le_card sub).trans sz,?_,fun i => ?_⟩
  · intro z hz
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp (sub hz)
    exact (mem_inter.mp (mem_erase.mp ((uok.1 i hi).1 mem)).2).2
  obtain ⟨D,good,cover,_⟩ := all i
  exact ⟨D,good,cover⟩


/- A simultaneous switch with arbitrary private loads and arbitrary
   donors. This is also a certificate when the two old parents trade
   places or either old parent is reused as a leaf. -/
theorem repairUnequal (q : Fin c → V) (later : Path A q) (a : Fin t → Fin c)
    (u : Fin l → Fin c) (w : Fin b → Fin t) (f : Fin l → V) (plain : Ends A q u f)
    (i j : Fin t) (ne : i≠j) (U : Fin t → Finset V)
    (others : Packed A (Rest q f) (q ∘ a) (Duties w) ((univ.erase i).erase j) U)
    (x y : V) (xy : x≠y) (h1 : A x (q (a i))) (h2 : A y (q (a j)))
    (L R : Finset V)
    (fresh : let Z := Rest q f \ ((univ.erase i).erase j).biUnion U
             x∈Z ∧ y∈Z ∧ L ⊆ Z \ {x,y} ∧ R ⊆ Z \ {x,y})
    (ll : ∀ z∈L, A x z) (rr : ∀ z∈R, A y z)
    (one : Duties w i ≤ L.card) (two : Duties w j ≤ R.card)
    (both : Duties w i + Duties w j ≤ (L ∪ R).card) :
    Placed A a u w := by
  let I := (univ.erase i).erase j
  have m' : j∈univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have eq : insert i (insert j I)=univ := by unfold I;rw [insert_erase m',insert_erase (mem_univ _)]
  apply realize A q later a u w f plain
  rw [←eq]
  apply putTwo A _ _ _ _ _ others i j (fun e => (mem_erase.mp (mem_erase.mp e).2).1 rfl)
    (notMem_erase _ _) ne
  obtain ⟨xw,yw,ls,rs⟩ := fresh
  exact twoParents A _ _ _ x y xw yw xy (mem_filter.mpr ⟨xw,h1⟩)
    (mem_filter.mpr ⟨yw,h2⟩) L R ls rs ll rr one two both

def Restrictions (p q : Fin c → V) (a : Fin t → Fin c) (u : Fin l → Fin c) :=
  ∀ f, Ends A q u f →
    Scarce A p q a f ∧
    (let X := fun z => Reach A (Rest q f) (q (a z))
     (∃ z, Paint A (X z) (2*t-3)) ∨ ∀ i j, i≠j → Paint A (X i ∪ X j) (2*t-1))

include ori in
theorem limits (p q : Fin c → V) (earlier : Path A p) (later : Path A q)
    (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin t → Fin t)
    (onto : Function.Surjective w) (ht : 1<t) (miss : ¬Placed A a u w) :
    Restrictions A p q a u := by
  intro f plain
  refine ⟨crossing A ori _ earlier _ later a u w onto f plain ht miss,?_⟩
  dsimp only
  by_cases small : ∃ z, Paint A (Reach A (Rest q f) (q (a z))) (2*t-3)
  · exact .inl small
  push Not at small
  right
  intro i j ne
  by_contra bad
  exact miss (richCopy A ori q later a u w onto f plain i j ne small bad)

/- The actual series from B317. In fact the restrictions hold in BOTH
   directions, despite freshness being only a forward statement. -/
theorem crossedSeries (D : Digraph V) (ht : 1<t) {sep : Bool}
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l t sep T)
    (miss : ¬ContainsSubdigraph D T)
    (allowed : n≤budget t sep) (small : n<t) :
    ∃ (E : Digraph V) (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c)
      (w : Fin t → Fin t) (iso : Fin k ≃ Tree c t l t) (L : List (Frame V c)),
      (∀ x y, E.Adj x y → ¬ E.Adj y x) ∧
      (∀ x y, E.Adj x y → D.Adj y x) ∧ (sep=true → Function.Injective a) ∧
      Function.Surjective w ∧ (∀ x y,T.Adj x y → Edge a u w (iso y) (iso x)) ∧
      L.length=n+1 ∧
      Record E.Adj F a u w (min c ((c+(budget t sep-n)+1)/2)) (budget t sep-n)
        (2*t-1-2*1*n) L ∧
      L.Pairwise (fun x y => Fresh x y ∧ Restrictions E.Adj x.p y.p a u ∧
                                         Restrictions E.Adj y.p x.p a u) := by
  classical
  obtain ⟨E,asym,sub,_,iso,a,u,w,inj,onto,arcs,play,_⟩ :=
    forced D (by omega) chi T shape miss
  have no : ¬Placed E.Adj a u w := by
    rintro ⟨g,gi,ga⟩
    exact miss ⟨g ∘ iso,gi.comp iso.injective,fun x y ar => sub _ _ (ga _ _ (arcs _ _ ar))⟩
  obtain ⟨F,_,go⟩ := play n allowed
  have unit : Load w 1 := by simpa using loadLimit w onto
  obtain ⟨L,len,ok⟩ := go n 1 le_rfl (by decide) unit (by omega)
  refine ⟨E,F,a,u,w,iso,L,asym,sub,inj,onto,arcs,len,ok,?_⟩
  have paths (v) (hv : v∈L) : Path E.Adj v.p := by
    obtain ⟨_,_,_,_,_,ev,_⟩ := ok.2 _ hv
    exact ev.1
  apply List.pairwise_iff_get.mpr
  intro i j lt
  have p1 := paths _ (List.get_mem L i)
  have p2 := paths _ (List.get_mem L j)
  exact ⟨List.pairwise_iff_get.mp ok.1 i j lt,
    limits E.Adj asym _ _ p1 p2 a u w onto ht no,
    limits E.Adj asym _ _ p2 p1 a u w onto ht no⟩

theorem bare (p q : Fin c → V) (a : Fin t → Fin c) (u : Fin 0 → Fin c)
    (h' : Restrictions A p q a u) : Scarce A p q a (fun i => Fin.elim0 i) := by
  exact (h' _ ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩).1


/-- Free indices outside the private sites. -/
def NonSites (p q : Fin c → V) (a : Fin t → Fin c) (f : Fin l → V) :=
  (univ : Finset (Fin c)).filter fun i => i∉univ.image a ∧ p i∈Rest q f

/- The exceptional sets of the two directions cannot both contain
    a private site of their own spine. This also exploits overlap:
    only indices whose images are free OFF the other spine count. -/
include ori in
theorem oppose (p q : Fin c → V) (a : Fin t → Fin c) (f g : Fin l → V)
    (forward : Scarce A p q a g) (reverse : Scarce A q p a f)
    (pq : ∀ i, 2*t-2 ≤ (Senders A (Rest q g) p (q (a i))).card)
    (qp : ∀ i, 2*t-2 ≤ (Senders A (Rest p f) q (p (a i))).card) :
    2*t-2 ≤ (NonSites p q a g).card ∨ 2*t-2 ≤ (NonSites q p a f).card := by
  rcases forward with ⟨z,hz⟩|⟨S,sz,allS,v,hv,_⟩
  · exact False.elim ((pq z).not_gt hz)
  rcases reverse with ⟨z,hz⟩|⟨T,tz,allT,w,hw,_⟩
  · exact False.elim ((qp z).not_gt hz)
  have pos : 0<t := by have := card_pos.mpr (show S.Nonempty from ⟨v,hv⟩);omega
  let z : Fin t := ⟨0,pos⟩
  by_cases yes : ∃ i,a i∈S
  · obtain ⟨i,hi⟩ := yes
    right
    rw [←tz]
    apply card_le_card
    intro j hj
    have e : j∈Senders A (Rest p f) q (p (a i)) := (allT i).symm ▸ hj
    obtain ⟨free,arrow,_⟩ := (mem_filter.mp e).2
    refine mem_filter.mpr ⟨mem_univ _,?_,free⟩
    intro bad
    obtain ⟨k,_,rfl⟩ := mem_image.mp bad
    have e' : a i∈Senders A (Rest q g) p (q (a k)) := (allS k).symm ▸ hi
    exact ori _ _ arrow (mem_filter.mp e').2.2.1
  left
  rw [←sz]
  apply card_le_card
  intro i hi
  have e : i∈Senders A (Rest q g) p (q (a z)) := (allS z).symm ▸ hi
  refine mem_filter.mpr ⟨mem_univ _,?_,(mem_filter.mp e).2.1⟩
  intro bad
  obtain ⟨j,_,rfl⟩ := mem_image.mp bad
  exact yes ⟨j,hi⟩

omit [DecidableRel A] in
theorem nonSitesBound (p q : Fin c → V) (a : Fin t → Fin c) (f : Fin l → V)
    (inj : Function.Injective a) : (NonSites p q a f).card+t≤c := by
  have sub : NonSites p q a f ⊆ univ \ univ.image a :=
    fun _ h => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have eq := card_sdiff_add_card_eq_card (subset_univ (univ.image a))
  rw [card_image_of_injective _ inj,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at eq
  exact (Nat.add_le_add_right (card_le_card sub) t).trans eq.le

include ori in
theorem bothWays (p q : Fin c → V) (hp : Path A p) (hq : Path A q)
    (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin t → Fin t)
    (onto : Function.Surjective w) (ht : 1<t)
    (f g : Fin l → V) (plainP : Ends A p u f) (plainQ : Ends A q u g)
    (pq : ∀ i, 2*t-2 ≤ (Senders A (Rest q g) p (q (a i))).card)
    (qp : ∀ i, 2*t-2 ≤ (Senders A (Rest p f) q (p (a i))).card)
    (few : ((NonSites p q a g).card<2*t-2 ∧ (NonSites q p a f).card<2*t-2) ∨
      (Function.Injective a ∧ c+2<3*t)) :
    Placed A a u w := by
  by_contra fail
  have forced' := oppose A ori p q a f g
    (crossing A ori p hp q hq a u w onto g plainQ ht fail)
    (crossing A ori q hq p hp a u w onto f plainP ht fail) pq qp
  rcases few with few|⟨inj,short⟩
  · exact forced'.elim few.1.not_ge few.2.not_ge
  have := nonSitesBound p q a g inj
  have := nonSitesBound q p a f inj
  omega


/- Sufficient condition in the original orientation. No extra colours
   are used once the two paths and cross arcs are supplied. -/
include ori in
theorem twoSpines (D : Digraph V) (sub : ∀ x y,A x y → D.Adj y x)
    (T : Digraph (Fin k)) (iso : Fin k ≃ Tree c t l t)
    (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin t → Fin t)
    (arcs : ∀ x y, T.Adj x y → Edge a u w (iso y) (iso x))
    (onto : Function.Surjective w) (ht : 1<t)
    (p q : Fin c → V) (hp : Path A p) (hq : Path A q)
    (f g : Fin l → V) (plainP : Ends A p u f) (plainQ : Ends A q u g)
    (pq : ∀ i, 2*t-2 ≤ (Senders A (Rest q g) p (q (a i))).card)
    (qp : ∀ i, 2*t-2 ≤ (Senders A (Rest p f) q (p (a i))).card)
    (few : ((NonSites p q a g).card<2*t-2 ∧ (NonSites q p a f).card<2*t-2) ∨
      (Function.Injective a ∧ c+2<3*t)) :
    ContainsSubdigraph D T := by
  obtain ⟨g',gi,ga⟩ :=
    bothWays A ori p q hp hq a u w onto ht f g plainP plainQ pq qp few
  exact ⟨g' ∘ iso,gi.comp iso.injective,fun x y e => sub _ _ (ga _ _ (arcs _ _ e))⟩
#print axioms giftMono
#print axioms swap
#print axioms paySubset
#print axioms paySet
#print axioms afterCost
#print axioms allocate
#print axioms makeGift
#print axioms twoParents
#print axioms thin
#print axioms crowdedDonors
#print axioms edgeGift
#print axioms exclusive
#print axioms three
#print axioms unitPair
#print axioms fromTrack
#print axioms addStar
#print axioms putTwo
#print axioms price
#print axioms reachSub
#print axioms reachCut
#print axioms stillRich
#print axioms greedy
#print axioms allUnit
#print axioms earliest
#print axioms fromPath
#print axioms realize
#print axioms ones
#print axioms extractLinks
#print axioms linksOfCount
#print axioms repair
#print axioms transplant
#print axioms richCopy
#print axioms pivot
#print axioms removeFirst
#print axioms restorePair
#print axioms rigid
#print axioms tightFirst
#print axioms crossing
#print axioms repairUnequal
#print axioms limits
#print axioms crossedSeries
#print axioms bare
#print axioms oppose
#print axioms nonSitesBound
#print axioms bothWays
#print axioms twoSpines
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange
