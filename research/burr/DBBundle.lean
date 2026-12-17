import DABalanced
/- Burr P5, DB. Match first, then charge only the remaining vertices.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 6000000

variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {c t k n m d s r b l h p : ℕ}

variable {a : Fin t → Fin c} {u : Fin 0 → Fin c} {w : Fin t → Fin t}
  {H X P F K M N : Finset V} {q : Fin c → V}

variable {v : V} {J : Finset (Fin t)} {p₀ l₀ : Fin t → V} {G I D S : Finset V} {e : ℕ}
variable {Y U W : Finset V}


/- The unmatched part of N has no arc into the unmatched part of I.
The targets of the matching are free in the Hall budget. -/
omit [Fintype V] in
theorem skipMatched (I N : Finset V) :
    ∃ U ⊆ N, ∃ T ⊆ I, U.card=Dual (out A I) N ∧ Skip A N T 0 ∧
      ∀ x∈N \ U, ∀ y∈I \ T, ¬A x y := by
  obtain ⟨U,un,_,ok,eq⟩ := fullRank (out A I) N ∅ (empty_subset _)
    (by intro B sub; simp [subset_empty.mp sub])
  by_cases live : U.Nonempty
  · obtain ⟨v,_⟩ := live
    obtain ⟨f,fi,hit⟩ := assign _ _ ok v
    let T := U.image f
    have ti : T ⊆ I := image_subset_iff.mpr fun x hx => (mem_filter.mp (hit x hx)).1
    refine ⟨U,un,T,ti,eq,?_,?_⟩
    · intro B bt
      have inc : B ⊆ (Feed A N B).image f := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (bt hy)
        exact mem_image.mpr ⟨x,mem_filter.mpr
          ⟨un hx,_,hy,(mem_filter.mp (hit x hx)).2⟩,rfl⟩
      simpa using (card_le_card inc).trans card_image_le
    intro x hx y hy edge
    obtain ⟨xn,xu⟩ := mem_sdiff.mp hx
    obtain ⟨yi,yt⟩ := mem_sdiff.mp hy
    have more : HallOn (out A I) (insert x U) := by
      intro B sub
      by_cases xb : x∈B
      · have rem : B.erase x ⊆ U := fun z hz =>
          (mem_insert.mp (sub (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
        have inc : insert y ((B.erase x).image f) ⊆ B.biUnion (out A I) := by
          intro z hz
          rcases mem_insert.mp hz with rfl|h
          · exact mem_biUnion.mpr ⟨x,xb,mem_filter.mpr ⟨yi,edge⟩⟩
          obtain ⟨a,ha,rfl⟩ := mem_image.mp h
          exact mem_biUnion.mpr ⟨a,(mem_erase.mp ha).2,hit _ (rem ha)⟩
        have ne : y∉(B.erase x).image f := fun h => yt (image_mono f rem h)
        have bound := card_le_card inc
        rw [card_insert_of_notMem ne,card_image_of_injOn (fi.mono rem),
          card_erase_add_one xb] at bound
        exact bound
      exact ok B (fun z hz => (mem_insert.mp (sub hz)).resolve_left
        (fun e => xb (e ▸ hz)))
    have bnd := independentBound (out A I) N (insert x U) (insert_subset xn un) more
    rw [card_insert_of_notMem xu] at bnd
    omega
  refine ⟨U,un,∅,empty_subset _,eq,smallSkip A (by simp),?_⟩
  intro x hx y hy edge
  have ok1 : HallOn (out A I) {x} := by
    intro B sub
    by_cases hit : x∈B
    · have pos := card_pos.mpr (show (B.biUnion (out A I)).Nonempty from
        ⟨y,mem_biUnion.mpr ⟨x,hit,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,edge⟩⟩⟩)
      have := card_le_card sub
      rw [card_singleton] at this
      omega
    have empty : B=∅ := eq_empty_of_forall_notMem fun z hz =>
      hit ((mem_singleton.mp (sub hz)) ▸ hz)
    simp [empty]
  have lim := independentBound (out A I) N {x} (singleton_subset_iff.mpr (mem_sdiff.mp hx).1) ok1
  rw [not_nonempty_iff_eq_empty.mp live,card_empty] at eq
  rw [card_singleton] at lim
  omega

omit [Fintype V] in
theorem skipMore {T E : Finset V} (ok : Skip A N T 0) (cost : E.card≤p) :
    Skip A N (T ∪ E) p := by
  intro B sub
  have bt : B \ E ⊆ T := fun _ h =>
    (mem_union.mp (sub (mem_sdiff.mp h).1)).resolve_right (mem_sdiff.mp h).2
  have mono : Feed A N (B \ E) ⊆ Feed A N B := by
    intro x hx
    obtain ⟨xn,y,hy,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xn,y,(mem_sdiff.mp hy).1,e⟩
  have := ok _ bt
  have := card_le_card mono
  have := le_card_sdiff E B
  omega

/- Low rank costs no extra colours if seven unmatched marks remain. -/
include ori in
omit [Fintype V] in
theorem matchJoin (I N : Finset V)
    (thin : LocalCap A d) (off : Disjoint N I) (back : ∀ x∈N, ∀ y∈I, ¬A y x)
    (lim : h≤N.card) (low : Dual (out A I) N<h) :
    ∃ T ⊆ I, Skip A N T 0 ∧ Paint A (N ∪ (I \ T)) (max N.card (d+h)) := by
  obtain ⟨U,un,T,ti,sz,skip,anti'⟩ := skipMatched A I N
  have := card_sdiff_add_card_eq_card un
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(N \ U).card by omega)
  have anti (z) (hz : z∈N \ U) (y) (hy : y∈I \ T) : ¬A z y ∧ ¬A y z :=
    ⟨anti' _ hz _ hy,back z (mem_sdiff.mp hz).1 y (mem_sdiff.mp hy).1⟩
  have cheap : Paint A (I \ T) (d+1) := paySubset A _ _ (fun y hy =>
    mem_filter.mpr ⟨(mem_sdiff.mp hy).1,anti _ hx _ hy⟩)
    (thin x I (Finset.disjoint_left.mp off (mem_sdiff.mp hx).1)) le_rfl
  have join := reuseMax A _ _ (paySet A ori _) cheap anti
  refine ⟨T,ti,skip,paySubset A _ _ ?_ (paintUnion A _ _ join (paySet A ori U)) (by omega)⟩
  intro z hz
  rcases mem_union.mp hz with zn|zi
  · by_cases zu : z∈U
    · exact mem_union_right _ zu
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨zn,zu⟩))
  exact mem_union_left _ (mem_union_right _ zi)

variable {j z g : ℕ}

include ori in
omit [Fintype V] in
theorem flipMatched (W N : Finset V) (v : V) (p : ℕ)
    {T : Finset V} (free : Skip A N T 0)
    (inward : Paint A (N ∪ (Incoming A W v \ T)) l)
    (blank : Paint A (Blank A W v) d) :
    ∃ E : Finset V, Skip A N E p ∧
      Paint A (N ∪ (W \ E)) (l+d+((out A W v).card-p)) := by
  let O := out A W v
  obtain ⟨E,ei,ct⟩ := exists_subset_card_eq (min_le_left O.card p)
  have num := card_sdiff_add_card_eq_card ei
  refine ⟨T ∪ E,skipMore A free (by omega),paySubset A _ _ ?_ (paintUnion A _ _
    (paintUnion A _ _ inward blank) (paySet A ori (O \ E))) (by unfold O at *;omega)⟩
  intro y hy
  rcases mem_union.mp hy with yn|ye
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ yn))
  obtain ⟨yw,off⟩ := mem_sdiff.mp ye
  rw [mem_union,not_or] at off
  by_cases edge : A v y
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨yw,edge⟩,off.2⟩)
  by_cases back : A y v
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨yw,back⟩,off.1⟩)))
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yw,edge,back⟩))

def MatchFits (d t m r j e : ℕ) :=
  let L := r+(t-m)-1
  let p := m-r
  j≤r ∧ e+max r L+d+(L-p-j)+2≤2*t+2*m ∧
    (0<j → e+(max r (d+j))+d+(max r L-p)+2≤2*t+2*m)
include ori in
theorem Level.matchCompare (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card)
    (g : BlockSet X M r) (h : BlockSet X N r) (mn : Disjoint M N)
    (first : Paint A (Charge A H (X \ M)) e)
    (second : Paint A (Charge A H (X \ N)) e)
    (fit : MatchFits d t X.card r j e)
    (size : (LightZone A a w H X (X \ N) r).card ≤ (LightZone A a w H X (X \ M) r).card) :
    Placed A a u w := by
  by_contra no
  let U := LightZone A a w H X (X \ M) r
  let W := LightZone A a w H X (X \ N) r
  let L := r+(t-X.card)-1
  have hm := g.big
  have bill := st.bill
  have mt := st.mt
  have close (e n : ℕ) (over : 2*(c+2*t)-2 < c+(s-X.card)+e+n)
      (under : e+n+2≤2*t+2*X.card) : False := by omega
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
    apply close _ _ cost
    rw [Nat.add_assoc e _ d, Nat.add_assoc e (_+d) _] at fit
    have up := Nat.le_sub_one_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) inc)
    exact le_trans (Nat.add_le_add (Nat.add_le_add le_rfl
      (Nat.add_le_add le_rfl (Nat.sub_le_sub_right (Nat.sub_le_sub_right up _) _))) le_rfl) fit
  have off : Disjoint N (Incoming A W v) := Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp st.paid.1 (h.sub hx) (sub _ (mem_filter.mp hy).1)
  obtain ⟨T,_,free,cheap⟩ := matchJoin A ori _ _ thin off
    (fun x hx y hy => st.back x (h.sub hx) y (sub _ (mem_filter.mp hy).1))
    (limit.trans h.size.ge) (lt_of_not_ge high)
  obtain ⟨E,skip,pay⟩ := flipMatched A ori W N v (X \ N).card free cheap blank
  have cost := Level.billedCut A ori st thin cash no h second skip pay
  rw [card_sdiff_of_subset h.sub,h.size] at cost
  have small := strong ((Nat.zero_le _).trans_lt (lt_of_not_ge high))
  apply close _ _ cost
  rw [Nat.add_assoc e _ d, Nat.add_assoc e (_+d) _] at small
  exact le_trans (Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.add_le_add le_rfl (Nat.sub_le_sub_right num _))) le_rfl) small

include ori in
theorem Level.matchPair {idx : ℕ} (st : Level A a u w H X s) (thin : LocalCap A 6)
    (g : BlockSet X M r) (j : BlockSet X N r) (mn : Disjoint M N)
    (cash : 9+r≤2*X.card) (slack : 6+2*r+2*NeedRow r≤3*X.card)
    (um : U ⊆ M) (wn : W ⊆ N) (uc : Paint A U n) (wc : Paint A W n)
    (su : n+h≤U.card) (sw : n+h≤W.card)
    (fit : MatchFits 6 t X.card r idx (7*(X.card-r)-h)) : Placed A a u w := by
  have win (B Y : Finset V) (z : BlockSet X B r) (yp : Y ⊆ X \ B)
      (yc : Paint A Y n) (size : n+h≤Y.card) :
      Paint A (Charge A H (X \ B)) (7*(X.card-r)-h) := by
    have fee := Level.discount A ori st thin sdiff_subset yp yc size
    rw [card_sdiff_of_subset z.sub,z.size] at fee
    exact fee
  have wm := win M W g (fun _ hx => mem_sdiff.mpr ⟨j.sub (wn hx),Finset.disjoint_right.mp mn (wn hx)⟩) wc sw
  have un := win N U j (fun _ hx => mem_sdiff.mpr ⟨g.sub (um hx),Finset.disjoint_left.mp mn (um hx)⟩) uc su
  rcases le_total (LightZone A a w H X (X \ N) r).card (LightZone A a w H X (X \ M) r).card with sz|sz
  · exact Level.matchCompare A ori st thin cash slack g j mn wm un fit sz
  exact Level.matchCompare A ori st thin cash slack j g mn.symm un wm fit sz

include ori in
theorem Level.matchOverlap (st : Level A a u w H X s) (thin : LocalCap A 6)
    (hm : 2*n≤X.card) (uy : U ⊆ X) (wy : W ⊆ X) (off : Disjoint U W)
    (uc : Paint A U 7) (wc : Paint A W 7) (su : U.card=n) (sw : W.card=n)
    (big : 20≤X.card) (lim : 7+h≤n)
    (fit : MatchFits 6 t X.card (X.card/2) j (7*(X.card-X.card/2)-h)) :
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
  apply Level.matchPair A ori st thin g other mn _ _ um wn uc wc _ _ fit <;>
    (try unfold NeedRow) <;> (try unfold r) <;> omega

include ori in
theorem Level.twoMatched (st : Level A a u w H X s)
    (thin : LocalCap A 6) (cash : 6+3+r≤2*X.card) (slack : 6+2*r+2*NeedRow r≤3*X.card)
    (hm : 5≤X.card) (pos : 0<r) (half : 2*r≤X.card)
    (fit : MatchFits 6 t X.card r j (7*(X.card-r))) : Placed A a u w := by
  obtain ⟨M,mx,cm⟩ := exists_subset_card_eq (show r≤X.card by omega)
  have := card_sdiff_add_card_eq_card mx
  obtain ⟨N,nx,cn⟩ := exists_subset_card_eq (show r≤(X \ M).card by omega)
  have mn : Disjoint M N := Finset.disjoint_right.mpr fun _ hy => (mem_sdiff.mp (nx hy)).2
  have g : BlockSet X M r := ⟨mx,cm,pos,half,hm⟩
  have h : BlockSet X N r := ⟨nx.trans sdiff_subset,cn,pos,half,hm⟩
  have zM := Level.ordinaryFee A st thin (show X \ M ⊆ X from sdiff_subset) ori
  have zN := Level.ordinaryFee A st thin (show X \ N ⊆ X from sdiff_subset) ori
  rw [card_sdiff_of_subset g.sub,g.size] at zM
  rw [card_sdiff_of_subset h.sub,h.size] at zN
  rcases le_total (LightZone A a w H X (X \ N) r).card (LightZone A a w H X (X \ M) r).card with sz|sz
  · exact Level.matchCompare A ori st thin cash slack g h mn zM zN fit sz
  exact Level.matchCompare A ori st thin cash slack h g mn.symm zN zM fit sz

/- The former one-colour deficit. Threshold 13 leaves five colours to spare. -/
include ori in
theorem Level.critical62 (st : Level A a u w H X s) (thin : LocalCap A 6)
    (ht : t=62) (hm : X.card=47) : Placed A a u w := by
  apply Level.twoMatched A ori st (r:=23) (j:=13) thin <;>
    (try unfold MatchFits) <;> (try unfold NeedRow) <;> omega

include ori in
omit [Fintype V] in
theorem tintCheap (U W N : Finset V) (ul : U.Nonempty) (size : W.card ≤ U.card)
    (back : ∀ x∈N, ∀ y∈W, ¬A y x)
    (marks : Paint A N n) (nl : n≤l)
    (cap : ∀ y∈W, (Incoming A U y).card+(Incoming A N y).card ≤ l) :
    ∃ v∈U, (out A W v).card≤l ∧ ∃ R ⊆ out A W v, R.card≤l-n ∧ Paint A (N ∪ (out A W v \ R)) n := by
  obtain ⟨f,fb,fc⟩ := marks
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
  let R := (out A W v).filter fun x => n≤g x
  have count : R.card≤l-n := by
    have sub : R ⊆ out A W v := filter_subset _ _
    have inc : R.image g ⊆ range l \ range n := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (gl x (sub hx))).1,
        fun h => not_lt.mpr (mem_filter.mp hx).2 (mem_range.mp h)⟩
    have := card_le_card inc
    rw [card_image_of_injOn (gi.mono sub),card_sdiff_of_subset (range_mono nl),
      card_range,card_range] at this
    exact this
  have mem (x) (hx : x∈N ∪ (out A W v \ R)) (off : x∉N) :=
    (mem_sdiff.mp ((mem_union.mp hx).resolve_left off)).1
  refine ⟨v,hv,ct,R,filter_subset _ _,count,fun x => if x∈N then f x else g x,?_,?_⟩
  · intro x hx
    by_cases en : x∈N
    · simp only [if_pos en];exact fb x en
    simp only [if_neg en]
    exact lt_of_not_ge fun h => (mem_sdiff.mp ((mem_union.mp hx).resolve_left en)).2
      (mem_filter.mpr ⟨mem x hx en,h⟩)
  intro x hx y hy ed
  by_cases xn : x∈N <;> by_cases yn : y∈N
  · simp only [if_pos xn,if_pos yn];exact fc x xn y yn ed
  · simp only [if_pos xn,if_neg yn]
    exact fun eq => (mem_sdiff.mp (gl y (mem y hy yn))).2
      (mem_image.mpr ⟨x,mem_filter.mpr ⟨xn,ed⟩,eq⟩)
  · exact (back y yn x (ww x (mem x hx xn)) ed).elim
  simp only [if_neg xn,if_neg yn]
  intro eq
  have same := gi (mem x hx xn) (mem y hy yn) eq
  subst y
  exact ori _ _ ed ed


/- Only the colours used on matched sources can interfere with the residual targets. -/
omit [DecidableRel A] [Fintype V] in
theorem freePalette (U N I : Finset V) (colors : Paint A N n) (small : Paint A I d)
    (back : ∀ x∈N, ∀ y∈I, ¬A y x)
    (avoid : ∀ x∈N \ U, ∀ y∈I, ¬A x y) :
    Paint A (N ∪ I) (max n (d+U.card)) := by
  obtain ⟨f,fb,fc⟩ := colors
  obtain ⟨g,gb,gc⟩ := small
  let l := max n (d+U.card)
  let C := range l \ U.image f
  have enough : d≤C.card := by
    have := le_card_sdiff (U.image f) (range l)
    have le : (U.image f).card≤U.card := card_image_le
    rw [card_range] at this
    unfold C l at *
    omega
  let h : V → ℕ := fun y => if hy : y∈I then
    ((C.equivFin).symm ⟨g y,(gb y hy).trans_le enough⟩).val else 0
  have mem (y) (hy : y∈I) : h y∈C := by
    unfold h
    rw [dif_pos hy]
    exact Subtype.property _
  refine ⟨fun y => if y∈N then f y else h y,?_,?_⟩
  · intro y hy
    by_cases yn : y∈N
    · simp only [if_pos yn];exact (fb y yn).trans_le (le_max_left _ _)
    simp only [if_neg yn]
    exact mem_range.mp (mem_sdiff.mp (mem y ((mem_union.mp hy).resolve_left yn))).1
  intro x hx y hy ed
  by_cases xn : x∈N <;> by_cases yn : y∈N
  · simp only [if_pos xn,if_pos yn];exact fc x xn y yn ed
  · have yi := (mem_union.mp hy).resolve_left yn
    have xu : x∈U := Classical.byContradiction fun h' => avoid x (mem_sdiff.mpr ⟨xn,h'⟩) y yi ed
    simp only [if_pos xn,if_neg yn]
    exact fun eq => (mem_sdiff.mp (mem y yi)).2 (mem_image.mpr ⟨x,xu,eq⟩)
  · exact (back y yn x ((mem_union.mp hx).resolve_left xn) ed).elim
  have xi := (mem_union.mp hx).resolve_left xn
  have yi := (mem_union.mp hy).resolve_left yn
  simp only [if_neg xn,if_neg yn]
  intro eq
  unfold h at eq
  rw [dif_pos xi,dif_pos yi] at eq
  exact gc x xi y yi ed (congrArg Fin.val ((C.equivFin).symm.injective (Subtype.ext eq)))

omit [Fintype V] in
theorem cheapJoin (I N : Finset V)
    (colors : Paint A N n) (thin : LocalCap A d) (off : Disjoint N I) (back : ∀ x∈N, ∀ y∈I, ¬A y x)
    (lim : h≤N.card) (low : Dual (out A I) N<h) :
    ∃ T ⊆ I, Skip A N T 0 ∧ Paint A (N ∪ (I \ T)) (max n (d+h)) := by
  obtain ⟨U,un,T,ti,sz,skip,anti'⟩ := skipMatched A I N
  have := card_sdiff_add_card_eq_card un
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(N \ U).card by omega)
  have anti (z) (hz : z∈N \ U) (y) (hy : y∈I \ T) : ¬A z y ∧ ¬A y z :=
    ⟨anti' _ hz _ hy,back z (mem_sdiff.mp hz).1 y (mem_sdiff.mp hy).1⟩
  have cheap : Paint A (I \ T) (d+1) := paySubset A _ _ (fun y hy =>
    mem_filter.mpr ⟨(mem_sdiff.mp hy).1,anti _ hx _ hy⟩)
    (thin x I (Finset.disjoint_left.mp off (mem_sdiff.mp hx).1)) le_rfl
  have join := freePalette A U N (I \ T) colors cheap
    (fun x hx y hy => back _ hx _ (mem_sdiff.mp hy).1) anti'
  exact ⟨T,ti,skip,paySubset A _ _ Subset.rfl join (by omega)⟩

omit [Fintype V] in
theorem skipSpill {T E : Finset V} (ok : Skip A N T (p-E.card)) (cost : E.card≤p) :
    Skip A N (T ∪ E) p := by
  intro B sub
  have bt : B \ E ⊆ T := fun _ h =>
    (mem_union.mp (sub (mem_sdiff.mp h).1)).resolve_right (mem_sdiff.mp h).2
  have mono : Feed A N (B \ E) ⊆ Feed A N B := by
    intro x hx
    obtain ⟨xn,y,hy,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xn,y,(mem_sdiff.mp hy).1,e⟩
  have := ok _ bt
  have := card_le_card mono
  have := le_card_sdiff E B
  omega

include ori in
omit [Fintype V] in
theorem trimSpill (W N : Finset V) (v : V) (p : ℕ)
    (high : h≤Dual (out A (Incoming A W v)) N)
    {R : Finset V} (small : R.card≤p)
    (outward : Paint A (N ∪ (out A W v \ R)) l)
    (blank : Paint A (Blank A W v) d) :
    ∃ E : Finset V, Skip A N E p ∧
      Paint A (N ∪ (W \ E)) (l+d+((Incoming A W v).card-(p-R.card)-h)) := by
  let I := Incoming A W v
  obtain ⟨E,_,ok,num⟩ := rankedSkip A I N (p-R.card) high
  refine ⟨E ∪ R,skipSpill A ok small,paySubset A _ _ ?_ (paintUnion A _ _
    (paintUnion A _ _ outward blank) (paySet A ori (I \ E))) (by unfold I at *;omega)⟩
  intro y hy
  rcases mem_union.mp hy with yn|ye
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ yn))
  obtain ⟨yw,off⟩ := mem_sdiff.mp ye
  rw [mem_union,not_or] at off
  by_cases edge : A v y
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨yw,edge⟩,off.2⟩)))
  by_cases back : A y v
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨yw,back⟩,off.1⟩)
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yw,edge,back⟩))


/- h is the saving on the omitted block and e the fee for the rest. -/
def SpillFits (d t m r j e h : ℕ) :=
  let L := r+(t-m)-1
  let p := m-r
  let l := max (r-h) L
  let z := l-(r-h)
  j≤r ∧ z≤p ∧ e+(r-h)+d+(L-(p-z)-j)+2≤2*t+2*m ∧
    (0<j → e+max (r-h) (d+j)+d+(l-p)+2≤2*t+2*m)

include ori in
theorem Level.spillCompare (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card)
    (g : BlockSet X M r) (h : BlockSet X N r) (mn : Disjoint M N)
    {e' i i' : ℕ} (first : Paint A (Charge A H (X \ M)) e')
    (cheapM : Paint A M (r-i')) (cheapN : Paint A N (r-i))
    (costM : e'+(r-i')+2 ≤ 2*t+2*X.card)
    (second : Paint A (Charge A H (X \ N)) e)
    (fit : SpillFits d t X.card r j e i)
    (size : (LightZone A a w H X (X \ N) r).card ≤ (LightZone A a w H X (X \ M) r).card) :
    Placed A a u w := by
  by_contra no
  let U := LightZone A a w H X (X \ M) r
  let W := LightZone A a w H X (X \ N) r
  let L := r+(t-X.card)-1
  have hm := g.big
  have bill := st.bill
  have mt := st.mt
  have close (e n : ℕ) (over : 2*(c+2*t)-2 < c+(s-X.card)+e+n)
      (under : e+n+2≤2*t+2*X.card) : False := by omega
  obtain ⟨limit,room,fit,strong⟩ := fit
  have sub (y) (hy : y∈W) := (mem_filter.mp (mem_filter.mp hy).1).1
  have live : U.Nonempty := by
    by_contra empty
    have col : Paint A (M ∪ (U \ ∅)) (r-i') := by
      rw [not_nonempty_iff_eq_empty.mp empty,sdiff_empty,union_empty]
      exact cheapM
    have cost := Level.billedCut A ori st thin cash no g first (E:=∅) (smallSkip A (by simp)) col
    exact close _ _ cost costM
  obtain ⟨v,hv,num,R,_,spill,col⟩ := tintCheap A ori U W N live size
    (fun x hx y hy => st.back x (h.sub hx) y (sub y hy))
    (l:=max (r-i) L) cheapN (le_max_left _ _) (by
      intro y hy
      have inc := Level.inCap A ori st thin cash slack h g mn.symm hy
      exact le_trans (Nat.le_sub_one_of_lt inc) (le_max_right _ _))
  have bound : R.card≤(X \ N).card := by
    rw [card_sdiff_of_subset h.sub,h.size]
    exact spill.trans room
  have blank := Level.freeColour A ori st thin cash g mn hv
  have inc := Level.inCap A ori st thin cash slack g h mn hv
  by_cases high : j ≤ Dual (out A (Incoming A W v)) N
  · obtain ⟨E,skip,pay⟩ := trimSpill A ori W N v (X \ N).card high bound col blank
    have cost := Level.billedCut A ori st thin cash no h second skip pay
    rw [card_sdiff_of_subset h.sub,h.size] at cost
    apply close _ _ cost
    rw [Nat.add_assoc e _ d, Nat.add_assoc e (_+d) _] at fit
    have up := Nat.le_sub_one_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) inc)
    exact le_trans (Nat.add_le_add (Nat.add_le_add le_rfl
      (Nat.add_le_add le_rfl (Nat.sub_le_sub_right
        ((Nat.sub_le_sub_right up _).trans (Nat.sub_le_sub_left (Nat.sub_le_sub_left spill _) _)) _))) le_rfl) fit
  have off : Disjoint N (Incoming A W v) := Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp st.paid.1 (h.sub hx) (sub _ (mem_filter.mp hy).1)
  obtain ⟨T,_,free,cheap⟩ := cheapJoin A _ _ cheapN thin off
    (fun x hx y hy => st.back x (h.sub hx) y (sub _ (mem_filter.mp hy).1))
    (limit.trans h.size.ge) (lt_of_not_ge high)
  obtain ⟨E,skip,pay⟩ := flipMatched A ori W N v (X \ N).card free cheap blank
  have cost := Level.billedCut A ori st thin cash no h second skip pay
  rw [card_sdiff_of_subset h.sub,h.size] at cost
  have small := strong ((Nat.zero_le _).trans_lt (lt_of_not_ge high))
  apply close _ _ cost
  rw [Nat.add_assoc e _ d, Nat.add_assoc e (_+d) _] at small
  exact le_trans (Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.add_le_add le_rfl (Nat.sub_le_sub_right num _))) le_rfl) small


include ori in
theorem Level.spillPair {i j' h' : ℕ} (st : Level A a u w H X s) (thin : LocalCap A 6)
    (g : BlockSet X M r) (f : BlockSet X N r) (mn : Disjoint M N)
    (cash : 9+r≤2*X.card) (slack : 6+2*r+2*NeedRow r≤3*X.card)
    (cm : Paint A M (r-h)) (cn : Paint A N (r-h'))
    (lim : h≤r) (lim' : h'≤r)
    (fit : SpillFits 6 t X.card r i (7*(X.card-r)-h') h)
    (fit' : SpillFits 6 t X.card r j' (7*(X.card-r)-h) h') : Placed A a u w := by
  have me := Level.discount A ori st thin (P:=X \ M) sdiff_subset
    (show N ⊆ X \ M from fun _ hx => mem_sdiff.mpr ⟨f.sub hx,Finset.disjoint_right.mp mn hx⟩)
    cn (h:=h') (by have := f.size;omega)
  have ne := Level.discount A ori st thin (P:=X \ N) sdiff_subset
    (show M ⊆ X \ N from fun _ hx => mem_sdiff.mpr ⟨g.sub hx,Finset.disjoint_left.mp mn hx⟩)
    cm (h:=h) (by have := g.size;omega)
  rw [card_sdiff_of_subset g.sub,g.size] at me
  rw [card_sdiff_of_subset f.sub,f.size] at ne
  rcases le_total (LightZone A a w H X (X \ N) r).card (LightZone A a w H X (X \ M) r).card with sz|sz
  · exact Level.spillCompare A ori st thin cash slack g f mn me cm cn
      (by have := fit.2.2.1;omega) ne fit' sz
  exact Level.spillCompare A ori st thin cash slack f g mn.symm ne cn cm
    (by have := fit'.2.2.1;omega) me fit sz

include ori in
theorem Level.spillOverlap {i h' n' : ℕ} (st : Level A a u w H X s) (thin : LocalCap A 6)
    (hm : 2*U.card≤X.card) (hm' : 2*W.card≤X.card) (uy : U ⊆ X) (wy : W ⊆ X) (off : Disjoint U W)
    (uc : Paint A U n) (wc : Paint A W n') (su : n+h≤U.card) (sw : n'+h'≤W.card)
    (big : 20≤X.card)
    (fit : SpillFits 6 t X.card (X.card/2) i (7*(X.card-X.card/2)-h') h)
    (fit' : SpillFits 6 t X.card (X.card/2) j (7*(X.card-X.card/2)-h) h') :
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
  have extend (B Y : Finset V) (by' : Y ⊆ B) (sz : B.card=r) {n k : ℕ}
      (paint : Paint A Y n) (save : n+k≤Y.card) : Paint A B (r-k) := by
    have := card_sdiff_add_card_eq_card by'
    exact paySubset A _ _ (by rw [union_sdiff_of_subset by'])
      (paintUnion A _ _ paint (paySet A ori (B \ Y))) (by omega)
  apply Level.spillPair A ori st thin g other mn _ _ (extend _ _ um cm uc su)
    (extend _ _ wn cn wc sw) _ _ fit fit' <;>
    (try unfold NeedRow) <;> (try unfold r) <;> omega

noncomputable def Narrow (a : Fin t → Fin c) (w : Fin t → Fin t)
    (H X P : Finset V) (r l : ℕ) :=
  H.filter fun y =>
    ∃ (q : Fin c → V) (F : Finset V) (J : Finset (Fin t)) (p l₁ : Fin t → V), StartPairs A a w X q F J p l₁ ∧
      univ.image q ⊆ H ∧ y∈LeftSites a q J ∧
      (Incoming A (LightPool A q F P J p l₁ r) y).card < l

noncomputable def Band (a : Fin t → Fin c) (w : Fin t → Fin t)
    (H X P M : Finset V) (r l : ℕ) :=
  Narrow A a w (Sends A H P) X X r l \ Sends A H M

theorem narrowMono (sub : G ⊆ I) (le : l≤r) :
    Narrow A a w G X X r l ⊆ OpenZone A a w I X X r := by
  intro y hy
  obtain ⟨yg,q,F,J,p,l₁,pairs,inside,on,weak⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨sub yg,q,F,J,p,l₁,pairs,inside.trans sub,on,weak.trans_le le⟩

theorem bandMono (sub : M ⊆ P) :
    Band A a w H X P N r l ⊆ Band A a w H X M N r l := by
  have inc : Sends A H P ⊆ Sends A H M := by
    intro y hy
    obtain ⟨yh,all⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨yh,fun x hx => all _ (sub hx)⟩
  apply sdiff_subset_sdiff _ Subset.rfl
  intro y hy
  obtain ⟨yg,q,F,J,p,l₁,pairs,inside,on,weak⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨inc yg,q,F,J,p,l₁,pairs,inside.trans inc,on,weak⟩

include ori in
theorem Level.narrowIn (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (ih : I ⊆ H) (sub : W ⊆ OpenZone A a w I X X r) (sep : Disjoint G W)
    (hv : v∈Narrow A a w G X X r l) :
    (Incoming A W v).card < l+(t-X.card) := by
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



/- A single row controls every layer. Use initial segments as nested Hall lists. -/
omit [Fintype V] [DecidableEq V] in
theorem nestedRow (U W : Finset V) (live : U.Nonempty) (size : W.card≤U.card) :
    ∃ v∈U, ∀ (B : Finset V) (h : ℕ), B ⊆ W →
      (∀ y∈B, (Incoming A U y).card≤h) → (out A B v).card≤h := by
  obtain ⟨v,hv,hall⟩ := rowHall A U W (fun y => range (Incoming A U y).card)
    live size (by intro y _;rw [card_range])
  refine ⟨v,hv,?_⟩
  intro B h sub bound
  have inc : out A B v ⊆ out A W v := filter_subset_filter _ sub
  have into : (out A B v).biUnion (fun y => range (Incoming A U y).card) ⊆ range h := by
    intro x hx
    obtain ⟨y,hy,hit⟩ := mem_biUnion.mp hx
    exact range_mono (bound y (mem_filter.mp hy).1) hit
  exact (hall _ inc).trans ((card_le_card into).trans (card_range _).le)

def LayerBound (A : V → V → Prop) (S : ℕ → Finset V) (d r b : ℕ) :=
  ∃ T : Finset V, Paint A T d ∧ ∀ l, 0<l → l≤r → (S l \ T).card ≤ (l+b-1)+(r+b-1)

include ori in
theorem Level.layerCut (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (gh : G ⊆ H) (ih : I ⊆ H)
    (ug : U ⊆ OpenZone A a w G X X r) (wi : W ⊆ OpenZone A a w I X X r)
    (sg : Disjoint G W) (si : Disjoint I U) (size : W.card ≤ U.card)
    (S : ℕ → Finset V)
    (parts : ∀ l, l≤r → S l ⊆ W) (weak : ∀ l, S l ⊆ Narrow A a w I X X r l) :
    LayerBound A S (d+1) r (t-X.card) := by
  by_cases live : U.Nonempty
  · obtain ⟨v,hv,row⟩ := nestedRow A U W live size
    have low := Level.commonIn A ori st thin slack pos ih wi sg (ug hv)
    have off : v∉W := Finset.disjoint_left.mp sg (mem_filter.mp (ug hv)).1
    refine ⟨Blank A W v,thin v W off,?_⟩
    intro l _ le
    have num := row (S l) (l+(t-X.card)-1) (parts l le) (fun y hy =>
      Nat.le_sub_one_of_lt (Level.narrowIn A ori st thin slack pos gh ug si (weak l hy)))
    have inc : S l \ Blank A W v ⊆ out A (S l) v ∪ Incoming A W v := by
      intro y hy
      obtain ⟨ys,miss⟩ := mem_sdiff.mp hy
      have yw := parts l le ys
      by_cases ed : A v y
      · exact mem_union_left _ (mem_filter.mpr ⟨ys,ed⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨yw,Classical.byContradiction fun no =>
        miss (mem_filter.mpr ⟨yw,ed,no⟩)⟩)
    have := (card_le_card inc).trans (card_union_le _ _)
    omega
  rw [not_nonempty_iff_eq_empty.mp live,card_empty] at size
  exact ⟨∅,paySubset A _ _ Subset.rfl (nilPaint A) (Nat.zero_le _),
    fun l _ le => (card_le_card (sdiff_subset.trans (parts l le))).trans
      (size.trans (Nat.zero_le _))⟩

include ori in
theorem Level.layerOrient (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (P M : Finset V) :
    LayerBound A (Band A a w H X P M r) (d+1) r (t-X.card) ∨
    LayerBound A (Band A a w H X M P r) (d+1) r (t-X.card) := by
  have sep (B C : Finset V) : Disjoint (Sends A H B) (Strip A a w H X C B r) :=
    Finset.disjoint_right.mpr fun _ hx => (mem_sdiff.mp hx).2
  have mono (B C : Finset V) (l) (le : l≤r) :
      Band A a w H X B C r l ⊆ Strip A a w H X B C r :=
    sdiff_subset_sdiff (narrowMono A Subset.rfl le) Subset.rfl
  rcases le_total (Strip A a w H X P M r).card (Strip A a w H X M P r).card with le|le
  · exact Or.inl (Level.layerCut A ori st thin slack pos (filter_subset _ _) (filter_subset _ _)
      sdiff_subset sdiff_subset (sep M P) (sep P M) le _ (mono P M) (fun _ => sdiff_subset))
  exact Or.inr (Level.layerCut A ori st thin slack pos (filter_subset _ _) (filter_subset _ _)
    sdiff_subset sdiff_subset (sep P M) (sep M P) le _ (mono M P) (fun _ => sdiff_subset))

include ori in
theorem Level.selectLayers (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (yx : Y ⊆ X) (room : (X \ Y).card ≤ 6*k) :
    ∃ P ⊆ X, Y ⊆ P ∧ P.card≤Y.card+2*k ∧
      ∃ T : Finset V, Paint A T (4*(d+1)) ∧
        ∀ x∈X, ∀ l, 0<l → l≤r →
          (Band A a w H X P {x} r l \ T).card ≤ (l+(t-X.card)-1)+(r+(t-X.card)-1) := by
  classical
  obtain ⟨f,small,cover⟩ := smallBlocks univ (X \ Y) k (by simpa using room)
  let R (i j : Fin 6) := LayerBound A (Band A a w H X (f i) (f j) r) (d+1) r (t-X.card)
  obtain ⟨i,j,ij,dom⟩ := dominateSix R (fun i j => Level.layerOrient A ori st thin slack pos _ _)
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
  let B (z : Fin 6) := Band A a w H X P (f z) r
  have use (z g : Fin 6) (gp : f g ⊆ P) (good : R g z) : LayerBound A (B z) (d+1) r (t-X.card) := by
    obtain ⟨T,paid,small'⟩ := good
    exact ⟨T,paid,fun l pos' le =>
      (card_le_card (sdiff_subset_sdiff (bandMono A gp) Subset.rfl)).trans (small' l pos' le)⟩
  have choose (z : Fin 6) : ∃ T : Finset V, Paint A T (d+1) ∧
      (z∈L → ∀ l, 0<l → l≤r → (B z l \ T).card ≤ (l+(t-X.card)-1)+(r+(t-X.card)-1)) := by
    by_cases hz : z∈L
    · obtain ⟨zj,rest⟩ := mem_erase.mp hz
      obtain ⟨T,col,ct⟩ := (dom z (mem_erase.mp rest).1 zj).elim (use z i ip) (use z j jp)
      exact ⟨T,col,fun _ => ct⟩
    exact ⟨∅,paySubset A _ _ Subset.rfl (nilPaint A) (Nat.zero_le _),fun h => (hz h).elim⟩
  choose T col ct using choose
  have paid := paintGroups A L T (fun z _ => col z)
  rw [sz] at paid
  refine ⟨L.biUnion T,paid,?_⟩
  intro x hx l pl le
  have sub (v) (hv : v∈Band A a w H X P {x} r l) : ¬ A x v := by
    obtain ⟨hot,miss⟩ := mem_sdiff.mp hv
    have vh := (mem_filter.mp (mem_filter.mp hot).1).1
    exact fun ed => miss (mem_filter.mpr ⟨vh,by simpa using ed⟩)
  by_cases xp : x∈P
  · have ez : Band A a w H X P {x} r l=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact sub v hv ((mem_filter.mp (mem_filter.mp (mem_sdiff.mp hv).1).1).2 x xp)
    simp [ez]
  obtain ⟨z,_,xz⟩ := mem_biUnion.mp (cover (mem_sdiff.mpr ⟨hx,fun h => xp (mem_union_left _ h)⟩))
  have zi : z≠i := fun eq => xp (ip (eq ▸ xz))
  have zj : z≠j := fun eq => xp (jp (eq ▸ xz))
  have zl : z∈L := mem_erase.mpr ⟨zj,mem_erase.mpr ⟨zi,mem_univ _⟩⟩
  refine le_trans (card_le_card ?_) (ct z zl l pl le)
  intro v hv
  obtain ⟨hot,outside⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hot).1,fun h =>
    sub v hot ((mem_filter.mp h).2 x xz)⟩,fun pos' => outside (mem_biUnion.mpr ⟨z,zl,pos'⟩)⟩

include ori in
theorem Level.needLayer (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (hm : 5≤X.card) (lim : r≤X.card)
    (no : ¬Placed A a u w)
    (deg : ∀ v∈Sends A H P, X.card-r ≤ (Incoming A X v).card)
    (path : Path A q) (inside : univ.image q ⊆ Sends A H P) :
    ∃ x∈X, ∃ B ⊆ univ.image q, B ⊆ Band A a w H X P {x} r (B.card-(X.card-r)) ∧ X.card-r<B.card ∧ B.card≤X.card := by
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
  have many (v) (hv : v∈B) : (Incoming A D v).card<B.card-(X.card-r) ∧ X.card-r<B.card ∧ B.card≤X.card := by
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
theorem Level.sixLayers (st : Level A a u w H X s) (thin : LocalCap A 6)
    (hm : 5≤X.card) (cash : 9+r≤2*X.card) (slack : 6+3*r+2*NeedRow r≤3*X.card)
    (pos : 0<r) (lim : r≤X.card) (yx : Y ⊆ X) (room : (X \ Y).card≤6*k)
    (hh : h≤X.card) (price : ∀ P ⊆ X, Y ⊆ P → Paint A (univ \ Sends A H P) (s+6*P.card-h))
    (few : ∀ v∈H, ((X \ Y).filter fun x => ¬A x v).card≤r)
    (skip : 2*(r+(t-X.card)-1)<X.card)
    (cost : 6*(Y.card+2*k)+4*7+2 ≤ 2*t+X.card+h) :
    Placed A a u w := by
  obtain ⟨P,px,yp,size,T,pay,exceptions⟩ := Level.selectLayers A ori st thin slack pos yx room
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
  obtain ⟨x,hx,B,bq,sub,more,upper⟩ := Level.needLayer A ori st thin cash hm lim no deg path inside
  have inc : B ⊆ Band A a w H X P {x} r (B.card-(X.card-r)) \ T := fun _ hv =>
    mem_sdiff.mpr ⟨sub hv,fun vt => Finset.disjoint_left.mp off (bq hv) (mem_union_right _ vt)⟩
  have := (card_le_card inc).trans (exceptions x hx (B.card-(X.card-r)) (by omega) (by omega))
  omega


/- Split a coloured set by a threshold in its palette.
   Only the boundary colour may be used on both sides. -/
omit [Fintype V] [DecidableRel A] in
theorem splitColour {i j : ℕ} (paint : Paint A Y n) (size : n+1+i+j ≤ Y.card) :
    ∃ M ⊆ Y, ∃ N ⊆ Y, Disjoint M N ∧ ∃ h k,
      Paint A M h ∧ Paint A N k ∧ h+i≤M.card ∧ k+j≤N.card := by
  classical
  obtain ⟨f,fb,fc⟩ := paint
  let B := fun h : ℕ => Y.filter fun y => f y<h
  have exist : ∃ h : ℕ, h+i≤(B h).card :=
    ⟨n,by have eq : B n=Y := filter_eq_self.mpr fb;rw [eq];omega⟩
  let h := Nat.find exist
  have le : h≤n := Nat.find_min' exist (by
    have eq : B n=Y := filter_eq_self.mpr fb
    rw [eq];omega)
  have sub : B (h-1) ⊆ B h := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le (Nat.sub_le _ _)⟩
  have left : (B (h-1)).card≤h+i := by
    by_cases hz : h=0
    · simp [hz,B]
    exact (lt_of_not_ge (Nat.find_min exist (show h-1<h by omega))).le.trans (by omega)
  obtain ⟨M,low,mb,cm⟩ := exists_subsuperset_card_eq sub left
    (show h+i≤(B h).card from Nat.find_spec exist)
  have my := mb.trans (filter_subset _ _)
  have cap := card_sdiff_add_card_eq_card my
  refine ⟨M,my,Y \ M,sdiff_subset,Finset.disjoint_right.mpr (fun _ hx => (mem_sdiff.mp hx).2), h, n-(h-1),?_,?_,cm.ge,by omega⟩
  · exact ⟨f,fun x hx => (mem_filter.mp (mb hx)).2,fun x hx y hy => fc _ (my hx) _ (my hy)⟩
  have bound (x) (hx : x∈Y \ M) : h-1≤f x := le_of_not_gt fun lt =>
    (mem_sdiff.mp hx).2 (low (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,lt⟩))
  refine ⟨fun x => f x-(h-1),?_,?_⟩
  · intro x hx
    change f x-(h-1)<n-(h-1)
    have := fb x (mem_sdiff.mp hx).1
    have := bound x hx
    omega
  intro x hx y hy ed eq
  change f x-(h-1)=f y-(h-1) at eq
  have := bound x hx
  have := bound y hy
  exact fc x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 ed (by omega)


include ori in
theorem Level.peak {i j' h' : ℕ} (st : Level A a u w H X s) (thin : LocalCap A 6)
    (big : 20≤X.card) (size : 2*(r+1)≤X.card)
    (slack : 6+3*r+2*NeedRow r≤3*X.card)
    (skip : 2*(r+(t-X.card)-1)<X.card)
    (cost : 12*((X.card+5)/6)+30 ≤ 2*t+X.card)
    (budget : r=7+h+h' ∨ (h=0 ∧ r=6+h'))
    (fit : SpillFits 6 t X.card (X.card/2) i (7*(X.card-X.card/2)-h') h)
    (fit' : SpillFits 6 t X.card (X.card/2) j' (7*(X.card-X.card/2)-h) h') :
    Placed A a u w := by
  by_cases few : ∀ v∈H, (X.filter fun x => ¬ A x v).card≤r
  · refine Level.sixLayers A ori st thin (by omega) (by omega) slack (by omega) (by omega)
      (empty_subset X) (k:=(X.card+5)/6) (h:=0) (by simp;omega) (by omega) ?_ ?_ skip (by simp;omega)
    · intro P px _
      exact reuseColors A ori _ _ st.paid st.back _ px (e:=6) (fun _ hx => Level.localCaps A st thin _ (px hx))
    · simpa using few
  push Not at few
  obtain ⟨v,vh,many⟩ := few
  have off : v∉X := fun vx => Finset.disjoint_left.mp st.paid.1 vx vh
  obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show r+1≤(X.filter fun x => ¬A x v).card by omega)
  have yx := sub.trans (filter_subset _ _)
  have col : Paint A Y 7 := by
    refine paySubset A _ _ ?_ (thin v X off) le_rfl
    intro x hx
    obtain ⟨xx,miss⟩ := mem_filter.mp (sub hx)
    exact mem_filter.mpr ⟨xx,st.back x xx _ vh,miss⟩
  rcases budget with full|⟨zero,small⟩
  · obtain ⟨M,my,N,ny,mn,s₁,s₂,mc,nc,ms,ns⟩ := splitColour A col (i:=h) (j:=h') (by omega)
    have := card_le_card my
    have := card_le_card ny
    exact Level.spillOverlap A ori st thin (by omega) (by omega)
      (my.trans yx) (ny.trans yx) mn mc nc ms ns big fit fit'
  exact Level.spillOverlap A ori st thin (by simp) (by omega) (empty_subset X) yx
    (by simp) (nilPaint A) col (by simp [zero]) (by omega) big fit fit'

abbrev PlanDB := ℕ × ℕ × ℕ × ℕ

def scheduleDB (i b : ℕ) : PlanDB :=
  match i%2, b with
  | 0, 0 => (3, 8, 0, 5)
  | 0, 1 => (0, 6, 0, 6)
  | 0, 2 => (2, 5, 3, 6)
  | 0, 3 => (0, 4, 2, 6)
  | 0, 4 => (1, 4, 4, 7)
  | 0, 5 => (0, 2, 4, 6)
  | 0, 6 => (1, 2, 6, 7)
  | 0, 7 => (0, 0, 6, 0)
  | 0, 8 => (0, 1, 7, 8)
  | 0, 9 => (0, 0, 8, 0)
  | 0, 10 => (0, 0, 8, 0)
  | 0, 11 => (0, 0, 9, 0)
  | 0, 12 => (0, 0, 9, 0)
  | 0, 13 => (0, 0, 9, 0)
  | 0, 14 => (0, 0, 9, 0)
  | 0, 15 => (0, 0, 10, 0)
  | 1, 0 => (0, 8, 0, 6)
  | 1, 1 => (2, 7, 1, 6)
  | 1, 2 => (0, 5, 1, 6)
  | 1, 3 => (1, 5, 3, 7)
  | 1, 4 => (0, 3, 3, 6)
  | 1, 5 => (1, 3, 5, 7)
  | 1, 6 => (0, 1, 5, 6)
  | 1, 7 => (0, 2, 6, 8)
  | 1, 8 => (0, 0, 7, 0)
  | 1, 9 => (0, 1, 8, 8)
  | 1, 10 => (0, 0, 9, 0)
  | 1, 11 => (0, 0, 9, 0)
  | 1, 12 => (0, 0, 9, 0)
  | 1, 13 => (0, 0, 9, 0)
  | 1, 14 => (0, 0, 10, 0)
  | 1, 15 => (0, 0, 10, 0)
  | _, _ => (0,0,0,0)

abbrev TestDB (t m : ℕ) (p : PlanDB) : Prop :=
  let h := p.1
  let g := p.2.1
  let i := p.2.2.1
  let j := p.2.2.2
  let r := if h=0 then 6+g else 7+h+g
  if g=0 then MatchFits 6 t m (m/2) i (7*(m-m/2)) else
    2*(r+1)≤m ∧ 6+3*r+2*NeedRow r≤3*m ∧ 2*(r+(t-m)-1)<m ∧
    12*((m+5)/6)+30≤2*t+m ∧
    SpillFits 6 t m (m/2) i (7*(m-m/2)-g) h ∧
    SpillFits 6 t m (m/2) j (7*(m-m/2)-h) g

theorem checkDB : ∀ i : Fin 24, ∀ b : Fin 16,
    TestDB (39+i.val) (39+i.val-b.val) (scheduleDB i.val b.val) := by
  unfold TestDB MatchFits SpillFits
  decide +kernel

include ori in
theorem Level.withPlan (st : Level A a u w H X s) (thin : LocalCap A 6)
    (big : 20≤X.card) (p : PlanDB) (test : TestDB t X.card p) : Placed A a u w := by
  rcases p with ⟨h,g,i,j'⟩
  simp only [TestDB] at test
  split at test
  · exact Level.twoMatched A ori st thin (by omega) (by unfold NeedRow;omega)
      (by omega) (by omega) (by omega) test
  obtain ⟨size,slack,skip,cost,fit,fit'⟩ := test
  exact Level.peak A ori st thin big size slack skip cost (by split <;> omega) fit fit'

include ori in
theorem sevenLayerPlaced (hc : 1<c) (ht : 39≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A 6) : Placed A a u w := by
  by_cases old : 63≤t
  · exact sevenBalancedPlaced A ori hc old inj onto chi thin
  by_contra no
  obtain ⟨H,X,s,st,bd,_⟩ := sevenShort A ori hc ht inj onto chi thin no
  have := st.mt
  apply no
  by_cases critical : t=62 ∧ X.card=47
  · exact Level.critical62 A ori st thin critical.1 critical.2
  let i : Fin 24 := ⟨t-39,by omega⟩
  let b : Fin 16 := ⟨t-X.card,by omega⟩
  have ti : 39+i.val=t := by unfold i;simp;omega
  have bm : t-b.val=X.card := by unfold b;simp;omega
  have test := checkDB i b
  rw [ti,bm] at test
  exact Level.withPlan A ori st thin (by omega) _ test

theorem sevenLayerHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 39≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) 7) : ContainsSubdigraph D T := by
  apply liftCap D T (d:=6) (by omega : 1<t) _ shape chi small
  intro R inst asym a' u' w' hc inj onto col cap
  rw [show c+t+0+t=c+2*t by omega] at col
  exact sevenLayerPlaced R asym hc ht inj onto col cap


#print axioms skipMatched
#print axioms skipMore
#print axioms matchJoin
#print axioms flipMatched
#print axioms Level.matchCompare
#print axioms Level.matchPair
#print axioms Level.matchOverlap
#print axioms Level.twoMatched
#print axioms Level.critical62
#print axioms tintCheap
#print axioms freePalette
#print axioms cheapJoin
#print axioms skipSpill
#print axioms trimSpill
#print axioms Level.spillCompare
#print axioms Level.spillPair
#print axioms Level.spillOverlap
#print axioms narrowMono
#print axioms bandMono
#print axioms Level.narrowIn
#print axioms nestedRow
#print axioms Level.layerCut
#print axioms Level.layerOrient
#print axioms Level.selectLayers
#print axioms Level.needLayer
#print axioms Level.sixLayers
#print axioms splitColour
#print axioms Level.peak
#print axioms checkDB
#print axioms Level.withPlan
#print axioms sevenLayerPlaced
#print axioms sevenLayerHost

end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
