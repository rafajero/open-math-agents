import CUBundle
/- Burr P5, CV. Rafael Jerônimo de Lima e Silva with Codex.
   Two vacancies in the same spine. Path incidence and leaf incidence
   are checked separately. The only local colour bound used below is four. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
set_option maxHeartbeats 3000000

variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {c t k n m d s r b h e : ℕ}

def Covers (P S : Finset V) := ∀ p∈P,∀ z∈S,A p z
def Meets (S : Finset V) (b : ℕ) (x y : V) :=
  b < (out A S x).card ∧ b < (out A S y).card ∧
  b+2 ≤ (out A S x ∪ out A S y).card

theorem reduction (P D S : Finset V) (all : Covers A P S) (ct : S.card=(P ∪ D).card+b) :
    Safe A (P ∪ D) S ↔ ∀ B ⊆ D, B.Nonempty → B.card+b ≤ (B.biUnion (out A S)).card := by
  have inc (B : Finset V) : B.biUnion (out A S) ⊆ S := by
    intro v hv
    obtain ⟨_,_,hit⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hit).1
  rw [profile]
  constructor
  · intro ok B bd ne
    have := ok B (bd.trans subset_union_right) ne
    have := card_sdiff_add_card_eq_card (inc B)
    omega
  intro ok B sub ne
  by_cases bd : B ⊆ D
  · have := ok B bd ne
    have := card_sdiff_add_card_eq_card (inc B)
    omega
  obtain ⟨p,hp,outside⟩ := Finset.not_subset.mp bd
  have full : S ⊆ B.biUnion (out A S) := fun z hz =>
    mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hz,all _ ((mem_union.mp (sub hp)).resolve_right outside) z hz⟩⟩
  rw [sdiff_eq_empty_iff_subset.mpr full,card_empty,zero_add]
  exact card_le_card sub

theorem twoSlots (P S : Finset V) {x y : V} (ne : x≠y)
    (all : Covers A P S) (ct : S.card=(P ∪ {x,y}).card+b) :
    Safe A (P ∪ {x,y}) S ↔ Meets A S b x y := by
  rw [reduction A P _ S all ct]
  have sz : ({x,y} : Finset V).card=2 := by simp [ne]
  constructor
  · intro ok
    have a := ok {x} (by simp) (singleton_nonempty _)
    have h := ok {y} (by simp) (singleton_nonempty _)
    have u := ok {x,y} Subset.rfl (insert_nonempty _ _)
    rw [sz,biUnion_insert, singleton_biUnion] at u
    rw [card_singleton,singleton_biUnion] at a h
    exact ⟨by omega,by omega,by omega⟩
  rintro ⟨a,h,u⟩ B sub live
  have sm := card_le_card sub
  by_cases eq : B={x,y}
  · rw [eq,sz,biUnion_insert,singleton_biUnion]
    omega
  have low : B.card<2 := by
    by_contra! ge
    exact eq (eq_of_subset_of_card_le sub (by omega))
  obtain ⟨v,hv⟩ := live
  have vv : out A S v ⊆ B.biUnion (out A S) :=
    fun _ z => mem_biUnion.mpr ⟨v,hv,z⟩
  have hit := card_le_card vv
  have either : v=x ∨ v=y := by simpa using sub hv
  rcases either with rfl|rfl <;> omega

theorem pairSize (P : Finset V) {x y : V} (xp : x∉P) (yp : y∉P) (ne : x≠y) :
    (P ∪ {x,y}).card=P.card+2 := by
  rw [union_comm,insert_union,singleton_union,card_insert_of_notMem (by simp [ne,xp]),
    card_insert_of_notMem yp]

theorem meetDistinct (S : Finset V) {x y : V} :
    Meets A S 0 x y ↔ ∃ i∈S, ∃ j∈S,i≠j ∧ A x i ∧ A y j := by
  constructor
  · rintro ⟨a,b',both⟩
    obtain ⟨i,hi⟩ := card_pos.mp a
    obtain ⟨j,hj⟩ := card_pos.mp b'
    by_contra! bad
    have same (v) (hv : v∈out A S x) (w) (hw : w∈out A S y) : v=w := by
      by_contra ne
      exact bad v (mem_filter.mp hv).1 w (mem_filter.mp hw).1 ne
        (mem_filter.mp hv).2 (mem_filter.mp hw).2
    have sub : out A S x ∪ out A S y ⊆ {i} := by
      intro z hz
      apply mem_singleton.mpr
      rcases mem_union.mp hz with a'|a'
      · exact (same _ a' _ hj).trans (same _ hi _ hj).symm
      exact (same _ hi _ a').symm
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  rintro ⟨i,hi,j,hj,ne,u,v⟩
  have ii : i∈out A S x := mem_filter.mpr ⟨hi,u⟩
  have jj : j∈out A S y := mem_filter.mpr ⟨hj,v⟩
  exact ⟨card_pos.mpr ⟨_,ii⟩,card_pos.mpr ⟨_,jj⟩,
    one_lt_card.mpr ⟨i,mem_union_left _ ii,j,mem_union_right _ jj,ne⟩⟩

/- In the absence of a simultaneous choice, all sufficiently large rows
   belong to one parent or have the same small set of targets. -/
def Strong (D S : Finset V) (b : ℕ) := D.filter fun x => b < (out A S x).card

theorem obstruction (D S : Finset V)
    (fail : ∀ x∈D,∀ y∈D,x≠y → ¬Meets A S b x y) :
    (Strong A D S b).card≤1 ∨
      ∃ L ⊆ S,L.card=b+1 ∧ ∀ x∈Strong A D S b, out A S x=L := by
  by_cases few : (Strong A D S b).card≤1
  · exact Or.inl few
  right
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (not_le.mp few)
  have pin (u) (hu : u∈Strong A D S b) (v) (hv : v∈Strong A D S b) (diff : u≠v) :
      (out A S u).card=b+1 ∧ out A S v=out A S u := by
    obtain ⟨ud,ul⟩ := mem_filter.mp hu
    obtain ⟨vd,vl⟩ := mem_filter.mp hv
    have cap : (out A S u ∪ out A S v).card < b+2 := by
      by_contra! more
      exact fail u ud v vd diff ⟨ul,vl,more⟩
    have i : out A S u ⊆ out A S u ∪ out A S v := subset_union_left
    have j : out A S v ⊆ out A S u ∪ out A S v := subset_union_right
    have := card_le_card i
    exact ⟨by omega,(eq_of_subset_of_card_le j (by omega)).trans
      (eq_of_subset_of_card_le i (by omega)).symm⟩
  refine ⟨_,filter_subset _ _,(pin x hx y hy ne).1,?_⟩
  intro z hz
  by_cases eq : x=z
  · rw [eq];rfl
  exact (pin x hx z hz eq).2

/- Two outgoing neighbours each before removing the donors themselves suffice.
   Even when one donor points to the other, the reverse loss is impossible. -/
include ori in
theorem twoExits (K F : Finset V) (small : F.card≤2)
    (cap : ∀ x∈F, 2≤(out A K x).card) : HallOn (out A (K \ F)) F := by
  intro I sub
  have del (x) (hx : x∈F) : 0 < (out A (K \ F) x).card := by
    have few : (out A K x ∩ F).card ≤ 1 := by
      have inc : out A K x ∩ F ⊆ F.erase x := by
        intro y hy
        obtain ⟨ed,hy⟩ := mem_inter.mp hy
        have xy := (mem_filter.mp ed).2
        exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ xy xy,hy⟩
      have := card_erase_add_one hx
      exact (card_le_card inc).trans (by omega)
    have eq : out A (K \ F) x=out A K x \ F := by
      ext z;simp only [out,mem_filter,mem_sdiff];tauto
    rw [eq]
    have := card_sdiff_add_card_inter (out A K x) F
    have := cap _ hx
    omega
  have count := (card_le_card sub).trans small
  have inc (x) (hx : x∈I) : out A (K \ F) x ⊆ I.biUnion (out A (K \ F)) :=
    fun _ hy => mem_biUnion.mpr ⟨_,hx,hy⟩
  by_cases big : 1<I.card
  · have fi := eq_of_subset_of_card_le sub (by omega)
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
    have intact (v) (hv : v∈I) (w') (hw : w'∈I) (diff : v≠w') (off : ¬A v w') :
        I.card ≤ (I.biUnion (out A (K \ F))).card := by
      have cover : ({v,w'} : Finset V) ⊆ I := by intro z hz;rcases mem_insert.mp hz with rfl|l;exact hv;exact mem_singleton.mp l ▸ hw
      have sz : ({v,w'} : Finset V).card=2 := by simp [diff]
      have eq := (eq_of_subset_of_card_le cover (by omega)).trans fi
      have keep : out A K v ⊆ out A (K \ F) v := by
        intro z hz
        obtain ⟨kz,vz⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨kz,?_⟩,vz⟩
        rw [←eq]
        intro zz
        rcases mem_insert.mp zz with rfl|h'
        · exact ori _ _ vz vz
        exact off (mem_singleton.mp h' ▸ vz)
      exact count.trans ((cap v (sub hv)).trans (card_le_card (keep.trans (inc v hv))))
    by_cases ed : A x y
    · exact intact y hy x hx ne.symm (ori _ _ ed)
    exact intact x hx y hy ne ed
  by_cases ne : I.Nonempty
  · obtain ⟨x,hx⟩ := ne
    exact (show I.card≤1 by omega).trans ((del x (sub hx)).trans_le (card_le_card (inc x hx)))
  simp [not_nonempty_iff_eq_empty.mp ne]

/- Merge two matchings with disjoint target regions. -/
theorem joinLeaves (Y F B K : Finset V) (apart : Disjoint B K)
    (hy : HallOn (out A B) Y) (hf : HallOn (out A K) F) :
    HallOn (out A (B ∪ K)) (Y ∪ F) := by
  intro I sub
  let L := (I ∩ Y).biUnion (out A B)
  let R := (I \ Y).biUnion (out A K)
  have fy : I \ Y ⊆ F := by
    intro z hz
    obtain ⟨zi,zy⟩ := mem_sdiff.mp hz
    exact (mem_union.mp (sub zi)).resolve_left zy
  have lb : L ⊆ B := by
    intro z hz
    obtain ⟨_,_,ed⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp ed).1
  have rk : R ⊆ K := by
    intro z hz
    obtain ⟨_,_,ed⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp ed).1
  have cover : L ∪ R ⊆ I.biUnion (out A (B ∪ K)) := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨x,hx,e'⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).1,filter_subset_filter _ subset_union_left e'⟩
    obtain ⟨x,hx,e'⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨x,(mem_sdiff.mp hx).1,filter_subset_filter _ subset_union_right e'⟩
  have sl : (I ∩ Y).card≤L.card := hy _ inter_subset_right
  have sr : (I \ Y).card≤R.card := hf _ fy
  have := card_sdiff_add_card_inter I Y
  apply le_trans _ (card_le_card cover)
  rw [card_union_of_disjoint (Disjoint.mono lb rk apart)]
  omega

variable [Fintype V]
variable {a : Fin t → Fin c} {u : Fin 0 → Fin c} {w : Fin t → Fin t}
  {H X P : Finset V}

def Four := ∀ (x : V) (K : Finset V), x∉K → Paint A (Blank A K x) 4

structure Stage (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (H X : Finset V) : Prop where
  hc : 1<c
  ht : 2<t
  inj : Function.Injective a
  onto : Function.Surjective w
  chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber
  xt : X.card≤t
  ready : Ready A a u w 1 0 X.card
  paid : PaidOff A H X (c+t+t-1)
  back : ∀ x∈X,∀ y∈H,¬A y x
  local4 : Four A

theorem Stage.blank (st : Stage A a u w H X) (x : V) (hx : x∈X) :
    Paint A (Blank A H x) 4 := st.local4 x H (Finset.disjoint_left.mp st.paid.1 hx)

include ori in
theorem Stage.room (st : Stage A a u w H X) (q : Fin c → V) (path : Path A q)
    (F : Finset V) (cost : F.card+max 4 t<2*t) :
    HallOn (out A (H \ (univ.image q ∪ F))) X := by
  intro I ix
  by_cases live : I.Nonempty
  · obtain ⟨x,hx⟩ := live
    have miss := silent A H (univ.image q ∪ F) X I ix st.back
    have low : Paint A (Shade A H (univ.image q ∪ F) I) 4 :=
      paySubset A _ _ (fun y hy => mem_filter.mpr
        ⟨(mem_sdiff.mp (mem_sdiff.mp hy).1).1,miss _ hx _ hy⟩)
        (Stage.blank A st x (ix hx)) le_rfl
    have cut := deficitBound A ori H (univ.image q ∪ F) X I st.paid ix st.back
      (paySet A ori _) low st.chi
    have := card_union_le (univ.image q) F
    have size : (univ.image q).card=c := by rw [card_image_of_injective _ path.1];simp
    have cap := (card_le_card ix).trans st.xt
    change I.card ≤ (Reach A H (univ.image q ∪ F) I).card
    omega
  simp [not_nonempty_iff_eq_empty.mp live]

/- The small case t=3, two deletions, is handled by testing the actual
   arcs from the retained marks. -/
include ori in
theorem Stage.insideHall (st : Stage A a u w H X) (q : Fin c → V) (path : Path A q)
    (Y F : Finset V) (yx : Y ⊆ X) (small : F.card≤2)
    (guarded : 3<t ∨ F.card≤1 ∨ ∀ y∈Y,∀ v∈F,v∈H → ¬A y v) :
    HallOn (out A (H \ (univ.image q ∪ F))) Y := by
  intro I sub
  have ht := st.ht
  by_cases cost : F.card+max 4 t<2*t
  · exact Stage.room A ori st q path F cost I (sub.trans yx)
  have miss := guarded.resolve_left (by omega) |>.resolve_left (by omega)
  have eq : I.biUnion (out A (H \ (univ.image q ∪ F))) =
      I.biUnion (out A (H \ (univ.image q ∪ ∅))) := by
    apply biUnion_congr rfl
    intro y hy
    ext v
    have := miss y (sub hy) v
    simp only [out,mem_filter,mem_sdiff,mem_union,notMem_empty]
    tauto
  rw [eq]
  exact Stage.room A ori st q path ∅ (by simp;omega) I (sub.trans yx)

/- A transfer with any number of replacements, given Hall on the
   two leaf regions. The retained marks and the new parents are disjoint. -/
theorem reserveAll (a : Fin t → Fin c) (u : Fin 0 → Fin c) (w : Fin t → Fin t) :
    Ready A a u w 1 0 t := by
  intro q f path ends Z lim
  exact ⟨∅,by simp,fun _ => ∅,by simp [Packed]⟩

theorem Stage.transfer (st : Stage A a u w H X) (q : Fin c → V) (path : Path A q)
    (inside : univ.image q ⊆ H) (Y F : Finset V) (yx : Y ⊆ X)
    (ct : (Y ∪ F).card = X.card ∨ (Y ∪ F).card = t) (free : Disjoint F (univ.image q))
    (good : Safe A (Y ∪ F) (Sites a q))
    (old : HallOn (out A (H \ (univ.image q ∪ F))) Y)
    (fresh : HallOn (out A (Outer H X \ F)) F) : Placed A a u w := by
  let B := H \ (univ.image q ∪ F)
  let K := Outer H X \ F
  have off (z) (hz : z∈K) : z∉H ∧ z∉X ∧ z∉F := by
    obtain ⟨i,j⟩ := mem_sdiff.mp hz
    obtain ⟨r,s⟩ := mem_sdiff.mp i
    exact ⟨(mem_sdiff.mp r).2,s,j⟩
  have apart : Disjoint B K := Finset.disjoint_left.mpr
    fun v hv hk => (off v hk).1 (mem_sdiff.mp hv).1
  have leaves := joinLeaves A Y F B K apart old fresh
  have room : Disjoint (Y ∪ F) (univ.image q ∪ (B ∪ K)) := by
    apply Finset.disjoint_left.mpr
    intro z hz use
    rcases mem_union.mp use with h|h
    · rcases mem_union.mp hz with y|f
      · exact Finset.disjoint_left.mp st.paid.1 (yx y) (inside h)
      exact Finset.disjoint_left.mp free f h
    rcases mem_union.mp h with j|j
    · obtain ⟨zh,outside⟩ := mem_sdiff.mp j
      rcases mem_union.mp hz with y|f
      · exact Finset.disjoint_left.mp st.paid.1 (yx y) zh
      exact outside (mem_union_right _ f)
    exact (mem_union.mp hz).elim (fun y => (off _ j).2.1 (yx y)) (off _ j).2.2
  have ready : Ready A a u w 1 0 (Y ∪ F).card := by
    rcases ct with ct|ct
    · rw [ct];exact st.ready
    rw [ct];exact reserveAll A a u w
  apply afterPath A a u w st.onto st.inj st.hc ready _ _ room rfl q path subset_union_left good
  intro I sub
  apply (leaves I sub).trans
  apply card_le_card
  intro z hz
  obtain ⟨v,hv,az⟩ := mem_biUnion.mp hz
  obtain ⟨mem,ed⟩ := mem_filter.mp az
  refine mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ mem,?_⟩,ed⟩⟩
  intro on
  rcases mem_union.mp mem with zb|zk
  · exact (mem_sdiff.mp zb).2 (mem_union_left _ on)
  exact (off z zk).1 (inside on)

def Pool (H X P : Finset V) :=
  univ.filter fun v => v∉P ∧ v∉Sends A H P ∧ (v∈X ∨ 2≤(out A (Outer H X) v).card)

theorem oldPool (H X P : Finset V) (xh : Disjoint X H) :
    X \ P ⊆ Pool A H X P := by
  intro x hx
  obtain ⟨xx,xp⟩ := mem_sdiff.mp hx
  exact mem_filter.mpr ⟨mem_univ _,xp,fun h => Finset.disjoint_left.mp xh xx
    (mem_filter.mp h).1,Or.inl xx⟩

/- If t=3 and two entirely new parents are used then there is at most
   one retained mark. Neither new parent can take away one of its leaves. -/
theorem boundary (P X D H : Finset V) (ct : P.card+2≤t)
    (ds : D.card=2) (outside : ∀ v∈D,v∉Sends A H P) :
    3<t ∨ (D \ X).card≤1 ∨
      ∀ y∈P ∪ (D ∩ X),∀ v∈D \ X,v∈H → ¬A y v := by
  by_cases big : 3<t
  · exact Or.inl big
  by_cases few : (D \ X).card≤1
  · exact Or.inr (Or.inl few)
  have eq := card_sdiff_add_card_inter D X
  have empty : D ∩ X=∅ := card_eq_zero.mp (by omega)
  rw [empty,union_empty]
  refine Or.inr (Or.inr ?_)
  intro y hy v hv vh yv
  apply outside v (mem_sdiff.mp hv).1
  refine mem_filter.mpr ⟨vh,?_⟩
  intro z hz
  have same := card_le_one.mp (show P.card≤1 by omega) z hz y hy
  rwa [same]

include ori in
theorem Stage.rotate (st : Stage A a u w H X) (q : Fin c → V) (path : Path A q)
    (px : P ⊆ X) (ct : P.card+2=X.card ∨ P.card+2=t)
    (inside : univ.image q ⊆ Sends A H P) (D : Finset V) (ds : D.card=2) (sub : D ⊆ Pool A H X P)
    (good : Safe A (P ∪ D) (Sites a q)) : Placed A a u w := by
  have rule (v) (hv : v∈D) := (mem_filter.mp (sub hv)).2
  have outside (v) (hv : v∈D) := (rule v hv).2.1
  have yx : P ∪ (D ∩ X) ⊆ X := union_subset px inter_subset_right
  have decomp : P ∪ (D ∩ X) ∪ (D \ X) = P ∪ D := by
    ext z;simp only [mem_union,mem_inter,mem_sdiff];tauto
  have small := (card_le_card (show D \ X ⊆ D from sdiff_subset)).trans ds.le
  have lim := boundary A P X D H (ct.elim (fun h => h.le.trans st.xt) Eq.le) ds outside
  have old := Stage.insideHall A ori st q path _ _ yx small lim
  have fresh := twoExits A ori (Outer H X) _ small
    (fun v hv => (rule v (mem_sdiff.mp hv).1).2.2.resolve_left (mem_sdiff.mp hv).2)
  have dis : Disjoint P D := Finset.disjoint_left.mpr fun v vp vd => (rule _ vd).1 vp
  refine Stage.transfer A st q path (fun z hz => (mem_filter.mp (inside hz)).1)
    _ _ yx ?_ ?_ ?_ old fresh
  · rw [decomp,card_union_of_disjoint dis,ds];exact ct
  · exact Finset.disjoint_left.mpr fun v hv hq => outside _ (mem_sdiff.mp hv).1 (inside hq)
  rwa [decomp]

include ori in
theorem Stage.double (st : Stage A a u w H X) (q : Fin c → V) (path : Path A q)
    (px : P ⊆ X) (ct : P.card+2=X.card) (inside : univ.image q ⊆ Sends A H P)
    {v z : V} (vp : v∈Pool A H X P) (zp : z∈Pool A H X P) (ne : v≠z)
    (hit : Meets A (Sites a q) (t-X.card) v z) : Placed A a u w := by
  have sz : ({v,z} : Finset V).card=2 := by simp [ne]
  have sub : ({v,z} : Finset V) ⊆ Pool A H X P := by
    intro i hi
    rcases mem_insert.mp hi with rfl|h'
    · exact vp
    rwa [mem_singleton.mp h']
  apply Stage.rotate A ori st q path px (.inl ct) inside _ sz sub
  have all : Covers A P (Sites a q) :=
    fun p hp y hy => (mem_filter.mp (inside (onPath a q hy))).2 p hp
  have len := pairSize P (mem_filter.mp vp).2.1 (mem_filter.mp zp).2.1 ne
  apply (twoSlots A P _ ne all _).mpr hit
  rw [siteCount A a q st.inj path,len,ct]
  exact (Nat.add_sub_of_le st.xt).symm

include ori in
theorem Stage.direct (st : Stage A a u w H X) (full : X.card=t)
    (q : Fin c → V) (path : Path A q) (px : P ⊆ X) (ct : P.card+2=X.card)
    (inside : univ.image q ⊆ Sends A H P) {v z i j : V}
    (vp : v∈Pool A H X P) (zp : z∈Pool A H X P) (ne : v≠z)
    (hi : i∈Sites a q) (hj : j∈Sites a q) (diff : i≠j)
    (vi : A v i) (zj : A z j) : Placed A a u w := by
  apply Stage.double A ori st q path px ct inside vp zp ne
  rw [full,Nat.sub_self,meetDistinct]
  exact ⟨i,hi,j,hj,diff,vi,zj⟩

/- At full load t, the required number of contacts is a matching rank.
   Full load can be used even when the critical number of marks is smaller. -/
def Supply (H X P D : Finset V) (r : ℕ) :=
  (∀ x∈D, x∉P ∧ x∉Sends A H P) ∧
  ∀ F ⊆ D \ X, F.card≤r → HallOn (out A (Outer H X \ F)) F

include ori in
theorem doubleSupply (H X P : Finset V) :
    Supply A H X P (Pool A H X P) 2 := by
  refine ⟨fun v hv => ⟨(mem_filter.mp hv).2.1,(mem_filter.mp hv).2.2.1⟩,?_⟩
  intro F sub cap
  apply twoExits A ori _ F cap
  intro v hv
  obtain ⟨pool,away⟩ := mem_sdiff.mp (sub hv)
  exact (mem_filter.mp pool).2.2.2.resolve_left away

theorem separateSupply (H X P D : Finset V)
    (off : ∀ x∈D, x∉P ∧ x∉Sends A H P)
    (many : ∀ x∈D \ X, r ≤ (out A (Outer H X \ D) x).card) :
    Supply A H X P D r := by
  refine ⟨off,?_⟩
  intro F sub cap I inc
  by_cases ne : I.Nonempty
  · obtain ⟨x,hx⟩ := ne
    have fd : F ⊆ D := sub.trans sdiff_subset
    apply ((card_le_card inc).trans (cap.trans (many x (sub (inc hx))))).trans
    exact card_le_card (show out A (Outer H X \ D) x ⊆ I.biUnion (out A (Outer H X \ F))
      from fun _ hv => mem_biUnion.mpr
        ⟨x,hx,filter_subset_filter _ (sdiff_subset_sdiff Subset.rfl fd) hv⟩)
  simp [not_nonempty_iff_eq_empty.mp ne]

/- The argument uses only the r productive donors, not all of D. -/
include ori in
theorem Stage.deploy (st : Stage A a u w H X) (px : P ⊆ X) (size : P.card+r=t)
    (room : r + max 4 t < 2*t ∨ r=2) (q : Fin c → V) (path : Path A q)
    (inside : univ.image q ⊆ Sends A H P) (D : Finset V) (supply : Supply A H X P D r)
    (C : Finset V) (sub : C ⊆ D) (count : C.card=r) (matchable : HallOn (out A (Sites a q)) C) :
    Placed A a u w := by
  let Y := P ∪ (C ∩ X)
  let F := C \ X
  have yx : Y ⊆ X := union_subset px inter_subset_right
  have split : Y ∪ F=P ∪ C := by
    ext z;simp only [Y,F,mem_union,mem_inter,mem_sdiff];tauto
  have dis : Disjoint P C := Finset.disjoint_left.mpr fun v vp vc => (supply.1 v (sub vc)).1 vp
  have ct : (P ∪ C).card=t := by rw [card_union_of_disjoint dis,count,size]
  have small : F.card≤r := (card_le_card (show F ⊆ C from sdiff_subset)).trans count.le
  have outside (v) (hv : v∈C) := (supply.1 v (sub hv)).2
  have old : HallOn (out A (H \ (univ.image q ∪ F))) Y := by
    rcases room with enough|two
    · exact fun I iy => Stage.room A ori st q path F (by omega) I (iy.trans yx)
    exact Stage.insideHall A ori st q path Y F yx (by omega)
      (boundary A P X C H (by omega) (by omega) outside)
  have fresh := supply.2 F (sdiff_subset_sdiff sub Subset.rfl) small
  refine Stage.transfer A st q path (fun z hz => (mem_filter.mp (inside hz)).1) Y F yx
    (Or.inr (split ▸ ct)) ?_ ?_ old fresh
  · exact Finset.disjoint_left.mpr fun v hv hq => outside _ (mem_sdiff.mp hv).1 (inside hq)
  rw [split]
  have all : Covers A P (Sites a q) :=
    fun p hp y hy => (mem_filter.mp (inside (onPath a q hy))).2 p hp
  rw [reduction A P C _ all (b:=0) (by rw [siteCount A a q st.inj path,ct,Nat.add_zero])]
  exact fun B bc _ => matchable B bc

include ori in
theorem Stage.rank (st : Stage A a u w H X) (px : P ⊆ X) (size : P.card+r=t)
    (room : r + max 4 t < 2*t ∨ r=2) (q : Fin c → V) (path : Path A q)
    (inside : univ.image q ⊆ Sends A H P) (D : Finset V) (supply : Supply A H X P D r)
    (enough : r≤Dual (out A (Sites a q)) D) : Placed A a u w := by
  obtain ⟨C,cd,_,ok,eq⟩ := fullRank (out A (Sites a q)) D ∅ (empty_subset _)
    (by intro B sub; simp [subset_empty.mp sub])
  obtain ⟨B,bc,ct⟩ := exists_subset_card_eq (enough.trans eq.ge)
  exact Stage.deploy A ori st px size room q path inside D supply B (bc.trans cd) ct
    (fun I ib => ok I (ib.trans bc))

/- A cover of all arcs by fewer than r rows and columns together.
   Importantly, the columns are sites of one and the same spine. -/
omit [Fintype V] in
theorem cut (D S : Finset V) (small : Dual (out A S) D < r) :
    ∃ U ⊆ D,∃ T ⊆ S, U.card+T.card<r ∧
       ∀ x∈D,∀ y∈S,A x y → x∈U ∨ y∈T := by
  have h := min'_mem (D.powerset.image (fun I => (D \ I).card+(I.biUnion (out A S)).card))
    (by exact ⟨_,mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),rfl⟩⟩)
  obtain ⟨I,_,eq⟩ := mem_image.mp h
  have sub : I.biUnion (out A S) ⊆ S := by
    intro y hy
    obtain ⟨_,_,e'⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp e').1
  refine ⟨D \ I,sdiff_subset,_,sub,eq.trans_lt small,?_⟩
  intro x hx y hy ed
  by_cases h' : x∈I
  · exact Or.inr (mem_biUnion.mpr ⟨x,h',mem_filter.mpr ⟨hy,ed⟩⟩)
  exact Or.inl (mem_sdiff.mpr ⟨hx,h'⟩)

include ori in
theorem Stage.cut (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (px : P ⊆ X) (size : P.card+r=t) (room : r + max 4 t < 2*t ∨ r=2)
    (q : Fin c → V) (path : Path A q) (inside : univ.image q ⊆ Sends A H P)
    (D : Finset V) (supply : Supply A H X P D r) :
    ∃ U ⊆ D,∃ T ⊆ Sites a q, U.card+T.card<r ∧
       ∀ x∈D,∀ y∈Sites a q,A x y → x∈U ∨ y∈T :=
  Duo.cut A _ _ (lt_of_not_ge (fun high => no (Stage.rank A ori st px size room
    q path inside D supply high)))

include ori in
theorem Stage.spokes (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (px : P ⊆ X) (ct : P.card+2=X.card) (q : Fin c → V) (path : Path A q)
    (inside : univ.image q ⊆ Sends A H P) :
    (Strong A (Pool A H X P) (Sites a q) (t-X.card)).card≤1 ∨
    ∃ L ⊆ Sites a q,L.card=t-X.card+1 ∧
      ∀ x∈Strong A (Pool A H X P) (Sites a q) (t-X.card), out A (Sites a q) x=L :=
  obstruction A _ _ (fun _ hx _ hy ne hit => no
    (Stage.double A ori st q path px ct inside hx hy ne hit))

/- Actual sites only. The witnesses in this union need not lie on a
   common path, but each path has at most r-1 exceptional positions. -/
def Incoming (D : Finset V) (v : V) := D.filter fun x => A x v

noncomputable def ZoneR (a : Fin t → Fin c) (H P D : Finset V) (r : ℕ) :=
  (Sends A H P).filter fun v =>
    (Incoming A D v).card < r ∧
      ∃ q : Fin c → V, Path A q ∧ univ.image q ⊆ Sends A H P ∧ v∈Sites a q

noncomputable def PairZone (a : Fin t → Fin c) (H X P : Finset V) :=
  ZoneR A a H P (Pool A H X P) 2

include ori in
theorem Stage.marked (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (px : P ⊆ X) (size : P.card+r=t) (room : r + max 4 t < 2*t ∨ r=2)
    (q : Fin c → V) (path : Path A q) (inside : univ.image q ⊆ Sends A H P)
    (D : Finset V) (supply : Supply A H X P D r) :
    ∃ B ⊆ Sites a q, B ⊆ ZoneR A a H P D r ∧
      P.card + (D.filter (fun x => ∃ v∈B, A x v)).card < B.card := by
  obtain ⟨U,_,T,ts,lim,hit⟩ := Stage.cut A ori st no px size room q path inside D supply
  let B := Sites a q \ T
  have seen (v) (hv : v∈B) : Incoming A D v ⊆ U := by
    intro x hx
    obtain ⟨xd,ed⟩ := mem_filter.mp hx
    obtain ⟨vs,vt⟩ := mem_sdiff.mp hv
    exact (hit x xd v vs ed).resolve_right vt
  have funion : (D.filter (fun x => ∃ v∈B, A x v)) ⊆ U := by
    intro x hx
    obtain ⟨xd,v,hv,ed⟩ := mem_filter.mp hx
    exact seen v hv (mem_filter.mpr ⟨xd,ed⟩)
  have sz : B.card+T.card=t :=
    (card_sdiff_add_card_eq_card ts).trans (siteCount A a q st.inj path)
  refine ⟨B,sdiff_subset,?_,by have := card_le_card funion;omega⟩
  intro v hv
  have vs := (mem_sdiff.mp hv).1
  exact mem_filter.mpr ⟨inside (onPath a q vs),(card_le_card (seen v hv)).trans_lt
    (by omega),q,path,inside,vs⟩

include ori in
theorem Stage.lock (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (px : P ⊆ X) (size : P.card+r=t) (room : r + max 4 t < 2*t ∨ r=2)
    (D : Finset V) (supply : Supply A H X P D r) :
    ¬Paint A ((univ \ Sends A H P) ∪ ZoneR A a H P D r) (c+4*t-2) := by
  intro cheap
  have ht := st.ht
  obtain ⟨q,path,off⟩ := freshPath A ori _ cheap st.hc
    (le_trans (by exact_mod_cast (show c+(c+4*t-2)≤2*(c+t+0+t)-2 by omega)) st.chi)
  have inside : univ.image q ⊆ Sends A H P := by
    intro z hz
    by_contra bad
    exact Finset.disjoint_left.mp off hz (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,bad⟩))
  obtain ⟨B,bs,bz,more⟩ := Stage.marked A ori st no px size room q path inside D supply
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<B.card by omega)
  exact Finset.disjoint_left.mp off (onPath a q (bs hv)) (mem_union_right _ (bz hv))

include ori in
theorem Stage.high (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (px : P ⊆ X) (size : P.card+r=t) (room : r + max 4 t < 2*t ∨ r=2)
    (D : Finset V) (supply : Supply A H X P D r)
    (pay : Paint A (univ \ Sends A H P) s) (cost : s+h ≤ c+4*t-2) :
    ¬Paint A (ZoneR A a H P D r) h := by
  intro low
  exact Stage.lock A ori st no px size room D supply (paySubset A _ _ Subset.rfl
    (paintUnion A _ _ pay low) cost)

include ori in
theorem Stage.floor (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (px : P ⊆ X) (size : P.card+r=t) (room : r + max 4 t < 2*t ∨ r=2)
    (D : Finset V) (supply : Supply A H X P D r) (limit : 3*P.card+h<2*t) :
    ¬Paint A (ZoneR A a H P D r) h := by
  have pay := reuseColors A ori H X st.paid st.back P px (e:=3) (fun x hx =>
    Stage.blank A st x (px hx))
  exact Stage.high A ori st no px size room D supply pay (by omega)

include ori in
theorem Stage.forcePath (st : Stage A a u w H X) (px : P ⊆ X)
    (F : Finset V) (pay : Paint A F h) (limit : 3*P.card+h<2*t) :
    ∃ q : Fin c → V, Path A q ∧ univ.image q ⊆ Sends A H P \ F := by
  have fee := reuseColors A ori H X st.paid st.back P px (e:=3) (fun x hx =>
    Stage.blank A st x (px hx))
  obtain ⟨q,path,off⟩ := freshPath A ori _ (paintUnion A _ _ fee pay) st.hc
    (le_trans (by exact_mod_cast (show c+(c+t+t-1+3*P.card+h)≤2*(c+t+0+t)-2 by omega)) st.chi)
  refine ⟨q,path,?_⟩
  intro v hv
  have free := Finset.disjoint_left.mp off hv
  exact mem_sdiff.mpr ⟨Classical.byContradiction fun miss => free
    (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,miss⟩)),fun hit => free (mem_union_right _ hit)⟩

include ori in
theorem Stage.noCommon (st : Stage A a u w H X) (no : ¬Placed A a u w) :
    ¬Paint A (univ \ Sends A H X) (c+4*t-2) := by
  intro cheap
  have ht := st.ht
  obtain ⟨q,path,off⟩ := freshPath A ori _ cheap st.hc
    (le_trans (by exact_mod_cast (show c+(c+4*t-2)≤2*(c+t+0+t)-2 by omega)) st.chi)
  have inside : univ.image q ⊆ Sends A H X := fun z hz =>
    Classical.byContradiction fun bad => Finset.disjoint_left.mp off hz
      (mem_sdiff.mpr ⟨mem_univ _,bad⟩)
  have leaf := Stage.room A ori st q path ∅ (by simp;omega)
  rw [union_empty] at leaf
  apply no
  apply afterPath A a u w st.onto st.inj st.hc st.ready _ _ st.paid.1 rfl q path
    (fun z hz => (mem_filter.mp (inside hz)).1) _ leaf
  by_contra bad
  obtain ⟨B,bx,J,js,⟨x,hx⟩,⟨y,hy⟩,_,_,none⟩ := blocked A _ _ bad
  exact none x hx y hy ((mem_filter.mp (inside (onPath a q (js hy)))).2 _ (bx hx))

include ori in
theorem Stage.many (st : Stage A a u w H X) (no : ¬Placed A a u w) :
    2*t≤3*X.card := by
  by_contra! low
  have fee := reuseColors A ori H X st.paid st.back X Subset.rfl (e:=3) (Stage.blank A st)
  exact Stage.noCommon A ori st no (paySubset A _ _ Subset.rfl fee (by omega))

include ori in
theorem Stage.outer (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (limit : h+4*X.card≤c+4*t-2) : ¬Paint A (Outer H X) h := by
  intro low
  have pay : PaidOff A H X (X.card+h) := ⟨st.paid.1,_,le_rfl,low⟩
  have fee := reuseColors A ori H X pay st.back X Subset.rfl (e:=3) (Stage.blank A st)
  exact Stage.noCommon A ori st no (paySubset A _ _ Subset.rfl fee (by omega))

include ori in
theorem Stage.shortChoice (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (short : t≤5) :
    ∃ P ⊆ X, P.card+2=t ∧ ¬Paint A (PairZone A a H X P) (5-t) := by
  have := Stage.many A ori st no
  have ht := st.ht
  obtain ⟨P,px,ct⟩ := exists_subset_card_eq (show t-2≤X.card by omega)
  exact ⟨P,px,by omega,Stage.floor A ori st no px (r:=2) (by omega)
    (Or.inr rfl) _ (doubleSupply A ori _ _ _) (by omega)⟩


variable {Q : Finset V} {v : V}

theorem zoneIn (hv : v∈PairZone A a H X P) : v∈H :=
  (mem_filter.mp (mem_filter.mp hv).1).1

theorem zoneAll (hv : v∈PairZone A a H X P) : ∀ x∈P,A x v :=
  (mem_filter.mp (mem_filter.mp hv).1).2

theorem oneIn (hv : v∈PairZone A a H X P) :
    (Incoming A (Pool A H X P) v).card≤1 :=
  Nat.le_of_lt_succ (mem_filter.mp hv).2.1

theorem zoneMiss (xh : Disjoint X H) (many : 2≤(X \ P).card)
    (hv : v∈PairZone A a H X P) : ∃ x∈X \ P, ¬A x v := by
  by_contra! bad
  have sub : X \ P ⊆ Incoming A (Pool A H X P) v :=
    fun x hx => mem_filter.mpr ⟨oldPool A H X P xh hx,bad x hx⟩
  exact (show ¬(2:ℕ)≤1 by decide) (many.trans ((card_le_card sub).trans (oneIn A hv)))

theorem zoneAway (xh : Disjoint X H) (many : 2≤(X \ P).card)
    (sep : X \ P ⊆ Q) (hv : v∈PairZone A a H X P) : v∉Sends A H Q := by
  obtain ⟨x,hx,miss⟩ := zoneMiss A xh many hv
  exact fun hit => miss ((mem_filter.mp hit).2 x (sep hx))

include ori in
theorem Stage.exits (st : Stage A a u w H X)
    (tall : ¬Paint A (Outer H X) 9) (px : P ⊆ X) (hv : v∈PairZone A a H X P) :
    2≤(out A (Outer H X) v).card := by
  let K := Outer H X
  let T := K.filter fun z => (out A K z).card < 2
  have low (x) (hx : x∈T) : (out A T x).card < 2 :=
    lt_of_le_of_lt (card_le_card (filter_subset_filter _ (show T ⊆ K from filter_subset _ _)))
      (mem_filter.mp hx).2
  have three : Paint A T 3 := colorCost A T (sparseContact A ori T (m:=2) (by decide) low)
    (fun x e' => ori x x e' e')
  have vk : v∉K := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (zoneIn A hv)
  have four := st.local4 v K vk
  have ex (z) (hz : z∈K) (off : z∉T) : z∈Pool A H X P := by
    obtain ⟨l,r⟩ := mem_sdiff.mp hz
    exact mem_filter.mpr ⟨mem_univ _,fun h => r (px h),
      fun h => (mem_sdiff.mp l).2 (mem_filter.mp h).1,
      Or.inr (le_of_not_gt fun h => off (mem_filter.mpr ⟨hz,h⟩))⟩
  by_contra! small
  have reach : (out A K v).card<2 := small
  have fee := paintUnion A _ _ (paintUnion A _ _ three four)
    (paintUnion A _ _ (paySet A ori (out A K v)) (paySet A ori (Incoming A (Pool A H X P) v)))
  apply tall
  refine paySubset A K _ ?_ fee (by have := oneIn A hv;omega)
  intro z hz
  by_cases cheap : z∈T
  · exact mem_union_left _ (mem_union_left _ cheap)
  by_cases ed : A v z
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,ed⟩))
  by_cases rev : A z v
  · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ex z hz cheap,rev⟩))
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,ed,rev⟩))

include ori in
theorem Stage.donors (st : Stage A a u w H X)
    (tall : ¬Paint A (Outer H X) 9) (px : P ⊆ X) (qx : Q ⊆ X)
    (many : 2≤(X \ P).card) (sep : X \ P ⊆ Q) :
    PairZone A a H X P ⊆ Pool A H X Q := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,fun h => Finset.disjoint_left.mp st.paid.1 (qx h)
    (zoneIn A hz),zoneAway A st.paid.1 many sep hz,
    Or.inr (Stage.exits A ori st tall px hz)⟩

/- If all members of a donor set have an outgoing arc to a zone,
   the indegree bound turns any choice of these arcs into an injection.
   Equality of sizes would supply two distinct donors on one witness path. -/
omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem chooseInto (D Z : Finset V) (hit : ∀ x∈D,∃ y∈Z,A x y) (seed : V) :
    ∃ f : V → V, ∀ x∈D, f x∈Z ∧ A x (f x) := by
  classical
  have ex (x : V) : ∃ y : V, x∈D → y∈Z ∧ A x y := by
    by_cases hx : x∈D
    · obtain ⟨y,hy⟩ := hit x hx
      exact ⟨y,fun _ => hy⟩
    exact ⟨seed,fun no => (hx no).elim⟩
  choose f hf using ex
  exact ⟨f,hf⟩

include ori in
theorem Stage.strict (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (px : P ⊆ X) (ct : P.card+2=t) (D : Finset V) (supply : D ⊆ Pool A H X P)
    (live : (PairZone A a H X P).Nonempty)
    (hit : ∀ x∈D,∃ y∈PairZone A a H X P,A x y) :
    D.card < (PairZone A a H X P).card := by
  obtain ⟨v,hv⟩ := live
  obtain ⟨f,hf⟩ := chooseInto A D _ hit v
  have into : D.image f ⊆ PairZone A a H X P :=
    image_subset_iff.mpr (fun x hx => (hf x hx).1)
  have inj : Set.InjOn f ↑D := by
    intro x hx y hy eq
    have a' := hf x hx
    have b' := hf y hy
    exact card_le_one.mp (oneIn A a'.1) x (mem_filter.mpr ⟨supply hx,a'.2⟩)
      y (mem_filter.mpr ⟨supply hy,eq.symm ▸ b'.2⟩)
  by_contra! large
  have eq := eq_of_subset_of_card_le into (by rwa [card_image_of_injOn inj])
  obtain ⟨_,_,q,path,inside,_⟩ := mem_filter.mp hv
  obtain ⟨B,_,bz,more⟩ := Stage.marked A ori st no px ct (Or.inr rfl)
    q path inside _ (doubleSupply A ori H X P)
  let R := (Pool A H X P).filter fun x => ∃ i∈B,A x i
  have sub : B ⊆ R.image f := by
    intro i hi
    obtain ⟨x,hx,fx⟩ := mem_image.mp (eq.symm ▸ bz hi : i∈D.image f)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨supply hx,i,hi,fx ▸ (hf x hx).2⟩,fx⟩
  have bound : B.card≤R.card := (card_le_card sub).trans card_image_le
  change P.card + R.card < B.card at more
  omega


def Group (X M : Finset V) := M ⊆ X ∧ M.card=2
noncomputable def Block (a : Fin t → Fin c) (H X M : Finset V) :=
  PairZone A a H X (X \ M)

variable {M N R : Finset V}

omit [Fintype V] in
theorem Group.count (full : X.card=t) (g : Group X M) : (X \ M).card+2=t := by
  rw [←g.2,card_sdiff_add_card_eq_card g.1,full]

omit [Fintype V] in
theorem Group.rest (g : Group X M) : X \ (X \ M) = M := by
  ext z
  simp only [mem_sdiff]
  have := @g.1 z
  tauto

omit [Fintype V] in
theorem Group.separate (g : Group X M) (mn : Disjoint M N) :
    X \ (X \ M) ⊆ X \ N := by
  rw [g.rest]
  exact fun _ h => mem_sdiff.mpr ⟨g.1 h,Finset.disjoint_left.mp mn h⟩

theorem Group.apart (st : Stage A a u w H X) (g : Group X M)
    (mn : Disjoint M N) : Disjoint (Block A a H X M) (Block A a H X N) :=
  Finset.disjoint_left.mpr fun _ hv hz =>
    zoneAway A st.paid.1 (by rw [g.rest,g.2]) (g.separate mn) hv (mem_filter.mp hz).1

include ori in
theorem Stage.fromGroup (st : Stage A a u w H X)
    (tall : ¬Paint A (Outer H X) 9) (g : Group X M) (mn : Disjoint M N) :
    Block A a H X M ⊆ Pool A H X (X \ N) :=
  Stage.donors A ori st tall sdiff_subset sdiff_subset
    (by rw [g.rest,g.2]) (g.separate mn)

omit [Fintype V] [DecidableRel A] in
theorem dropColour (B : Finset V) (x : V) (cheap : Paint A (insert x B) (h+1))
    (all : ∀ y∈B,A x y) : Paint A B h := by
  obtain ⟨f,cap,proper⟩ := cheap
  have xc := cap x (mem_insert_self _ _)
  have diff (y) (hy : y∈B) :=
    proper x (mem_insert_self x B) y (mem_insert_of_mem hy) (all y hy)
  refine ⟨fun y => if f y=h then f x else f y,?_,?_⟩
  · intro y hy
    have := cap y (mem_insert_of_mem hy)
    have := diff y hy
    dsimp only;split <;> omega
  intro y hy z hz ed
  have := proper y (mem_insert_of_mem hy) z (mem_insert_of_mem hz) ed
  have := diff y hy
  have := diff z hz
  dsimp only;split <;> split <;> omega

theorem Stage.contact (st : Stage A a u w H X) (g : Group X M) (mn : Disjoint M N)
    (high : ¬Paint A (Block A a H X N) 3) {v : V} (hv : v∈Block A a H X M) :
    ∃ z∈Block A a H X N, A v z ∨ A z v := by
  obtain ⟨x,hx,miss⟩ := zoneMiss A st.paid.1 (by rw [g.rest,g.2]) hv
  have xx := (mem_sdiff.mp hx).1
  have all (z) (hz : z∈Block A a H X N) := zoneAll A hz x (g.separate mn hx)
  by_contra! bad
  have off : v∉insert x (Block A a H X N) := by
    intro hit
    rcases mem_insert.mp hit with rfl|h'
    · exact Finset.disjoint_left.mp st.paid.1 xx (zoneIn A hv)
    exact miss (all _ h')
  have thin := st.local4 _ _ off
  apply high
  apply dropColour A _ x _ all
  refine paySubset A _ _ ?_ thin le_rfl
  intro y hy
  refine mem_filter.mpr ⟨hy,?_⟩
  rcases mem_insert.mp hy with rfl|hz
  · exact ⟨st.back _ xx _ (zoneIn A hv),miss⟩
  exact bad _ hz

include ori in
theorem Stage.nextGroup (st : Stage A a u w H X)
    (tall : ¬Paint A (Outer H X) 9)
    (gm : Group X M) (gn : Group X N) (gr : Group X R)
    (mn : Disjoint M N) (mr : Disjoint M R) (nr : Disjoint N R)
    (hn : ¬Paint A (Block A a H X N) 3) (hr : ¬Paint A (Block A a H X R) 3)
    {v : V} (hv : v∈Block A a H X M) :
    (∃ z∈Block A a H X N,A v z) ∨ (∃ z∈Block A a H X R,A v z) := by
  obtain ⟨z,hz,fz⟩ := Stage.contact A st gm mn hn hv
  obtain ⟨y,hy,fy⟩ := Stage.contact A st gm mr hr hv
  rcases fz with hit|miss
  · exact Or.inl ⟨_,hz,hit⟩
  rcases fy with hit|miss'
  · exact Or.inr ⟨_,hy,hit⟩
  have zp := Stage.fromGroup A ori st tall gn mn.symm hz
  have yp := Stage.fromGroup A ori st tall gr mr.symm hy
  have same := card_le_one.mp (oneIn A hv) z (mem_filter.mpr ⟨zp,miss⟩)
    y (mem_filter.mpr ⟨yp,miss'⟩)
  exact (Finset.disjoint_left.mp (Group.apart A st gn nr) hz (same.symm ▸ hy)).elim

def Feed (D Z : Finset V) := D.filter fun v => ∃ z∈Z,A v z

include ori in
theorem Stage.less (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (full : X.card=t) (tall : ¬Paint A (Outer H X) 9)
    (gm : Group X M) (gn : Group X N) (gr : Group X R)
    (mn : Disjoint M N) (mr : Disjoint M R)
    (hm : ¬Paint A (Block A a H X M) 3) :
    (Feed A (Block A a H X N ∪ Block A a H X R) (Block A a H X M)).card <
      (Block A a H X M).card := by
  have live : (Block A a H X M).Nonempty := by
    by_contra em
    apply hm
    rw [not_nonempty_iff_eq_empty.mp em]
    exact paySubset A _ _ Subset.rfl (nilPaint A) (by decide)
  refine Stage.strict A ori st no sdiff_subset (gm.count full) _ ?_ live
    (fun x hx => (mem_filter.mp hx).2)
  exact (filter_subset _ _).trans (union_subset
    (Stage.fromGroup A ori st tall gn mn.symm)
    (Stage.fromGroup A ori st tall gr mr.symm))

/- A finite directed counting argument over three distinct pairs.
   Each low site must send to one of the other groups. Each group
   receives from strictly fewer sources than its own size. -/
include ori in
theorem Stage.triangle (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (full : X.card=t) (tall : ¬Paint A (Outer H X) 9)
    (gm : Group X M) (gn : Group X N) (gr : Group X R)
    (mn : Disjoint M N) (mr : Disjoint M R) (nr : Disjoint N R)
    (hm : ¬Paint A (Block A a H X M) 3)
    (hn : ¬Paint A (Block A a H X N) 3)
    (hr : ¬Paint A (Block A a H X R) 3) : False := by
  let I := Block A a H X M
  let J := Block A a H X N
  let K := Block A a H X R
  let L := Feed A (J ∪ K) I
  let U := Feed A (I ∪ K) J
  let W := Feed A (I ∪ J) K
  have l : L.card<I.card := Stage.less A ori st no full tall gm gn gr mn mr hm
  have u' : U.card<J.card := Stage.less A ori st no full tall gn gm gr mn.symm nr hn
  have w' : W.card<K.card := Stage.less A ori st no full tall gr gm gn mr.symm nr.symm hr
  have sub : I ∪ J ∪ K ⊆ L ∪ U ∪ W := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with vi|vj
      · rcases Stage.nextGroup A ori st tall gm gn gr mn mr nr hn hr vi with z|z
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_union_left _ vi,z⟩))
        exact mem_union_right _ (mem_filter.mpr ⟨mem_union_left _ vi,z⟩)
      rcases Stage.nextGroup A ori st tall gn gm gr mn.symm nr mr hm hr vj with z|z
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ vj,z⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_union_right _ vj,z⟩)
    rcases Stage.nextGroup A ori st tall gr gm gn mr.symm nr.symm mn hm hn h with z|z
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ h,z⟩))
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_union_right _ h,z⟩))
  have pair : Disjoint I J := Group.apart A st gm mn
  have third : Disjoint (I ∪ J) K := disjoint_union_left.mpr
    ⟨Group.apart A st gm mr,Group.apart A st gn nr⟩
  have cmp := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint third,card_union_of_disjoint pair] at cmp
  have := card_union_le L U
  omega

/- The budget is charged on the union, including the old marks themselves.
   There is no need to add the chromatic numbers of different rows. -/
def Rows (H P : Finset V) := P.biUnion fun x => insert x (Blank A H x)

def Budget (H X : Finset V) :=
  ∀ P ⊆ X, Paint A (Rows A H P) (3*P.card+1)

omit [Fintype V] in
theorem rowsInc (H P : Finset V) : P ⊆ Rows A H P :=
  fun x hx => mem_biUnion.mpr ⟨x,hx,mem_insert_self _ _⟩

theorem rowsCover (st : Stage A a u w H X) (px : P ⊆ X) :
    univ \ Sends A H P ⊆ Outer H X ∪ Rows A H P ∪ (X \ P) := by
  intro z hz
  by_cases zh : z∈H
  · have bad : ¬∀ x∈P,A x z :=
      fun ok => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨zh,ok⟩)
    push Not at bad
    obtain ⟨x,hx,miss⟩ := bad
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨x,hx,mem_insert_of_mem (mem_filter.mpr ⟨zh,miss,st.back x (px hx) z zh⟩)⟩))
  by_cases zp : z∈P
  · exact mem_union_left _ (mem_union_right _ (rowsInc A H P zp))
  by_cases zx : z∈X
  · exact mem_union_right _ (mem_sdiff.mpr ⟨zx,zp⟩)
  exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _,zh⟩,zx⟩))

include ori in
theorem Stage.costK (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (bd : Budget A H X) (low : Paint A (Outer H X) h) :
    c+4*t-2 < h+3*X.card+1 := by
  by_contra! cap
  apply Stage.noCommon A ori st no
  have paint := paintUnion A _ _ low (bd X Subset.rfl)
  have sub := rowsCover A st (show X ⊆ X from Subset.rfl)
  simp only [Finset.sdiff_self,union_empty] at sub
  exact paySubset A _ _ sub paint (by omega)

include ori in
theorem Stage.fullSize (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (bd : Budget A H X) : X.card=t := by
  obtain ⟨_,j,fee,paint⟩ := st.paid
  have lb := Stage.costK A ori st no bd (h:=j) paint
  have := st.xt
  omega

/- One colour class of the active zone can always be assigned to
   the omitted marks: every one of its vertices misses some such mark. -/
include ori in
omit [Fintype V] in
theorem refund (M Z : Finset V) (cost : Paint A Z (h+1))
    (free : ∀ v∈Z,∃ x∈M, ¬A x v ∧ ¬A v x) :
    Paint A (M ∪ Z) (M.card+h) := by
  obtain ⟨f,cap,prop⟩ := cost
  let B := Z.filter fun v => f v=h
  have single : Paint A B 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro y hy z hz ed
    obtain ⟨yz,fy⟩ := mem_filter.mp hy
    obtain ⟨zz,fz⟩ := mem_filter.mp hz
    exact (prop y yz z zz ed (fy.trans fz.symm)).elim
  have one : Paint A (Rows A B M) M.card := by
    have use := sharedUnion A ori B M (e:=0) (fun x _ =>
      paySubset A _ _ (filter_subset _ _) single le_rfl)
    simpa only [Rows,zero_add,one_mul] using use
  have rest : Paint A (Z \ B) h := by
    refine ⟨f,?_,fun y hy z hz => prop y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1⟩
    intro y hy
    obtain ⟨yz,yb⟩ := mem_sdiff.mp hy
    have ne : f y≠h := fun eq => yb (mem_filter.mpr ⟨yz,eq⟩)
    have := cap _ yz
    omega
  refine paySubset A _ _ ?_ (paintUnion A _ _ one rest) le_rfl
  intro z hz
  rcases mem_union.mp hz with zm|zz
  · exact mem_union_left _ (rowsInc A B M zm)
  by_cases zb : z∈B
  · obtain ⟨x,xm,miss⟩ := free z zz
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨x,xm,mem_insert_of_mem (mem_filter.mpr ⟨zb,miss⟩)⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨zz,zb⟩)



include ori in
theorem Stage.blockHigh (st : Stage A a u w H X) (no : ¬Placed A a u w)
    (full : X.card=t) (g : Group X M)
    (pay : Paint A (Rows A H (X \ M)) (3*(X \ M).card+1)) :
    ¬Paint A (Block A a H X M) 3 := by
  intro low
  have miss (v) (hv : v∈Block A a H X M) : ∃ x∈M, ¬A x v ∧ ¬A v x := by
    obtain ⟨x,hx,off⟩ := zoneMiss A st.paid.1 (by rw [g.rest,g.2]) hv
    exact ⟨x,g.rest ▸ hx,off,st.back _ (mem_sdiff.mp hx).1 _ (zoneIn A hv)⟩
  have pay2 := refund A ori M _ (h:=2) low miss
  obtain ⟨_,j,fee,outer⟩ := st.paid
  have whole := paintUnion A _ _ (paintUnion A _ _ outer pay) pay2
  have sub := rowsCover A st (show X \ M ⊆ X from sdiff_subset)
  rw [g.rest] at sub
  have sz := g.count full
  have := g.2
  apply Stage.lock A ori st no sdiff_subset sz (Or.inr rfl) _ (doubleSupply A ori H X _)
  refine paySubset A _ _ ?_ whole (by omega)
  intro v hv
  rcases mem_union.mp hv with vq|vb
  · rcases mem_union.mp (sub vq) with old|m'
    · exact mem_union_left _ old
    exact mem_union_right _ (mem_union_left _ m')
  exact mem_union_right _ (mem_union_right _ vb)

omit [Fintype V] in
theorem six (X : Finset V) (big : 6≤X.card) :
    ∃ M N R, Group X M ∧ Group X N ∧ Group X R ∧
      Disjoint M N ∧ Disjoint M R ∧ Disjoint N R := by
  obtain ⟨M,mx,cm⟩ := exists_subset_card_eq (show 2≤X.card by omega)
  have := card_sdiff_add_card_eq_card mx
  obtain ⟨N,nx,cn⟩ := exists_subset_card_eq (show 2≤(X \ M).card by omega)
  have := card_sdiff_add_card_eq_card nx
  obtain ⟨R,rx,cr⟩ := exists_subset_card_eq (show 2≤((X \ M) \ N).card by omega)
  exact ⟨M,N,R,⟨mx,cm⟩,⟨nx.trans sdiff_subset,cn⟩,
    ⟨rx.trans (sdiff_subset.trans sdiff_subset),cr⟩,
    Finset.disjoint_left.mpr (fun _ m' n' => (mem_sdiff.mp (nx n')).2 m'),
    Finset.disjoint_left.mpr (fun _ m' r' => (mem_sdiff.mp (mem_sdiff.mp (rx r')).1).2 m'),
    Finset.disjoint_left.mpr (fun _ n' r' => (mem_sdiff.mp (rx r')).2 n')⟩

include ori in
theorem Stage.funded (st : Stage A a u w H X) (bd : Budget A H X)
    (big : 6≤t) : Placed A a u w := by
  by_contra no
  have full := Stage.fullSize A ori st no bd
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a st.inj
  have kt : ¬Paint A (Outer H X) 9 := fun low =>
    (show ¬c+4*t-2 < 9+3*X.card+1 by omega) (Stage.costK A ori st no bd low)
  obtain ⟨M,N,R,gm,gn,gr,mn,mr,nr⟩ := six X (by omega)
  have high (U) (gu : Group X U) := Stage.blockHigh A ori st no full gu
    (bd (X \ U) sdiff_subset)
  exact Stage.triangle A ori st no full kt gm gn gr mn mr nr (high M gm) (high N gn) (high R gr)

/- The hypothesis is intrinsic to the original digraph, with no reference
   to the auxiliary critical zone, orientation or position of a branch. -/
noncomputable def ClosedMiss (D : Digraph V) (S : Finset V) :=
  S.biUnion fun x => insert x (Remote D x)

def JointBound (D : Digraph V) (t : ℕ) :=
  ∀ S : Finset V, S.card≤t → Cheap D (ClosedMiss D S) (3*S.card+1)

def Bounded (t : ℕ) :=
  ∀ S : Finset V, S.card≤t → Paint A (Rows A univ S) (3*S.card+1)

omit [Fintype V] in
theorem rowsMono (H K P : Finset V) (sub : H ⊆ K) :
    Rows A H P ⊆ Rows A K P := by
  intro z hz
  obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨x,hx,(insert_subset_insert x (filter_subset_filter _ sub)) hz⟩

theorem localOfBound (bound : Bounded A t) (ht : 1≤t) : Four A := by
  intro x K _
  have one := bound {x} (by simpa using ht)
  rw [card_singleton] at one
  refine paySubset A _ _ ?_ one le_rfl
  intro y hy
  exact mem_biUnion.mpr ⟨x,mem_singleton_self _,
    mem_insert_of_mem (filter_subset_filter _ (subset_univ K) hy)⟩

theorem ofJoint (D : Digraph V) (sub : ∀ x y,A x y → D.Adj y x)
    (irr : ∀ x, ¬A x x) (eq : fromRel A=fromRel D.Adj) (joint : JointBound D t) :
    Bounded A t := by
  intro S small
  refine paySubset A _ _ ?_ (reversePaint A sub irr _ (joint S small)) le_rfl
  intro y hy
  obtain ⟨x,hx,here⟩ := mem_biUnion.mp hy
  refine mem_biUnion.mpr ⟨x,hx,?_⟩
  rcases mem_insert.mp here with rfl|blank
  · exact mem_insert_self _ _
  by_cases ne : x=y
  · rw [ne];exact mem_insert_self _ _
  obtain ⟨_,b1,b2⟩ := mem_filter.mp blank
  have hole : ¬(fromRel D.Adj).Adj x y := by
    rw [←eq,fromRel_adj];exact fun h' => h'.2.elim b1 b2
  rw [fromRel_adj] at hole
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,Ne.symm ne,fun g => hole ⟨ne,.inl g⟩,
    fun g => hole ⟨ne,.inr g⟩⟩)

include ori in
theorem critical (hc : 1<c) (ht : 2<t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : Four A) (no : ¬Placed A a u w) :
    ∃ H X, Stage A a u w H X ∧ 2*t≤3*X.card := by
  obtain ⟨H,X,_,xt,ready,paid,back,_⟩ := dichotomy A ori a u w onto inj hc (by omega) chi no
  have st : Stage A a u w H X := ⟨hc,ht,inj,onto,chi,xt,ready,paid,back,thin⟩
  exact ⟨H,X,st,Stage.many A ori st no⟩

include ori in
theorem fundedPlaced (hc : 1<c) (ht : 6≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+t+0+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (fund : Bounded A t) : Placed A a u w := by
  by_contra no
  obtain ⟨H,X,st,_⟩ := critical A ori hc (by omega) inj onto chi
    (localOfBound A fund (by omega)) no
  apply no
  apply Stage.funded A ori st _ ht
  intro P px
  exact paySubset A _ _ (rowsMono A _ _ _ (subset_univ H))
    (fund P ((card_le_card px).trans st.xt)) le_rfl

theorem fundedHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 6≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (joint : JointBound D t) : ContainsSubdigraph D T := by
  classical
  obtain ⟨_,_,sz,_⟩ := sizes T shape (by omega)
  obtain ⟨iso,a',u',w',inj,onto,arcs⟩ := shape
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a' (inj rfl)
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have es (x y) (edge : E.Adj x y) : D.Adj y x := sub _ _ edge
  rw [mirror D] at eq
  rw [←eq,show k=c+t+0+t by omega] at chi
  have fund := ofJoint E.Adj D es (fun x g => asym x x g g) eq joint
  obtain ⟨g,gi,ga⟩ := fundedPlaced E.Adj asym (by omega) ht (inj rfl) onto (u:=u') chi fund
  exact ⟨g ∘ iso,gi.comp iso.injective,fun x y edge => es _ _ (ga _ _ (arcs _ _ edge))⟩

theorem violatingRows (D : Digraph V) (T : Digraph (Fin k)) (ht : 6≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (no : ¬ContainsSubdigraph D T) :
    ∃ S : Finset V,S.card≤t ∧ ¬Cheap D (ClosedMiss D S) (3*S.card+1) := by
  by_contra! good
  exact no (fundedHost D T ht shape chi good)

#print axioms reduction
#print axioms twoSlots
#print axioms pairSize
#print axioms meetDistinct
#print axioms obstruction
#print axioms twoExits
#print axioms joinLeaves
#print axioms Stage.blank
#print axioms Stage.room
#print axioms Stage.insideHall
#print axioms reserveAll
#print axioms Stage.transfer
#print axioms oldPool
#print axioms boundary
#print axioms Stage.rotate
#print axioms Stage.double
#print axioms Stage.direct
#print axioms doubleSupply
#print axioms separateSupply
#print axioms Stage.deploy
#print axioms Stage.rank
#print axioms cut
#print axioms Stage.cut
#print axioms Stage.spokes
#print axioms Stage.marked
#print axioms Stage.lock
#print axioms Stage.high
#print axioms Stage.floor
#print axioms Stage.forcePath
#print axioms Stage.noCommon
#print axioms Stage.many
#print axioms Stage.outer
#print axioms Stage.shortChoice
#print axioms zoneIn
#print axioms zoneAll
#print axioms oneIn
#print axioms zoneMiss
#print axioms zoneAway
#print axioms Stage.exits
#print axioms Stage.donors
#print axioms chooseInto
#print axioms Stage.strict
#print axioms Group.count
#print axioms Group.rest
#print axioms Group.separate
#print axioms Group.apart
#print axioms Stage.fromGroup
#print axioms dropColour
#print axioms Stage.contact
#print axioms Stage.nextGroup
#print axioms Stage.less
#print axioms Stage.triangle
#print axioms rowsInc
#print axioms rowsCover
#print axioms Stage.costK
#print axioms Stage.fullSize
#print axioms refund
#print axioms Stage.blockHigh
#print axioms six
#print axioms Stage.funded
#print axioms rowsMono
#print axioms localOfBound
#print axioms ofJoint
#print axioms critical
#print axioms fundedPlaced
#print axioms fundedHost
#print axioms violatingRows
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo
