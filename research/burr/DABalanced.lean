import DAExtra
/- Burr P5, DA, balanced groups. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Overlapping lists of missing arcs and comparison of six groups. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
set_option maxHeartbeats 6000000

variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {c t k n m d s r b l h p : ℕ}

variable {a : Fin t → Fin c} {u : Fin 0 → Fin c} {w : Fin t → Fin t}
  {H X P F K M N : Finset V} {q : Fin c → V}

variable {v : V} {J : Finset (Fin t)} {p₀ l₀ : Fin t → V} {G I D S : Finset V} {e : ℕ}
variable {Y U W : Finset V}


omit [Fintype V] in
theorem fixedParts (L : Finset (Fin 6)) (X : Finset V) (g : ℕ)
    (room : X.card=L.card*g) :
    ∃ f : Fin 6 → Finset V, (∀ i∈L, f i ⊆ X ∧ (f i).card=g) ∧
      X ⊆ L.biUnion f ∧ ∀ i∈L, ∀ j∈L, i≠j → Disjoint (f i) (f j) := by
  induction L using Finset.induction_on generalizing X with
  | empty =>
    have ez : X=∅ := card_eq_zero.mp (by simpa using room)
    exact ⟨fun _ => ∅,by simp,by simp [ez],by simp⟩
  | @insert i L off ih =>
    rw [card_insert_of_notMem off,Nat.add_mul,one_mul] at room
    obtain ⟨B,bx,sz⟩ := exists_subset_card_eq (show g≤X.card by omega)
    have := card_sdiff_add_card_eq_card bx
    obtain ⟨f,small,cover,apart⟩ := ih (X \ B) (by omega)
    have out (j) (hj : j∈L) : j≠i := fun e => off (e ▸ hj)
    have sep (j) (hj : j∈L) : Disjoint B (f j) :=
      Finset.disjoint_right.mpr fun _ h => (mem_sdiff.mp ((small j hj).1 h)).2
    refine ⟨fun j => if j=i then B else f j,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|jL
      · simpa using (show B ⊆ X ∧ B.card=g from ⟨bx,sz⟩)
      simp only [if_neg (out _ jL)]
      exact ⟨(small j jL).1.trans sdiff_subset,(small j jL).2⟩
    · intro x hx
      by_cases xb : x∈B
      · exact mem_biUnion.mpr ⟨i,mem_insert_self _ _,by simpa using xb⟩
      obtain ⟨j,hj,ok⟩ := mem_biUnion.mp (cover (mem_sdiff.mpr ⟨hx,xb⟩))
      exact mem_biUnion.mpr ⟨j,mem_insert_of_mem hj,by rw [if_neg (out _ hj)];exact ok⟩
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|jL
    · have kl := (mem_insert.mp hk).resolve_left (Ne.symm ne)
      simp only [if_neg (out _ kl)]
      exact sep _ kl
    simp only [if_neg (out _ jL)]
    rcases mem_insert.mp hk with rfl|kl
    · rw [if_pos rfl]
      exact (sep _ jL).symm
    rw [if_neg (out _ kl)]
    exact apart _ jL _ kl ne

variable {g j z : ℕ}
include ori in
theorem Level.crossLess (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (gh : G ⊆ H) (ih : I ⊆ H)
    (ug : U ⊆ OpenZone A a w G X X r) (wi : W ⊆ OpenZone A a w I X X r)
    (sg : Disjoint G W) (si : Disjoint I U) (size : W.card ≤ U.card)
    (saved : ∀ v∈U, ∃ x∈X, ¬A x v ∧ ∀ y∈W, A x y) :
    Almost A W d (2*(r+(t-X.card)-1)) := by
  let L := r+(t-X.card)-1
  by_cases live : U.Nonempty
  · obtain ⟨v,hv,num,_⟩ := tintRow A ori U W ∅ live size (by simp) (l:=L) (by simp) (by
      intro y hy
      have e := Level.commonIn A ori st thin slack pos gh ug si (wi hy)
      have nil : Incoming A ∅ y=∅ := by simp [Incoming]
      rw [nil,card_empty,add_zero]
      exact Nat.le_sub_one_of_lt e)
    have low := Level.commonIn A ori st thin slack pos ih wi sg (ug hv)
    have off : v∉W := Finset.disjoint_left.mp sg (mem_filter.mp (ug hv)).1
    obtain ⟨x,xx,miss,hit⟩ := saved v hv
    have vh := gh (mem_filter.mp (ug hv)).1
    have away : v∉insert x W := fun h => (mem_insert.mp h).elim
      (fun eq => Finset.disjoint_left.mp st.paid.1 xx (eq ▸ vh)) off
    have discount : Paint A (Blank A W v) d := by
      apply dropColour A _ x _ (fun y hy => hit y (mem_filter.mp hy).1)
      refine paySubset A _ _ ?_ (thin v _ away) le_rfl
      intro y hy
      rcases mem_insert.mp hy with rfl|lost
      · exact mem_filter.mpr ⟨mem_insert_self _ _,st.back _ xx _ vh,miss⟩
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp lost).1,(mem_filter.mp lost).2⟩
    refine ⟨Blank A W v,discount,?_⟩
    have sub : W \ Blank A W v ⊆ out A W v ∪ Incoming A W v := by
      intro z hz
      obtain ⟨zw,miss⟩ := mem_sdiff.mp hz
      by_cases ed : A v z
      · exact mem_union_left _ (mem_filter.mpr ⟨zw,ed⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨zw,Classical.byContradiction fun no =>
        miss (mem_filter.mpr ⟨zw,ed,no⟩)⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    unfold L at num
    omega
  rw [not_nonempty_iff_eq_empty.mp live,card_empty] at size
  exact ⟨∅,paySubset A _ _ Subset.rfl (nilPaint A) (Nat.zero_le _),
    (card_le_card sdiff_subset).trans (size.trans (Nat.zero_le _))⟩

include ori in
theorem Level.orientLess (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (P M : Finset V) (px : P ⊆ X) (mx : M ⊆ X) :
    Almost A (Strip A a w H X P M r) d (2*(r+(t-X.card)-1)) ∨
    Almost A (Strip A a w H X M P r) d (2*(r+(t-X.card)-1)) := by
  have sep (B C : Finset V) : Disjoint (Sends A H B) (Strip A a w H X C B r) :=
    Finset.disjoint_right.mpr fun _ hx => (mem_sdiff.mp hx).2
  have save (B C : Finset V) (bx : B ⊆ X) (v) (hv : v∈Strip A a w H X C B r) :
      ∃ x∈X, ¬A x v ∧ ∀ y∈Strip A a w H X B C r, A x y := by
    obtain ⟨hot,outside⟩ := mem_sdiff.mp hv
    have vh := (mem_filter.mp (mem_filter.mp hot).1).1
    have miss : ¬∀ x∈B, A x v := fun h => outside (mem_filter.mpr ⟨vh,h⟩)
    push Not at miss
    obtain ⟨x,xb,no⟩ := miss
    exact ⟨x,bx xb,no,fun y hy =>
      (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hy).1).1).2 _ xb⟩
  rcases le_total (Strip A a w H X P M r).card (Strip A a w H X M P r).card with le|le
  · exact Or.inl (Level.crossLess A ori st thin slack pos (filter_subset _ _) (filter_subset _ _)
      sdiff_subset sdiff_subset (sep M P) (sep P M) le (save P M px))
  exact Or.inr (Level.crossLess A ori st thin slack pos (filter_subset _ _) (filter_subset _ _)
    sdiff_subset sdiff_subset (sep P M) (sep M P) le (save M P mx))

include ori in
theorem Level.balancedPair (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (yx : Y ⊆ X) (uy : U ⊆ X \ Y) (szU : U.card=6*g) (room : (X \ Y).card ≤ 6*k) :
    ∃ P ⊆ X, Y ⊆ P ∧ P.card≤Y.card+2*k ∧ Y.card+2*g≤(P ∩ (Y ∪ U)).card ∧
      ∃ T : Finset V, Paint A T (4*d) ∧
        ∀ x∈X, (Strip A a w H X P {x} r \ T).card ≤ 2*(r+(t-X.card)-1) := by
  classical
  let l := 2*(r+(t-X.card)-1)
  obtain ⟨dye,dt,dc,ds⟩ := fixedParts univ U g (by simpa using szU)
  have := card_sdiff_add_card_eq_card uy
  obtain ⟨rest,rt,rc⟩ := smallBlocks univ ((X \ Y) \ U) (k-g) (by
    rw [card_univ,Fintype.card_fin];omega)
  let f (i : Fin 6) := dye i ∪ rest i
  have small (i) (hi : i∈(univ : Finset (Fin 6))) : f i ⊆ X \ Y ∧ (f i).card≤k := by
    have hi' := dt i hi
    have hi'' := rt i hi
    refine ⟨union_subset (hi'.1.trans uy) (hi''.1.trans sdiff_subset),?_⟩
    unfold f
    have := card_union_le (dye i) (rest i)
    have := card_le_card uy
    omega
  have cover : X \ Y ⊆ (univ : Finset (Fin 6)).biUnion f := by
    intro x hx
    by_cases xu : x∈U
    · obtain ⟨i,hi,mem⟩ := mem_biUnion.mp (dc xu)
      exact mem_biUnion.mpr ⟨i,hi,mem_union_left _ mem⟩
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp (rc (mem_sdiff.mpr ⟨hx,xu⟩))
    exact mem_biUnion.mpr ⟨i,hi,mem_union_right _ mem⟩
  let R (i j : Fin 6) := Almost A (Strip A a w H X (f i) (f j) r) d l
  obtain ⟨i,j,ij,dom⟩ := dominateSix R (fun i j => Level.orientLess A ori st thin slack pos _ _
    ((small i (mem_univ _)).1.trans sdiff_subset) ((small j (mem_univ _)).1.trans sdiff_subset))
  let P := Y ∪ (f i ∪ f j)
  have fi := small i (mem_univ _)
  have fj := small j (mem_univ _)
  have ip : f i ⊆ P := subset_union_left.trans subset_union_right
  have jp : f j ⊆ P := subset_union_right.trans subset_union_right
  have px : P ⊆ X := union_subset yx (union_subset (fi.1.trans sdiff_subset) (fj.1.trans sdiff_subset))
  refine ⟨P,px,subset_union_left,?_,?_,?_⟩
  · have := card_union_le Y (f i ∪ f j)
    have := card_union_le (f i) (f j)
    unfold P
    omega
  · have di := dt i (mem_univ _)
    have dj := dt j (mem_univ _)
    have un : dye i ∪ dye j ⊆ U := union_subset di.1 dj.1
    have sep : Disjoint Y (dye i ∪ dye j) :=
      Finset.disjoint_right.mpr fun _ hx => (mem_sdiff.mp (uy (un hx))).2
    have sub : Y ∪ (dye i ∪ dye j) ⊆ P ∩ (Y ∪ U) :=
      subset_inter (union_subset subset_union_left (union_subset
        (subset_union_left.trans ip) (subset_union_left.trans jp)))
        (union_subset subset_union_left (un.trans subset_union_right))
    have := card_le_card sub
    rw [card_union_of_disjoint sep,card_union_of_disjoint (ds i (mem_univ _) j (mem_univ _) ij)] at this
    omega
  let L := (univ.erase i).erase j
  have sz : L.card=4 := by
    unfold L
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ij,mem_univ j⟩),card_erase_of_mem (mem_univ i)]
    simp
  let B (z : Fin 6) := Strip A a w H X P (f z) r
  have use (z g : Fin 6) (gp : f g ⊆ P) (good : R g z) : Almost A (B z) d l := by
    have sub : Sends A H P ⊆ Sends A H (f g) := by
      intro v hv
      obtain ⟨vh,hit⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨vh,fun x hx => hit _ (gp hx)⟩
    obtain ⟨T,paid,small'⟩ := good
    have inc : B z ⊆ Strip A a w H X (f g) (f z) r :=
      sdiff_subset_sdiff (zoneMono A sub) Subset.rfl
    exact ⟨T,paid,(card_le_card (sdiff_subset_sdiff inc Subset.rfl)).trans small'⟩
  have choose (z : Fin 6) : ∃ T : Finset V, Paint A T d ∧ (z∈L → (B z \ T).card ≤ l) := by
    by_cases hz : z∈L
    · obtain ⟨zj,rest⟩ := mem_erase.mp hz
      obtain ⟨T,col,ct⟩ := (dom z (mem_erase.mp rest).1 zj).elim (use z i ip) (use z j jp)
      exact ⟨T,col,fun _ => ct⟩
    exact ⟨∅,paySubset A _ _ Subset.rfl (nilPaint A) (Nat.zero_le _),fun h => (hz h).elim⟩
  choose T col ct using choose
  have paid := paintGroups A L T (fun z _ => col z)
  rw [sz] at paid
  refine ⟨L.biUnion T,paid,?_⟩
  intro x hx
  have sub (v) (hv : v∈Strip A a w H X P {x} r) : ¬ A x v := by
    obtain ⟨hot,miss⟩ := mem_sdiff.mp hv
    have vh := (mem_filter.mp (mem_filter.mp hot).1).1
    exact fun ed => miss (mem_filter.mpr ⟨vh,by simpa using ed⟩)
  by_cases xp : x∈P
  · have ez : Strip A a w H X P {x} r=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact sub v hv ((mem_filter.mp (mem_filter.mp (mem_sdiff.mp hv).1).1).2 x xp)
    simp [ez]
  obtain ⟨z,_,xz⟩ := mem_biUnion.mp (cover (mem_sdiff.mpr ⟨hx,fun h => xp (mem_union_left _ h)⟩))
  have zi : z≠i := fun eq => xp (ip (eq ▸ xz))
  have zj : z≠j := fun eq => xp (jp (eq ▸ xz))
  have zl : z∈L := mem_erase.mpr ⟨zj,mem_erase.mpr ⟨zi,mem_univ _⟩⟩
  refine le_trans (card_le_card ?_) (ct z zl)
  intro v hv
  obtain ⟨hot,outside⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hot).1,fun h =>
    sub v hot ((mem_filter.mp h).2 x xz)⟩,fun pos' => outside (mem_biUnion.mpr ⟨z,zl,pos'⟩)⟩

include ori in
theorem Level.balance (st : Level A a u w H X s) (thin : LocalCap A 6)
    (big : 38≤X.card) (su : 7+h=n) (size : 2*n≤X.card)
    (pop : k+6*g≤r+1) (zdef : z=k+2*g) (zmin : 7≤z) (zmax : z≤n)
    (room : n≤r+1) (rad : 2*n≤r+1+z) (bound : r≤X.card)
    (slack : 6+3*r+2*NeedRow r≤3*X.card)
    (fit : BillFits 6 t X.card (X.card/2) j (7*(X.card-X.card/2)-h))
    (skip : 2*(r+(t-X.card)-1)≤X.card-r)
    (cost₀ : 12*((X.card+5)/6)+4*7+2 ≤ 2*t+X.card)
    (cost₁ : 6*(k+2*((X.card-k+5)/6))+4*6+2 ≤ 2*t+X.card+(z-7)) :
    Placed A a u w := by
  by_cases few : ∀ v∈H, (X.filter fun x => ¬ A x v).card≤r
  · refine Level.sixGroups A ori st thin (by omega) (by omega) slack (by omega) bound
      (empty_subset X) (k:=(X.card+5)/6) (h:=0) (by simp;omega) (by omega) ?_ ?_ skip (by simp;omega)
    · intro P px _
      exact reuseColors A ori _ _ st.paid st.back _ px (e:=6) (fun _ hx => Level.localCaps A st thin _ (px hx))
    · simpa using few
  push Not at few
  have cheap (v) (vh : v∈H) : Paint A (X.filter fun x => ¬A x v) 7 := by
    have off : v∉X := fun vx => Finset.disjoint_left.mp st.paid.1 vx vh
    refine paySubset A _ _ ?_ (thin v X off) le_rfl
    intro x hx
    obtain ⟨xx,miss⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xx,st.back x xx _ vh,miss⟩
  obtain ⟨v,vh,many⟩ := few
  obtain ⟨W,sub,ws⟩ := exists_subset_card_eq (show r+1≤(X.filter fun x => ¬A x v).card by omega)
  have wx := sub.trans (filter_subset _ _)
  have wc : Paint A W 7 := paySubset A _ _ sub (cheap _ vh) le_rfl
  obtain ⟨Y,yw,ys⟩ := exists_subset_card_eq (show k≤W.card by omega)
  have yx := yw.trans wx
  have := card_sdiff_add_card_eq_card yw
  have := card_sdiff_add_card_eq_card yx
  obtain ⟨U,uw,us⟩ := exists_subset_card_eq (show 6*g≤(W \ Y).card by omega)
  have uy : U ⊆ X \ Y := uw.trans (sdiff_subset_sdiff wx Subset.rfl)
  obtain ⟨P,px,yp,size',hit,T,pay,exceptions⟩ := Level.balancedPair A ori st thin slack
    (by omega) yx uy us (k:=(X.card-k+5)/6) (by omega)
  obtain ⟨Z,zz,zs⟩ := exists_subset_card_eq (show z≤(P ∩ (Y ∪ U)).card by omega)
  have zp : Z ⊆ P := zz.trans inter_subset_left
  have zw : Z ⊆ W := zz.trans (inter_subset_right.trans (union_subset yw (uw.trans sdiff_subset)))
  have zc : Paint A Z 7 := paySubset A _ _ zw wc le_rfl
  have price := Level.trimmedFee A ori st thin px zp zc (h:=z-7) (by omega)
  have paid := paintUnion A _ _ price pay
  have bill := st.bill
  have mt := st.mt
  have cap : c+(s+6*P.card-(z-7)+4*6) ≤ 2*(c+2*t)-2 := by
    have := card_le_card zp
    omega
  obtain ⟨q,path,off⟩ := freshPath A ori _ paid st.hc
    (le_trans (by exact_mod_cast cap) st.chi)
  have inside : univ.image q ⊆ Sends A H P := by
    intro v hv
    by_contra no
    exact Finset.disjoint_left.mp off hv (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,no⟩))
  by_contra no
  have deg (y) (hy : y∈Sends A H P) : X.card-r ≤ (Incoming A X y).card := by
    obtain ⟨yh,all⟩ := mem_filter.mp hy
    let M := X.filter fun x => ¬A x y
    by_contra! low
    have eq : M = X \ Incoming A X y := by
      ext x
      by_cases xx : x∈X <;> simp [M,Incoming,xx]
    have high : r<M.card := by
      rw [eq]
      have := card_sdiff_add_card_eq_card (show Incoming A X y ⊆ X from filter_subset _ _)
      omega
    obtain ⟨B,zb,bw,bc⟩ := exists_subsuperset_card_eq zw (by omega : Z.card≤n) (by omega)
    have mb : M \ (B \ Z) ⊆ M \ B := by
      intro x hx
      obtain ⟨xm,hx⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨xm,fun xb => hx (mem_sdiff.mpr ⟨xb,fun xz =>
        (mem_filter.mp xm).2 (all _ (zp xz))⟩)⟩
    have haveN : n≤(M \ B).card := by
      have := card_sdiff_add_card_eq_card zb
      have := card_le_card mb
      have := le_card_sdiff (B \ Z) M
      omega
    obtain ⟨C,cc,cs⟩ := exists_subset_card_eq haveN
    have cm := cc.trans sdiff_subset
    exact no (Level.largeOverlap A ori st thin size (bw.trans wx) (cm.trans (filter_subset _ _))
      (Finset.disjoint_right.mpr fun _ h => (mem_sdiff.mp (cc h)).2)
      (paySubset A _ _ bw wc le_rfl) (paySubset A _ _ cm (cheap _ yh) le_rfl)
      bc cs big su.le fit)
  obtain ⟨x,hx,B,bq,sub,more⟩ := Level.needStrip A ori st thin (by omega) (by omega) bound no deg path inside
  have inc : B ⊆ Strip A a w H X P {x} r \ T := fun _ hv =>
    mem_sdiff.mpr ⟨sub hv,fun vt => Finset.disjoint_left.mp off (bq hv) (mem_union_right _ vt)⟩
  exact more.not_ge ((card_le_card inc).trans ((exceptions x hx).trans skip))


abbrev Profile := ℕ × ℕ × ℕ × ℕ × ℕ

def params (i b : ℕ) : Profile :=
  match i, b with
  | 0, 0 => (18, 10, 2, 0, 21)
  | 0, 1 => (13, 1, 3, 0, 20)
  | 0, 2 => (15, 6, 2, 0, 19)
  | 0, 3 => (13, 1, 3, 0, 18)
  | 0, 4 => (15, 11, 1, 0, 17)
  | 0, 5 => (13, 5, 2, 0, 16)
  | 0, 6 => (14, 10, 1, 1, 15)
  | 0, 7 => (13, 9, 1, 0, 14)
  | 0, 8 => (12, 8, 1, 3, 13)
  | 0, 9 => (12, 12, 0, 1, 12)
  | 0, 10 => (12, 12, 0, 3, 11)
  | 0, 11 => (11, 11, 0, 2, 10)
  | 0, 12 => (10, 10, 0, 5, 9)
  | 0, 14 => (8, 8, 0, 7, 7)
  | 1, 0 => (15, 1, 3, 0, 22)
  | 1, 1 => (16, 4, 3, 0, 21)
  | 1, 2 => (13, 1, 3, 0, 20)
  | 1, 3 => (15, 6, 2, 0, 19)
  | 1, 4 => (13, 1, 3, 0, 18)
  | 1, 5 => (15, 11, 1, 0, 17)
  | 1, 6 => (13, 5, 2, 0, 16)
  | 1, 7 => (14, 10, 1, 1, 15)
  | 1, 8 => (13, 9, 1, 0, 14)
  | 1, 9 => (13, 13, 0, 2, 13)
  | 1, 10 => (13, 13, 0, 0, 12)
  | 1, 11 => (12, 12, 0, 3, 11)
  | 1, 13 => (10, 10, 0, 5, 9)
  | 1, 15 => (8, 8, 0, 7, 7)
  | 2, 0 => (18, 9, 2, 0, 22)
  | 2, 1 => (13, 1, 3, 0, 21)
  | 2, 2 => (15, 3, 3, 0, 20)
  | 2, 3 => (13, 1, 3, 0, 19)
  | 2, 4 => (15, 7, 2, 0, 18)
  | 2, 5 => (13, 4, 2, 0, 17)
  | 2, 6 => (15, 11, 1, 0, 16)
  | 2, 7 => (13, 8, 1, 0, 15)
  | 2, 8 => (13, 9, 1, 2, 14)
  | 2, 9 => (12, 8, 1, 1, 13)
  | 2, 10 => (13, 13, 0, 2, 12)
  | 2, 11 => (12, 12, 0, 1, 11)
  | 2, 12 => (11, 11, 0, 4, 10)
  | 2, 14 => (9, 9, 0, 6, 8)
  | 3, 0 => (15, 1, 3, 0, 22)
  | 3, 1 => (16, 4, 3, 0, 21)
  | 3, 2 => (13, 1, 3, 0, 20)
  | 3, 3 => (15, 6, 2, 0, 19)
  | 3, 4 => (13, 1, 3, 0, 18)
  | 3, 5 => (15, 10, 1, 0, 17)
  | 3, 6 => (13, 5, 2, 0, 16)
  | 3, 7 => (14, 10, 1, 1, 15)
  | 3, 8 => (13, 9, 1, 0, 14)
  | 3, 9 => (13, 12, 0, 2, 13)
  | 3, 10 => (12, 11, 0, 1, 12)
  | 3, 11 => (11, 10, 0, 4, 11)
  | 3, 13 => (10, 10, 0, 5, 9)
  | 3, 15 => (8, 8, 0, 7, 7)
  | 4, 0 => (18, 6, 3, 0, 23)
  | 4, 1 => (13, 1, 3, 0, 22)
  | 4, 2 => (15, 2, 3, 0, 21)
  | 4, 3 => (13, 1, 3, 0, 20)
  | 4, 4 => (15, 6, 2, 0, 19)
  | 4, 5 => (13, 1, 3, 0, 18)
  | 4, 6 => (15, 10, 1, 0, 17)
  | 4, 7 => (13, 5, 2, 0, 16)
  | 4, 8 => (14, 10, 1, 1, 15)
  | 4, 9 => (13, 9, 1, 0, 14)
  | 4, 10 => (13, 12, 0, 2, 13)
  | 4, 11 => (12, 11, 0, 1, 12)
  | 4, 12 => (12, 12, 0, 3, 11)
  | 4, 14 => (10, 10, 0, 5, 9)
  | 5, 0 => (15, 0, 4, 0, 23)
  | 5, 1 => (16, 3, 3, 0, 22)
  | 5, 2 => (13, 1, 3, 0, 21)
  | 5, 3 => (15, 3, 3, 0, 20)
  | 5, 4 => (13, 1, 3, 0, 19)
  | 5, 5 => (15, 7, 2, 0, 18)
  | 5, 6 => (13, 4, 2, 0, 17)
  | 5, 7 => (15, 11, 1, 0, 16)
  | 5, 8 => (13, 8, 1, 0, 15)
  | 5, 9 => (14, 13, 0, 1, 14)
  | 5, 10 => (13, 12, 0, 0, 13)
  | 5, 11 => (12, 11, 0, 3, 12)
  | 5, 13 => (11, 11, 0, 4, 10)
  | 5, 15 => (9, 9, 0, 6, 8)
  | 6, 0 => (18, 6, 3, 0, 23)
  | 6, 1 => (13, 1, 3, 0, 22)
  | 6, 2 => (15, 2, 3, 0, 21)
  | 6, 3 => (13, 1, 3, 0, 20)
  | 6, 4 => (15, 6, 2, 0, 19)
  | 6, 5 => (13, 1, 3, 0, 18)
  | 6, 6 => (15, 10, 1, 0, 17)
  | 6, 7 => (13, 5, 2, 0, 16)
  | 6, 8 => (15, 14, 0, 0, 15)
  | 6, 9 => (13, 9, 1, 0, 14)
  | 6, 10 => (13, 12, 0, 2, 13)
  | 6, 11 => (13, 13, 0, 0, 12)
  | 6, 12 => (12, 12, 0, 3, 11)
  | 6, 14 => (10, 10, 0, 5, 9)

  | _, _ => (0,0,0,0,0)

abbrev CheckBill (t m : ℕ) (p : Profile) : Prop :=
  let n := p.1
  let k := p.2.1
  let g := p.2.2.1
  let j := p.2.2.2.1
  let r := p.2.2.2.2
  let z := k+2*g
  38≤m ∧ 7+(n-7)=n ∧ 2*n≤m ∧ k+6*g≤r+1 ∧ 7≤z ∧ z≤n ∧ n≤r+1 ∧
    2*n≤r+1+z ∧ r≤m ∧ 6+3*r+2*NeedRow r≤3*m ∧
    BillFits 6 t m (m/2) j (7*(m-m/2)-(n-7)) ∧
    2*(r+(t-m)-1)≤m-r ∧ 12*((m+5)/6)+4*7+2 ≤ 2*t+m ∧
    6*(k+2*((m-k+5)/6))+4*6+2 ≤ 2*t+m+(z-7)

theorem profileCheck : ∀ i : Fin 7, ∀ b : Fin 16,
    ((63+i.val-b.val)%2=0 → b.val≤11) →
    CheckBill (63+i.val) (63+i.val-b.val) (params i.val b.val) := by
  unfold CheckBill BillFits
  decide +kernel

include ori in
theorem sevenBalancedPlaced (hc : 1<c) (ht : 63≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A 6) : Placed A a u w := by
  by_cases ht0 : 70≤t
  · exact sevenExtraPlaced A ori hc (Or.inr ht0) inj onto chi thin
  by_contra no
  obtain ⟨H,X,s,st,bd,par⟩ := sevenShort A ori hc (by omega) inj onto chi thin no
  have := st.mt
  apply no
  let i : Fin 7 := ⟨t-63,by omega⟩
  let b : Fin 16 := ⟨t-X.card,by omega⟩
  have ti : 63+i.val=t := by unfold i;simp;omega
  have bm : t-b.val=X.card := by unfold b;simp;omega
  have good := profileCheck i b
  rw [ti,bm] at good
  have ev : X.card%2=0 → b.val≤11 := by
    intro h
    exact par ⟨X.card/2,by omega⟩
  obtain ⟨big,su,size,pop,zmin,zmax,room,rad,bound,slack,fit,skip,cost₀,cost₁⟩ := good ev
  exact Level.balance A ori st thin big su size pop rfl zmin zmax room rad bound slack fit skip cost₀ cost₁

theorem sevenBalancedHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 63≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) 7) : ContainsSubdigraph D T := by
  apply liftCap D T (d:=6) (by omega : 1<t) _ shape chi small
  intro R inst asym a' u' w' hc inj onto col cap
  rw [show c+t+0+t=c+2*t by omega] at col
  exact sevenBalancedPlaced R asym hc ht inj onto col cap



#print axioms fixedParts
#print axioms Level.crossLess
#print axioms Level.orientLess
#print axioms Level.balancedPair
#print axioms Level.balance
#print axioms profileCheck
#print axioms sevenBalancedPlaced
#print axioms sevenBalancedHost
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
