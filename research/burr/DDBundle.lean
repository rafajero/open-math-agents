import DCBundle
/- Burr P5, DD. Uniform palettes and simultaneous domination.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {c t k n m d s r b l h p : ℕ}

variable {a : Fin t → Fin c} {u : Fin 0 → Fin c} {w : Fin t → Fin t}
  {H X P F K M N : Finset V} {q : Fin c → V}

variable {v : V} {J : Finset (Fin t)} {p₀ l₀ : Fin t → V} {G I D S : Finset V} {e : ℕ}
variable {Y U W : Finset V}

variable {f₀ i j : ℕ}
variable {g z : ℕ}


/- A large number of missed marks is globally cheap, even when
   the individual lists have unbounded size. -/
omit [Fintype V] in
include ori in
theorem paletteClique (thin : LocalCap A d) (U : Finset V) :
    ∃ C ⊆ U, (∀ x∈C, ∀ y∈C, x≠y → A x y ∨ A y x) ∧ Paint A U (C.card*(d+1)) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases live : U.Nonempty
    · obtain ⟨x,hx⟩ := live
      let T := insert x (Blank A (U.erase x) x)
      have xt : x∈T := mem_insert_self _ _
      have less : U \ T ⊂ U := ⟨sdiff_subset,fun bad => (mem_sdiff.mp (bad hx)).2 xt⟩
      obtain ⟨C,sub,cl,pay⟩ := ih _ less
      have xc : x∉C := fun h => (mem_sdiff.mp (sub h)).2 xt
      have cover := share A (U.erase x) x (thin x _ (notMem_erase _ _)) (fun h => ori x x h h)
      have touch (y) (hy : y∈C) : A x y ∨ A y x := by
        obtain ⟨yu,yt⟩ := mem_sdiff.mp (sub hy)
        by_contra! neg
        exact yt (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨by rintro rfl;contradiction,yu⟩,neg⟩))
      refine ⟨insert x C,insert_subset hx (sub.trans sdiff_subset),?_,?_⟩
      · intro y hy z hz ne
        rcases mem_insert.mp hy with ey|yy <;> rcases mem_insert.mp hz with ez|zz
        · exact (ne (ey.trans ez.symm)).elim
        · rw [ey];exact touch _ zz
        · rw [ez];exact (touch _ yy).symm
        exact cl _ yy _ zz ne
      rw [card_insert_of_notMem xc,Nat.add_mul,one_mul]
      exact paySubset A _ _ (by rw [sdiff_union_self_eq_union];exact subset_union_left)
        (paintUnion A _ _ pay cover) le_rfl
    rw [not_nonempty_iff_eq_empty.mp live]
    exact ⟨∅,Subset.rfl,by simp,by simpa using nilPaint A⟩

include ori in
theorem Level.expensiveColumns (st : Level A a u w H X s) (thin : LocalCap A d)
    (wide : X.card < 4*(r+1)) :
    Paint A (H.filter fun y => (Incoming A X y).card < X.card-r) (4*(d+1)*(d+1)) := by
  let U := H.filter fun y => (Incoming A X y).card < X.card-r
  obtain ⟨C,sub,cl,pay⟩ := paletteClique A ori thin U
  have col (x) (hx : x∈X) : (C.filter fun y => ¬ A x y).card ≤ d+1 := by
    obtain ⟨f,lim,ok⟩ := thin x H (Finset.disjoint_left.mp st.paid.1 hx)
    have into : (C.filter fun y => ¬ A x y) ⊆ Blank A H x := by
      intro y hy
      obtain ⟨yc,no⟩ := mem_filter.mp hy
      have yh := (mem_filter.mp (sub yc)).1
      exact mem_filter.mpr ⟨yh,no,st.back x hx _ yh⟩
    have bound := card_le_card_of_injOn (s:=C.filter fun y => ¬ A x y) (t:=range (d+1)) f
      (fun y hy => mem_range.mpr (lim y (into hy))) (by
        intro y hy z hz eq
        by_contra ne
        rcases cl y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 ne with yz|zy
        · exact ok y (into hy) z (into hz) yz eq
        exact ok z (into hz) y (into hy) zy eq.symm)
    rwa [card_range] at bound
  have row (y) (hy : y∈C) : r+1≤(X.filter fun x => ¬ A x y).card := by
    have low := (mem_filter.mp (sub hy)).2
    have eq := card_filter_add_card_filter_not (s:=X) (fun x => A x y)
    unfold Incoming at low
    omega
  have ct : C.card*(r+1)≤X.card*(d+1) := by
    have lo := sum_le_sum (s:=C) (fun y hy => row y hy)
    have hi := sum_le_sum (s:=X) (fun x hx => col x hx)
    simp only [card_filter,sum_const,smul_eq_mul] at lo hi
    rw [sum_comm] at lo
    exact lo.trans hi
  have cmp : C.card ≤ 4*(d+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<r+1 by omega)
    exact ct.trans ((Nat.mul_le_mul_right (d+1) wide.le).trans (by rw [Nat.mul_right_comm 4]))
  exact paySubset A _ _ Subset.rfl pay (Nat.mul_le_mul_right _ cmp)


/- With h rounds there is a dominating set for any number of groups
   strictly below 2^h. -/
theorem rowCover {α : Type} [DecidableEq α] (R : α → α → Prop)
    (total : ∀ i j, R i j ∨ R j i) (L : Finset α) (sz : L.card<2^h) :
    ∃ S ⊆ L, S.card≤h ∧ ∀ y∈L, ∃ x∈S, R x y := by
  classical
  induction h generalizing L with
  | zero =>
    have eq := card_eq_zero.mp (show L.card=0 by rw [pow_zero] at sz;omega)
    subst L
    exact ⟨∅,Subset.rfl,by simp⟩
  | succ h ih =>
    by_cases live : L.Nonempty
    · let weight (x y) : ℕ := if R x y then 1 else 0
      have big : ∃ x∈L, L.card ≤ 2*(L.filter (R x)).card := by
        by_contra! small
        have tot := sum_lt_sum_of_nonempty live small
        simp only [card_filter,← Finset.mul_sum, sum_const, smul_eq_mul] at tot
        have low : L.card*L.card ≤ 2*∑ x∈L, ∑ y∈L, weight x y := by
          have pair (x y) : 1≤weight x y+weight y x := by
            rcases total x y with xy|yx
            · simp [weight,xy]
            simp [weight,yx]
          have k := sum_le_sum (s:=L) (fun x _ => sum_le_sum (s:=L) (fun y _ => pair x y))
          simp only [sum_const, smul_eq_mul, mul_one, sum_add_distrib] at k
          rw [sum_comm (f:=fun x y => weight y x)] at k
          rwa [two_mul]
        exact tot.not_ge low
      obtain ⟨x,xl,hi⟩ := big
      have size := card_sdiff_add_card_eq_card (show L.filter (R x) ⊆ L from filter_subset _ _)
      rw [pow_succ] at sz
      obtain ⟨S,su,sm,hit⟩ := ih (L \ L.filter (R x)) (by omega)
      refine ⟨insert x S,insert_subset xl (su.trans sdiff_subset),(card_insert_le _ _).trans
        (Nat.succ_le_succ sm),?_⟩
      intro y yl
      by_cases ed : R x y
      · exact ⟨x,mem_insert_self _ _,ed⟩
      obtain ⟨z,zs,zy⟩ := hit y (mem_sdiff.mpr ⟨yl,fun h => ed (mem_filter.mp h).2⟩)
      exact ⟨z,mem_insert_of_mem zs,zy⟩
    rw [not_nonempty_iff_eq_empty.mp live]
    exact ⟨∅,Subset.rfl,by simp⟩

omit [Fintype V] in
theorem smallGroupsDD (L : Finset (Fin g)) (X : Finset V) (k : ℕ)
    (room : X.card≤L.card*k) :
    ∃ f : Fin g → Finset V, (∀ i∈L, f i ⊆ X ∧ (f i).card≤k) ∧ X ⊆ L.biUnion f := by
  induction L using Finset.induction_on generalizing X with
  | empty =>
    have ez : X=∅ := card_eq_zero.mp (by simpa using room)
    exact ⟨fun _ => ∅,by simp,by simp [ez]⟩
  | @insert i L off ih =>
    rw [card_insert_of_notMem off,Nat.add_mul,one_mul] at room
    obtain ⟨B,bx,sz⟩ := exists_subset_card_eq (min_le_left X.card k)
    have := card_sdiff_add_card_eq_card bx
    obtain ⟨f,small,cover⟩ := ih (X \ B) (by omega)
    refine ⟨fun j => if j=i then B else f j,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|jL
      · simpa using (show B ⊆ X ∧ B.card≤k from ⟨bx,by omega⟩)
      simp only [if_neg (show j≠i from fun eq => off (eq ▸ jL))]
      exact ⟨(small j jL).1.trans sdiff_subset,(small j jL).2⟩
    intro x hx
    by_cases xb : x∈B
    · exact mem_biUnion.mpr ⟨i,mem_insert_self _ _,by simpa using xb⟩
    obtain ⟨j,hj,ok⟩ := mem_biUnion.mp (cover (mem_sdiff.mpr ⟨hx,xb⟩))
    exact mem_biUnion.mpr ⟨j,mem_insert_of_mem hj,by
      rw [if_neg (show j≠i from fun eq => off (eq ▸ hj))];exact ok⟩

omit [Fintype V] [DecidableRel A] in
theorem paintGroupsDD (L : Finset (Fin g)) (f : Fin g → Finset V) (small : ∀ i∈L, Paint A (f i) n) :
    Paint A (L.biUnion f) (L.card*n) := by
  induction L using Finset.induction_on with
  | empty => simpa using nilPaint A
  | @insert i L off ih =>
    rw [biUnion_insert,card_insert_of_notMem off,Nat.add_mul,one_mul,add_comm]
    exact paintUnion A _ _ (small i (mem_insert_self _ _)) (ih (fun j hj => small _ (mem_insert_of_mem hj)))


omit [Fintype V] in
theorem boundParts {α : Type} (L : Finset α) (f : α → Finset V)
    (small : ∀ i∈L, (f i).card≤n) : (L.biUnion f).card ≤ L.card*n :=
  card_biUnion_le.trans (by simpa using sum_le_sum (s:=L) small)

include ori in
theorem Level.manyGroups (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (scale : g<2^h) (room : X.card≤g*k) :
    ∃ P ⊆ X, P.card ≤ h*k ∧ ∃ T W : Finset V, Paint A T (g*(d+1)) ∧
      W ⊆ OpenZone A a w H X X r ∧ W.card≤g*(2*t) ∧
      ∀ x∈X, ∀ l, l≤r → Band A a w H X P {x} r l ⊆ T ∪ W := by
  classical
  obtain ⟨f,small,cover⟩ := smallGroupsDD (univ : Finset (Fin g)) X k (by simpa using room)
  let R (i j : Fin g) := Almost A (Strip A a w H X (f i) (f j) r) (d+1) (2*(r+(t-X.card)-1))
  obtain ⟨S,_,ss,dom⟩ := rowCover R (fun i j => Level.orient A ori st thin slack pos _ _) univ
    (by simpa using scale)
  let P := S.biUnion f
  have px : P ⊆ X := by
    intro y hy
    obtain ⟨i,_,yi⟩ := mem_biUnion.mp hy
    exact (small i (mem_univ _)).1 yi
  have price : P.card≤h*k := (boundParts S f (fun i _ => (small i (mem_univ _)).2)).trans
    (Nat.mul_le_mul_right _ ss)
  have cut (j : Fin g) : Almost A (Strip A a w H X P (f j) r) (d+1) (2*t) := by
    obtain ⟨i,is,win⟩ := dom j (mem_univ _)
    obtain ⟨T,dye,sz⟩ := win
    have ip : f i ⊆ P := fun _ hy => mem_biUnion.mpr ⟨i,is,hy⟩
    have comp : Strip A a w H X P (f j) r ⊆ Strip A a w H X (f i) (f j) r :=
      bandMono A (a:=a) (w:=w) (H:=H) (X:=X) (N:=f j) (r:=r) (l:=r) ip
    refine ⟨T,dye,(card_le_card (sdiff_subset_sdiff comp Subset.rfl)).trans (sz.trans ?_)⟩
    have := st.mt
    omega
  choose T dye size using cut
  let B (j : Fin g) := Strip A a w H X P (f j) r \ T j
  have cost := paintGroupsDD A univ T (fun j _ => dye j)
  have bill := boundParts univ B (fun j _ => size j)
  rw [card_univ,Fintype.card_fin] at cost bill
  refine ⟨P,px,price,_,_,cost,?_,bill,?_⟩
  · intro v hv
    obtain ⟨j,_,vb⟩ := mem_biUnion.mp hv
    exact narrowMono A (G:=Sends A H P) (filter_subset _ _) (le_refl r)
      (mem_sdiff.mp (mem_sdiff.mp vb).1).1
  intro x xx l le v hv
  obtain ⟨j,ju,xj⟩ := mem_biUnion.mp (cover xx)
  by_cases vt : v∈T j
  · exact mem_union_left _ (mem_biUnion.mpr ⟨j,ju,vt⟩)
  obtain ⟨hot,miss⟩ := mem_sdiff.mp hv
  exact mem_union_right _ (mem_biUnion.mpr ⟨j,ju,mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨narrowMono A Subset.rfl le hot,fun good => miss (mem_filter.mpr
      ⟨(mem_filter.mp good).1,by simpa using (mem_filter.mp good).2 x xj⟩)⟩,vt⟩⟩)


/- Remove large non-neighbourhoods only as long as their cost is
   paid for by a proportional reduction in the residual order. -/
omit [Fintype V] in
include ori in
theorem peelBlanks (thin : LocalCap A d) (W : Finset V) (h : ℕ) :
    ∃ U ⊆ W, ∃ n : ℕ, n*h+U.card≤W.card ∧ Paint A (W \ U) (n*(d+1)) ∧
      ∀ x∈U, (Blank A U x).card≤h := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases stop : ∀ x∈W, (Blank A W x).card≤h
    · exact ⟨W,Subset.rfl,0,by simp,by simpa using nilPaint A,stop⟩
    push Not at stop
    obtain ⟨x,hx,many⟩ := stop
    let B := Blank A W x
    have bx : x∈B := mem_filter.mpr ⟨hx,fun e => ori x x e e,fun e => ori x x e e⟩
    have sub : B ⊆ W := filter_subset _ _
    have pay : Paint A B (d+1) := by
      refine paySubset A _ _ ?_ (share A _ x (thin x (W.erase x) (notMem_erase _ _))
        (fun h => ori x x h h)) le_rfl
      intro y hy
      obtain ⟨yw,abs⟩ := mem_filter.mp hy
      by_cases eq : y=x
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨eq,yw⟩,abs⟩)
    obtain ⟨U,us,n,cost,col,small⟩ := ih (W \ B) ⟨sdiff_subset,fun bad => (mem_sdiff.mp (bad hx)).2 bx⟩
    refine ⟨U,us.trans sdiff_subset,n+1,?_,?_,small⟩
    · have := card_sdiff_add_card_eq_card sub
      change h<B.card at many
      rw [Nat.add_mul,one_mul]
      omega
    rw [Nat.add_mul,one_mul]
    refine paySubset A _ _ ?_ (paintUnion A _ _ col pay) le_rfl
    intro y hy
    by_cases yb : y∈B
    · exact mem_union_right _ yb
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,yb⟩,(mem_sdiff.mp hy).2⟩)

omit [Fintype V] [DecidableEq V] in
theorem weightedSource (U : Finset V) (live : U.Nonempty)
    (small : ∀ x∈U, (Blank A U x).card≤h) (f : V → ℕ) (bound : ∀ x∈U,f x ≤ i) :
    ∃ x∈U, (∑ y∈U, f y) ≤ 2*(∑ y∈U, if A x y then f y else 0)+h*i := by
  let O x := ∑ y∈U, if A x y then f y else 0
  let I x := ∑ y∈U, if A y x then f y else 0
  have pick : ∃ x∈U, I x ≤ O x := by
    by_contra! no
    obtain ⟨v,hv⟩ := live
    have some : ∃ y∈U, 0 < f y := by
      by_contra! zero
      have e : I v=0 := sum_eq_zero (by
        intro y hy
        have fy := zero y hy
        simp [show f y=0 by omega])
      have := no v hv
      omega
    obtain ⟨y,hy,fy⟩ := some
    have strict : ∑ x∈U, f x*O x < ∑ x∈U, f x*I x := sum_lt_sum
      (fun x hx => Nat.mul_le_mul_left _ (no x hx).le) ⟨y,hy,Nat.mul_lt_mul_of_pos_left (no _ hy) fy⟩
    apply strict.ne
    simp only [O,I,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      by_cases ed : A y x <;> simp [ed,mul_comm]
  obtain ⟨x,hx,best⟩ := pick
  have low : ∑ y∈Blank A U x, f y ≤ h*i := by
    have up := sum_le_card_nsmul (Blank A U x) f i (fun y hy => bound y (mem_filter.mp hy).1)
    rw [smul_eq_mul] at up
    exact up.trans (Nat.mul_le_mul_right i (small x hx))
  have cover : ∑ y∈U, f y ≤ O x+I x+∑ y∈Blank A U x,f y := by
    unfold O I Blank
    rw [sum_filter,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro y _
    by_cases a : A x y <;> by_cases b : A y x <;> simp [a,b]
  refine ⟨x,hx,?_⟩
  change _ ≤ 2*O x+_
  omega

/-- Twice the shortfall from a half share, clipped at zero. -/
def lagDD (i : ℕ) (P : Finset V) (v : V) := i-2*(Incoming A P v).card

omit [Fintype V] in
theorem stepLag (P : Finset V) (x : V) (off : x∉P) (y : V) :
    lagDD A (i+1) (insert x P) y ^ 2 + 4*(if A x y then lagDD A i P y else 0)
      ≤ lagDD A i P y ^ 2 + 2*lagDD A i P y + 1 := by
  have fresh : x∉Incoming A P y := fun h => off (mem_filter.mp h).1
  by_cases ed : A x y
  · have eq : Incoming A (insert x P) y=insert x (Incoming A P y) := by
      simp [Incoming,filter_insert,ed]
    have recu : lagDD A (i+1) (insert x P) y=lagDD A i P y-1 := by
      unfold lagDD
      rw [eq,card_insert_of_notMem fresh]
      omega
    rw [recu,if_pos ed]
    generalize lagDD A i P y=z
    cases z with
    | zero => decide
    | succ z => simp only [Nat.succ_sub_one]; nlinarith
  have eq : Incoming A (insert x P) y=Incoming A P y := by simp [Incoming,filter_insert,ed]
  have recu : lagDD A (i+1) (insert x P) y≤lagDD A i P y+1 := by unfold lagDD;rw [eq];omega
  rw [if_neg ed]
  nlinarith [Nat.pow_le_pow_left recu 2]


omit [Fintype V] in
theorem chooseDonors (W : Finset V) (small : ∀ x∈W, (Blank A W x).card≤h)
    (lim : i ≤ p) :
    ∃ P ⊆ W, P.card ≤ i ∧
      (∑ y∈W \ P, lagDD A i P y ^ 2) ≤ i*(W.card+2*(h*p)) := by
  induction i with
  | zero => exact ⟨∅,empty_subset _,by simp [lagDD]⟩
  | succ i ih =>
    obtain ⟨P,pw,size,prev⟩ := ih (by omega)
    let Z := W \ P
    by_cases live : Z.Nonempty
    · have thin (x) (hx : x∈Z) : (Blank A Z x).card ≤ h :=
        (card_le_card (filter_subset_filter _ (show Z ⊆ W from sdiff_subset))).trans
          (small x (mem_sdiff.mp hx).1)
      obtain ⟨x,hx,good⟩ := weightedSource A Z live thin (lagDD A i P)
        (i:=i) (fun _ _ => Nat.sub_le _ _)
      obtain ⟨xw,xp⟩ := mem_sdiff.mp hx
      refine ⟨insert x P,insert_subset xw pw,(card_insert_le _ _).trans (by omega),?_⟩
      have sub : W \ insert x P ⊆ Z :=
        sdiff_subset_sdiff Subset.rfl (subset_insert _ _)
      apply (sum_le_sum_of_subset sub).trans
      have next := sum_le_sum (s:=Z) (fun y _ => stepLag A (i:=i) P x xp y)
      simp only [sum_add_distrib,←Finset.mul_sum,sum_const,smul_eq_mul,mul_one] at next
      have card : Z.card≤W.card := card_le_card sdiff_subset
      have := Nat.mul_le_mul_left h (show i ≤ p by omega)
      rw [Nat.succ_mul]
      change (∑ y∈Z, lagDD A i P y ^ 2) ≤ _ at prev
      omega
    refine ⟨P,pw,by omega,?_⟩
    change (∑ y∈Z, _ ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp live,sum_empty]
    exact Nat.zero_le _

omit [Fintype V] in
theorem donorCover (W : Finset V) (small : ∀ x∈W, (Blank A W x).card≤h)
    (gap : m+4*l≤2*p) (cost : 4*(p*(W.card+2*(h*p))) ≤ n*(m*m)) (pos : 0<m) :
    ∃ P ⊆ W, P.card ≤ p ∧ ∃ B : Finset V, B.card≤n ∧
      ∀ y∈W, y∉P → y∉B → l≤ (Incoming A P y).card := by
  obtain ⟨P,pw,sz,energy⟩ := chooseDonors A W small (le_refl p)
  let B := (W \ P).filter fun y => (Incoming A P y).card < l
  refine ⟨P,pw,sz,B,?_,fun y yw yp yb => le_of_not_gt fun lo =>
    yb (mem_filter.mpr ⟨mem_sdiff.mpr ⟨yw,yp⟩,lo⟩)⟩
  have single (y) (hy : y∈B) : m*m≤4*(lagDD A p P y ^ 2) := by
    have := (mem_filter.mp hy).2
    have le : m≤2*lagDD A p P y := by unfold lagDD;omega
    exact (Nat.mul_self_le_mul_self le).trans (by apply le_of_eq;ring)
  have lo := sum_le_sum (s:=B) (fun y hy => single y hy)
  rw [sum_const,smul_eq_mul,←Finset.mul_sum] at lo
  have total := (sum_le_sum_of_subset (f:=fun y => lagDD A p P y ^ 2)
    (show B ⊆ W \ P from filter_subset _ _)).trans energy
  exact Nat.le_of_mul_le_mul_right (lo.trans ((Nat.mul_le_mul_left 4 total).trans cost))
    (Nat.mul_pos pos pos)

include ori in
theorem Level.pathLayer (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (hm : 5≤X.card) (lim : r≤X.card)
    (no : ¬Placed A a u w)
    (deg : ∀ v∈univ.image q, X.card-r ≤ (Incoming A X v).card)
    (path : Path A q) (inside : univ.image q ⊆ Sends A H P) :
    ∃ x∈X, ∃ B ⊆ univ.image q, B ⊆ Band A a w H X P {x} r (B.card-(X.card-r)) ∧ B ⊆ OpenZone A a w (univ.image q) X X r ∧ X.card-r<B.card ∧ B.card≤X.card := by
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
  have high := rankFromColumns A S X sz (r:=r) (fun _ hv => deg _ (on hv))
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
    have seen := deg v (on (bs hv))
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<B.card by omega)
  refine ⟨x,xx,B,bs.trans on,?_,?_,(many v hv).2⟩
  case refine_2 =>
    intro y hy
    obtain ⟨lo,_,up⟩ := many y hy
    exact mem_filter.mpr ⟨on (bs hy),q,F,J,p,l,pairs,Subset.rfl,bs hy,lo.trans_le (by omega)⟩
  intro y hy
  have vq := on (bs hy)
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨inside vq,q,F,J,p,l,pairs,inside,bs hy,(many y hy).1⟩,?_⟩
  intro all
  exact off (mem_filter.mpr ⟨mem_union_left _ xx,y,hy,(mem_filter.mp all).2 x (mem_singleton_self _)⟩)


include ori in
theorem Level.screened (st : Level A a u w H X s)
    (thin : LocalCap A d) (cash : d+3+r≤2*X.card) (hm : 5≤X.card)
    (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r) (wide : X.card<4*(r+1))
    (px : P ⊆ X) (wp : W ⊆ OpenZone A a w H X X r) (paid : Paint A T n)
    (screen : ∀ x∈X, ∀ l, l≤r → Band A a w H X P {x} r l ⊆ T ∪ W)
    (uw : U ⊆ W) (thinU : ∀ x∈U, (Blank A U x).card≤h)
    (discard : Paint A (W \ U) j)
    (gap : X.card+4*(r+(t-X.card))≤2*p)
    (cost : 4*(p*(U.card+2*(h*p)))≤e*(X.card*X.card))
    (budget : d*P.card+4*(d+1)*(d+1)+n+j+p+e+2≤2*t+X.card) :
    Placed A a u w := by
  by_contra no
  obtain ⟨S,su,sz,B,bc,all⟩ := donorCover A U thinU gap cost st.pos
  have fee := reuseColors A ori _ _ st.paid st.back _ px (e:=d)
    (fun _ hx => Level.localCaps A st thin _ (px hx))
  have heavy := Level.expensiveColumns A ori st thin wide
  have keep := paintUnion A _ _ (paintUnion A _ _ (paintUnion A _ _ (paintUnion A _ _
    (paintUnion A _ _ fee heavy) paid) discard) (paySet A ori S)) (paySet A ori B)
  have mt := st.mt
  have bill := st.bill
  have bound : c+(s+d*P.card+4*(d+1)*(d+1)+n+j+S.card+B.card)≤2*(c+2*t)-2 := by omega
  obtain ⟨q,path,off⟩ := freshPath A ori _ keep st.hc
    (le_trans (by exact_mod_cast bound) st.chi)
  have outside (y) (hy : y∈univ.image q) := Finset.disjoint_left.mp off hy
  have clear (y) (hy : y∈univ.image q) : y∈Sends A H P ∧
      X.card-r ≤ (Incoming A X y).card ∧ y∉T ∧ y∉W \ U ∧ y∉S ∧ y∉B := by
    have out := outside y hy
    simp only [mem_union,mem_sdiff,mem_univ,true_and,mem_filter,not_or,not_and,
      not_not,not_lt] at out
    obtain ⟨⟨⟨⟨⟨hit,ok⟩,nt⟩,wu⟩,ns⟩,nb⟩ := out
    exact ⟨hit,ok (mem_filter.mp hit).1,nt,fun he => (mem_sdiff.mp he).2 (wu (mem_sdiff.mp he).1),ns,nb⟩
  have inside : univ.image q ⊆ Sends A H P := fun _ h => (clear _ h).1
  obtain ⟨x,hx,C,cq,miss,hot,lo,up⟩ := Level.pathLayer A ori st thin cash hm (by omega)
    no (fun _ h => (clear _ h).2.1) path inside
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<C.card by omega)
  obtain ⟨_,_,vt,free,vs,vb⟩ := clear _ (cq hv)
  have vw := (mem_union.mp (screen x hx (C.card-(X.card-r)) (by omega) (miss hv))).resolve_left vt
  have vu : v∈U := Classical.byContradiction fun nvu => free (mem_sdiff.mpr ⟨vw,nvu⟩)
  have sep : Disjoint (univ.image q) S := Finset.disjoint_left.mpr
    (fun _ yq => (clear _ yq).2.2.2.2.1)
  have low := Level.commonIn A ori st thin slack pos Subset.rfl (su.trans (uw.trans wp)) sep (hot hv)
  exact low.not_ge (all v vu vs vb)


theorem squareCover (n : ℕ) (hn : 5≤n) : n*n<2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ];nlinarith

theorem markPriceDD {D g h k m : ℕ} (eq : g=h*h) (rank : h=5*D)
    (big : g≤m) (size : k≤m/g+1) : 2*(D*(h*k))≤m := by
  have upper : g*k≤m+g := by
    have le := Nat.mul_le_mul_left g size
    rw [mul_add,mul_one] at le
    exact le.trans (Nat.add_le_add_right (Nat.mul_div_le _ _) _)
  have five : g*k=5*(D*(h*k)) := by rw [eq,rank];ring
  omega

theorem peelPriceDD {D g K m n t : ℕ} (pos : 0<D) (gp : 0<g) (eq : K=16*g*D*D)
    (scale : t≤D*m) (bill : n*K≤g*(2*t)) :
    8*(n*D)≤m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) gp) pos)
  calc
    8*(n*D)*(2*g*D) = n*K := by rw [eq];ring
    _ ≤ g*(2*t) := bill
    _ ≤ g*(2*(D*m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ scale)
    _ = m*(2*g*D) := by ring

theorem energyPriceDD {D g K m n t p : ℕ} (big : 256*K*D*D≤m) (le : g≤K)
    (scale : t≤D*m) (np : n≤g*(2*t)) (pp : p≤2*t) :
    4*(p*(n+2*(K*p))) ≤ m/4*(m*m) := by
  have q : p≤2*(D*m) := pp.trans (Nat.mul_le_mul_left _ scale)
  have z : n≤K*(2*(D*m)) := np.trans (Nat.mul_le_mul le (Nat.mul_le_mul_left _ scale))
  calc
    _ ≤ 4*((2*(D*m))*(K*(2*(D*m))+2*(K*(2*(D*m))))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul q (Nat.add_le_add z
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ q))))
    _ = 48*K*D*D*(m*m) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by
      have eq : 256*K*D*D=256*(K*D*D) := by ring
      have eq' : 48*K*D*D=48*(K*D*D) := by ring
      omega)

include ori in
theorem Level.unboundedScale (st : Level A a u w H X s) (thin : LocalCap A d)
    (scale : t≤(d+1)*X.card) (big : 102400*(d+1)^6 ≤ X.card) : Placed A a u w := by
  let D := d+1
  let h := 5*D
  let g := h*h
  let K := 16*g*D*D
  let k := X.card/g+1
  let r := X.card/4
  let p := 2*t-X.card
  have mt := st.mt
  have dp : 0<D := by unfold D;omega
  have hn : 5≤h := by unfold h;omega
  have gp : 0<g := Nat.mul_pos (by omega : 0<h) (by omega)
  have bound : 256*K*D*D≤X.card := by
    have eq : 256*K*D*D=102400*(d+1)^6 := by unfold K g h D;ring
    exact eq.trans_le big
  clear big
  have lg : g≤K := (Nat.le_mul_of_pos_left g (by decide : 0<16)).trans
    ((Nat.le_mul_of_pos_right _ dp).trans (Nat.le_mul_of_pos_right _ dp))
  have large : 256*K≤X.card := (Nat.le_mul_of_pos_right _ dp).trans
    ((Nat.le_mul_of_pos_right _ dp).trans bound)
  have price : 4*(d+1)*(d+1)≤g := by
    have eq : g=25*((d+1)*(d+1)) := by unfold g h D;ring
    rw [mul_assoc];omega
  have fee : 16*(g*(d+1))≤K := by
    change 16*(g*D)≤16*g*D*D
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_right _ dp
  have hm : 5≤X.card := by omega
  have hd : d+1≤g := by
    exact (Nat.le_mul_of_pos_left D (by decide : 0<5)).trans (Nat.le_mul_of_pos_left h (by omega))
  have pos : 0<r := by unfold r;omega
  have slack : d+3*r+2*NeedRow r≤3*X.card := by unfold NeedRow r;omega
  obtain ⟨P,px,sz,T,W,dye,wp,ws,cut⟩ := Level.manyGroups A ori st thin slack pos
    (g:=g) (h:=h) (k:=k) (squareCover h hn) (Nat.lt_mul_div_succ X.card gp).le
  obtain ⟨U,uw,n,cost,col,small⟩ := peelBlanks A ori thin W K
  have trim := peelPriceDD dp gp (K:=K) rfl scale (n:=n) (by omega)
  have full : 2*(d*P.card)≤X.card := by
    have le : d*P.card ≤ D*(h*k) := Nat.mul_le_mul (Nat.le_succ _) sz
    exact (Nat.mul_le_mul_left 2 le).trans (markPriceDD (g:=g) rfl rfl (by omega) le_rfl)
  have money := energyPriceDD bound lg scale ((card_le_card uw).trans ws)
    (show p≤2*t by unfold p;omega)
  apply Level.screened A ori st thin _ hm slack pos _ px wp dye cut uw small col _ money
  all_goals try unfold r
  all_goals try unfold p
  all_goals try change 8*(n*(d+1))≤X.card at trim
  all_goals omega


/- Uniform in the number of local colors. No bound on the number of
   non-neighbours or on the distances between the attachment sites. -/
include ori in
theorem uniformPlaced (hc : 1<c) (ht : 102400*(d+1)^7≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A d) : Placed A a u w := by
  have dp : 0<d+1 := Nat.succ_pos d
  have lo : (d+1)^2≤(d+1)^7 := Nat.pow_le_pow_right dp (by decide)
  have hp : 0<(d+1)^2 := Nat.pow_pos dp
  have a0 : 102400 ≤ t := (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le hp lo)).trans ht
  have fee : d*(2*(d+2))+2*(d+2)+3≤2*t := by
    have h : d*(2*(d+2))+2*(d+2)+3≤7*(d+1)^2 := by nlinarith
    exact h.trans (by omega)
  by_contra no
  obtain ⟨H,X,s,st,sz,cost⟩ := capLevel A ori hc (by omega) (f₀:=d+2) (by omega) (by omega)
    fee inj onto chi thin no
  have bill := st.bill
  have scale : t≤(d+1)*X.card := by rw [Nat.add_mul,one_mul];omega
  have big : 102400*(d+1)^6≤X.card := by
    apply Nat.le_of_mul_le_mul_right _ dp
    rw [Nat.mul_assoc,← pow_succ,Nat.mul_comm X.card]
    exact ht.trans scale
  exact no (Level.unboundedScale A ori st thin scale big)

theorem uniformPaletteHost (D : Digraph V) (T : Digraph (Fin k)) (n : ℕ)
    (pos : 0<n) (ht : 102400*n^7≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) n) : ContainsSubdigraph D T := by
  cases n with
  | zero => omega
  | succ d =>
    have lo : 102400≤t := (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)).trans ht
    apply liftCap D T (d:=d) (by omega : 1<t) _ shape chi small
    intro R inst asym a' u' w' hc inj onto col cap
    rw [show c+t+0+t=c+2*t by omega] at col
    exact uniformPlaced R asym hc ht inj onto col cap


/- One color reaches half the remaining weight, without any
   assumption on non-neighborhoods. -/
omit [Fintype V] [DecidableEq V] in
theorem pivotDD (U : Finset V) (live : U.Nonempty) (f : V → ℕ) :
    ∃ x∈U, (∑ y∈U, if A x y then f y else 0) ≤ ∑ y∈U, if A y x then f y else 0 := by
  let O x := ∑ y∈U, if A y x then f y else 0
  let I x := ∑ y∈U, if A x y then f y else 0
  have pick : ∃ x∈U, I x ≤ O x := by
    by_contra! no
    obtain ⟨v,hv⟩ := live
    have some : ∃ y∈U, 0 < f y := by
      by_contra! zero
      have e : I v=0 := sum_eq_zero (by
        intro y hy
        have fy := zero y hy
        simp [show f y=0 by omega])
      have := no v hv
      omega
    obtain ⟨y,hy,fy⟩ := some
    have strict : ∑ x∈U, f x*O x < ∑ x∈U, f x*I x := sum_lt_sum
      (fun x hx => Nat.mul_le_mul_left _ (no x hx).le) ⟨y,hy,Nat.mul_lt_mul_of_pos_left (no _ hy) fy⟩
    apply strict.ne
    simp only [O,I,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      by_cases ed : A x y <;> simp [ed,mul_comm]
  exact pick

omit [Fintype V] in
include ori in
theorem halfStable (U : Finset V) (f : V → ℕ) :
    ∃ C ⊆ U, Paint A C 1 ∧ ∃ G ⊆ U, (∀ y∈G, y∈C ∨ ∃ x∈C,A y x) ∧
      (∑ y∈U, f y) ≤ 2*(∑ y∈G, f y) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases live : U.Nonempty
    · obtain ⟨x,hx,better⟩ := pivotDD A U live f
      let B := Blank A (U.erase x) x
      have sub : B ⊆ U := (filter_subset _ _).trans (erase_subset _ _)
      have xb : x∉B := fun h => notMem_erase x U (mem_filter.mp h).1
      obtain ⟨C,cb,pay,G,gb,hit,half⟩ := ih B ⟨sub,fun h => xb (h hx)⟩
      let I := U.filter fun y => A y x
      have sep : Disjoint I G := Finset.disjoint_left.mpr fun y hy g =>
        (mem_filter.mp (gb g)).2.2 (mem_filter.mp hy).2
      refine ⟨insert x C,insert_subset hx (cb.trans sub),?_, insert x (I ∪ G),
        insert_subset hx (union_subset (filter_subset _ _) (gb.trans sub)),?_,?_⟩
      · obtain ⟨col,lim,ok⟩ := pay
        refine ⟨fun _ => 0,by simp,?_⟩
        intro y hy z hz edge
        rcases mem_insert.mp hy with rfl|yc <;> rcases mem_insert.mp hz with rfl|zc
        · exact (ori _ _ edge edge).elim
        · exact ((mem_filter.mp (cb zc)).2.1 edge).elim
        · exact ((mem_filter.mp (cb yc)).2.2 edge).elim
        have := lim _ yc;have := lim _ zc;have := ok y yc z zc edge
        omega
      · intro y hy
        rcases mem_insert.mp hy with eq|hy
        · exact .inl (mem_insert.mpr (.inl eq))
        rcases mem_union.mp hy with yi|yg
        · exact .inr ⟨x,mem_insert_self _ _,(mem_filter.mp yi).2⟩
        rcases hit y yg with yc|⟨z,zc,yz⟩
        · exact .inl (mem_insert_of_mem yc)
        exact .inr ⟨z,mem_insert_of_mem zc,yz⟩
      have away : x∉I ∪ G := by
        intro h'
        rcases mem_union.mp h' with h'|h'
        · have := (mem_filter.mp h').2
          exact ori x x this this
        exact xb (gb h')
      rw [sum_insert away,sum_union sep]
      have pay : (∑ y∈U, f y) ≤ (∑ y∈B, f y) + (∑ y∈U, if A x y then f y else 0) +
          (∑ y∈I, f y) + f x := by
        rw [show (∑ y∈U, f y)=(∑ y∈U.erase x, f y)+f x from (sum_erase_add _ _ hx).symm]
        apply Nat.add_le_add_right
        have h1 := sum_le_sum_of_subset (f:=fun y => if A x y then f y else 0) (erase_subset x U)
        have h2 := sum_le_sum_of_subset (f:=fun y => if A y x then f y else 0) (erase_subset x U)
        unfold I B Blank
        rw [sum_filter,sum_filter]
        apply le_trans _ (Nat.add_le_add (Nat.add_le_add_left h1 _) h2)
        rw [← sum_add_distrib,← sum_add_distrib]
        apply sum_le_sum
        intro y _
        by_cases e : A x y <;> by_cases g : A y x <;> simp [e,g]
      -- The pivot itself also has to count in the covered part.
      have eq : (∑ y∈I, f y) = ∑ y∈U, if A y x then f y else 0 := sum_filter _ _
      omega
    rw [not_nonempty_iff_eq_empty.mp live]
    exact ⟨∅,Subset.rfl,⟨fun _ => 0,by simp,by simp⟩,∅,Subset.rfl,by simp,by simp⟩


omit [Fintype V] in
include ori in
theorem reduceWeight (U R : Finset V) (i : ℕ) :
    ∃ C ⊆ U \ R, Paint A C 1 ∧
      2*(∑ y∈U \ (R ∪ C), 2^(i+1-(out A (R ∪ C) y).card)) ≤
      3*(∑ y∈U \ R, 2^(i-(out A R y).card)) := by
  let L := U \ R
  let f y := 2^(i-(out A R y).card)
  obtain ⟨C,cs,pay,G,gl,hit,half⟩ := halfStable A ori L f
  let g y := 2^(i+1-(out A (R ∪ C) y).card)
  refine ⟨C,cs,pay,?_⟩
  have localPay (y) (hy : y ∈ L) :
      (if y∉C then g y else 0)+(if y∈G then f y else 0) ≤ 2*f y := by
    by_cases yc : y∈C
    · by_cases yg : y∈G <;> simp [yc,yg];omega
    have inc : out A R y ⊆ out A (R ∪ C) y := filter_subset_filter _ subset_union_left
    by_cases yg : y∈G
    · obtain ⟨x,xc,yx⟩ := (hit y yg).resolve_left yc
      have more : (out A R y).card < (out A (R ∪ C) y).card := by
        apply card_lt_card
        refine ⟨inc,fun sub => (mem_sdiff.mp (cs xc)).2 ?_⟩
        exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_union_right _ xc,yx⟩))).1
      have bound : g y ≤ f y := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
      simp only [if_pos (show y∉C from yc),if_pos yg];omega
    have less := card_le_card inc
    have bound : g y ≤ 2*f y := by
      unfold g f
      rw [Nat.mul_comm,←pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    simpa [yc,yg] using bound
  have total := sum_le_sum (s:=L) localPay
  have eq : (L.filter fun y => y∉C)=U \ (R ∪ C) := by ext;simp [L];tauto
  rw [sum_add_distrib,←sum_filter,←sum_filter,eq,filter_mem_eq_inter,inter_eq_right.mpr gl,
    ←Finset.mul_sum] at total
  change 2*(∑ y∈U \ (R ∪ C),g y) ≤ 3*(∑ y∈L, f y)
  omega

omit [Fintype V] in
include ori in
theorem reserveClasses (U : Finset V) (p : ℕ) :
    ∃ R ⊆ U, Paint A R p ∧
      2^p*(∑ y∈U \ R, 2^(p-(out A R y).card)) ≤ 3^p*U.card := by
  induction p with
  | zero => exact ⟨∅,empty_subset _,nilPaint A,by simp⟩
  | succ p ih =>
    obtain ⟨R,ru,pay,prev⟩ := ih
    obtain ⟨C,cs,col,step⟩ := reduceWeight A ori U R p
    refine ⟨R ∪ C,union_subset ru (cs.trans sdiff_subset),paintUnion A _ _ pay col,?_⟩
    rw [pow_succ,pow_succ, Nat.mul_assoc,Nat.mul_right_comm (3^p) 3 U.card]
    have sum := Nat.mul_le_mul_left (2^p) step
    rw [←Nat.mul_assoc (2^p) 3,Nat.mul_right_comm (2^p) 3] at sum
    exact sum.trans (Nat.mul_le_mul_right _ prev)

omit [Fintype V] in
include ori in
theorem fundedSet (U : Finset V) (bound : 3^p*U.card < 2^p*2^(p+1-t)) :
    ∃ R ⊆ U, Paint A R p ∧ ∀ y∈U, y∉R → t ≤ (out A R y).card := by
  obtain ⟨R,ru,pay,energy⟩ := reserveClasses A ori U p
  refine ⟨R,ru,pay,?_⟩
  intro y hy yr
  by_contra! few
  have atY : 2^(p+1-t) ≤ 2^(p-(out A R y).card) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have le := single_le_sum (f:=fun z => 2^(p-(out A R z).card)) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨hy,yr⟩)
  exact (not_le_of_gt bound) ((Nat.mul_le_mul_left _ (atY.trans le)).trans energy)


/- All parents can be chosen outside the reserve, by paying for
   earlier positions only at the first site of each Hall test. -/
include ori in
theorem spineParents (hc : 1<c) (ht : 0<t) (inj : Function.Injective a)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (R : Finset V) (pay : Paint A R (3*t-1)) :
    ∃ q : Fin c → V, ∃ v : Fin t → V, Path A q ∧ Function.Injective v ∧
      (∀ i z, q i ≠ v z) ∧ (∀ z, A (v z) (q (a z))) ∧
      Disjoint (univ.image q ∪ univ.image v) R := by
  let n := 2*c+t-2
  have high := cutChi A ori R pay (by unfold n;omega : 0<n)
    (by rwa [show n+1+(3*t-1)=2*(c+2*t)-2 by unfold n;omega])
  let E := Cut A R
  have asym : ∀ x y,E x y → ¬E y x := fun x y h e => ori _ _ h.1 e.1
  obtain ⟨q,qi,arc,slots⟩ := Eight.Nine.longPath E asym (by omega : 0<c)
    (by unfold n;omega) high
  obtain ⟨path,qr⟩ := cutPath A R q hc ⟨qi,arc⟩
  let L (z : Fin t) := inc E univ (q (a z)) \ univ.image q
  have hall (J : Finset (Fin t)) : J.card ≤ (J.biUnion L).card := by
    by_cases live : J.Nonempty
    · obtain ⟨z,hz,low⟩ := J.exists_min_image (fun z => (a z).val) live
      let S := univ.filter fun w => (a z).val≤(a w).val
      have sub : J ⊆ S := fun w hw => mem_filter.mpr ⟨mem_univ _,low _ hw⟩
      have suffix : (a z).val+S.card≤c := fitsDistinct a inj (fun w => (a w).isLt) z
      let i := a z
      let I := univ.filter fun j : Fin c => j.val < i.val ∧ E (q j) (q i)
      have bound : I.card≤ i.val := by
        have inR : I.image Fin.val ⊆ range i.val := by
          intro x hx
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
          exact mem_range.mpr (mem_filter.mp hj).2.1
        have := card_le_card inR
        rwa [card_image_of_injective _ Fin.val_injective,card_range] at this
      have small : (I.image q ∩ univ.image q).card≤ i.val :=
        (card_le_card inter_subset_left).trans (card_image_le.trans bound)
      have fee : n+1 ≤ 2*(L z).card+(c-i.val)+2*i.val :=
        (slots _ Subset.rfl i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)
      have nj := card_le_card sub
      have ct : J.card ≤ t := by simpa using card_le_univ J
      change i.val+S.card≤c at suffix
      unfold n at fee
      exact le_trans (show J.card≤(L z).card by omega)
        (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp live]
  obtain ⟨v,vi,vl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have info (z) : E (v z) (q (a z)) := (mem_filter.mp (mem_sdiff.mp (vl z)).1).2
  refine ⟨q,v,path,vi,fun i z eq => (mem_sdiff.mp (vl z)).2 (mem_image.mpr
    ⟨i,mem_univ _,eq⟩),fun z => (info z).1,Finset.disjoint_left.mpr ?_⟩
  intro y hy
  rcases mem_union.mp hy with h|h
  · exact Finset.disjoint_left.mp qr h
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  exact (info z).2.1


include ori in
theorem bankPlaced (hc : 1<c) (ht : 0<t) (inj : Function.Injective a)
    (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (R : Finset V) (pay : Paint A R (3*t-1))
    (ok : ∀ y∉R, t≤(out A R y).card ∨ c+2*t-1≤(out A univ y).card) :
    Placed A a u w := by
  obtain ⟨q,v,path,vi,sep,att,dis⟩ := spineParents A ori hc ht inj chi R pay
  let K := univ.image q ∪ univ.image v
  let L (j : Fin t) := out A univ (v (w j)) \ K
  have many (j) : t≤(L j).card := by
    let y := v (w j)
    have yk : y∈K := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    rcases ok y (Finset.disjoint_left.mp dis yk) with funded|large
    · refine funded.trans (card_le_card ?_)
      intro z hz
      have := mem_filter.mp hz
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,this.2⟩,Finset.disjoint_right.mp dis this.1⟩
    have size : K.card≤c+t := (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
    have strict : (out A univ y ∩ K).card<K.card := by
      refine card_lt_card ⟨inter_subset_right,fun sub => ?_⟩
      have h := (mem_filter.mp (mem_inter.mp (sub yk)).1).2
      exact ori y y h h
    have bill := card_sdiff_add_card_inter (out A univ y) K
    change t ≤ (out A univ y \ K).card
    omega
  have hall (J : Finset (Fin t)) : J.card ≤ (J.biUnion L).card := by
    by_cases live : J.Nonempty
    · obtain ⟨j,hj⟩ := live
      exact le_trans (show J.card ≤ t by simpa using card_le_univ J)
        ((many j).trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨j,hj,h⟩)))
    simp [not_nonempty_iff_eq_empty.mp live]
  obtain ⟨z,zi,good⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let g : Branch t 0 → V := Sum.elim v Fin.elim0
  have gi : Function.Injective g := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (vi h)
    all_goals exact Fin.elim0 (by assumption)
  have away : ∀ i j, q i ≠ g j := by
    rintro i (j|j)
    · exact sep i j
    exact Fin.elim0 j
  refine ⟨Sum.elim (Sum.elim q g) z,joinInj (joinInj path.1 gi away) zi ?_,?_⟩
  · rintro (i|(i|i)) j eq
    · exact (mem_sdiff.mp (good j)).2 (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,eq⟩))
    · exact (mem_sdiff.mp (good j)).2 (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,eq⟩))
    exact Fin.elim0 i
  rintro ((i|(i|i))|i) ((j|(j|j))|j) h <;> simp only [Edge] at h
  all_goals first
    | exact path.2 _ _ h
    | subst j; exact att _
    | subst i; exact (mem_filter.mp (mem_sdiff.mp (good _)).1).2
    | exact Fin.elim0 (by assumption)

include ori in
theorem partialBank (hc : 1<c) (ht : 0<t) (inj : Function.Injective a)
    (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (S U : Finset V) (pay : Paint A S s) (budget : s+p≤3*t-1)
    (ok : ∀ y∉S, y∉U → t≤(out A S y).card ∨ c+2*t-1≤(out A univ y).card)
    (bound : 3^p*U.card < 2^p*2^(p+1-t)) :
    Placed A a u w := by
  obtain ⟨R,_,col,cover⟩ := fundedSet A ori U bound
  apply bankPlaced A ori hc ht inj u w chi (S ∪ R)
    (paySubset A _ _ Subset.rfl (paintUnion A _ _ pay col) budget)
  intro y hy
  by_cases yu : y∈U
  · exact .inl ((cover _ yu (fun h' => hy (mem_union_right _ h'))).trans
      (card_le_card (filter_subset_filter _ subset_union_right)))
  exact (ok _ (fun h' => hy (mem_union_left _ h')) yu).imp_left
    (fun le => le.trans (card_le_card (filter_subset_filter _ subset_union_left)))


theorem exponentialBudget (ht : 0<t) (bound : 2*27^t*n < 3*32^t) :
    3^(3*t-1)*n < 2^(3*t-1)*2^(3*t-1+1-t) := by
  have e : 3^(3*t-1)*n*6 = 2*27^t*n := by
    have eq : 27^t=3^(3*t-1)*3 := by
      rw [show 27=3^3 by decide,←pow_mul,←pow_succ,Nat.sub_add_cancel (by omega : 1≤3*t)]
    rw [eq];ring
  have h : 2^(3*t-1)*2^(3*t-1+1-t)*6 = 3*32^t := by
    rw [←pow_add,show 32=2^5 by decide,←pow_mul,
      show 5*t=3*t-1+(3*t-1+1-t)+1 by omega]
    rw [pow_succ];ring
  omega

include ori in
theorem fewWeakPlaced (hc : 1<c) (ht : 0<t) (inj : Function.Injective a)
    (u : Fin 0 → Fin c) (w : Fin t → Fin t)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (bound : 2*27^t*(univ.filter fun y => (out A univ y).card<c+2*t-1).card < 3*32^t) :
    Placed A a u w := by
  apply partialBank A ori hc ht inj u w chi ∅ _ (nilPaint A) (by simp : 0+(3*t-1)≤3*t-1)
    _ (exponentialBudget ht bound)
  intro y _ hy
  exact .inr (le_of_not_gt fun bad => hy (mem_filter.mpr ⟨mem_univ y,bad⟩))

/- A cardinal bound on the whole host gives a corollary for arbitrary
   digraphs, without fixing a pruning or assuming a local palette. -/
theorem freeHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 1<t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (bound : 2*27^t*Fintype.card V < 3*32^t) :
    ContainsSubdigraph D T := by
  obtain ⟨e,a,u,w,inj,_,arcs⟩ := shape
  have tc : t≤c := by simpa using Fintype.card_le_of_injective a (inj rfl)
  have sz : k = c+(t+0)+t := by simpa [Tree,Branch] using Fintype.card_congr e
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  rw [← mirror D,← eq,show k=c+2*t by omega] at chi
  obtain ⟨f,fi,fe⟩ := fewWeakPlaced E.Adj asym (by omega : 1<c) (by omega) (inj rfl) u w chi
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_univ _)) bound)
  exact ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩

#print axioms paletteClique
#print axioms Level.expensiveColumns
#print axioms rowCover
#print axioms smallGroupsDD
#print axioms paintGroupsDD
#print axioms boundParts
#print axioms Level.manyGroups
#print axioms peelBlanks
#print axioms weightedSource
#print axioms stepLag
#print axioms chooseDonors
#print axioms donorCover
#print axioms Level.pathLayer
#print axioms Level.screened
#print axioms squareCover
#print axioms markPriceDD
#print axioms peelPriceDD
#print axioms energyPriceDD
#print axioms Level.unboundedScale
#print axioms uniformPlaced
#print axioms uniformPaletteHost
#print axioms pivotDD
#print axioms halfStable
#print axioms reduceWeight
#print axioms reserveClasses
#print axioms fundedSet
#print axioms spineParents
#print axioms bankPlaced
#print axioms partialBank
#print axioms exponentialBudget
#print axioms fewWeakPlaced
#print axioms freeHost

end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
