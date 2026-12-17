import DBBundle
/- Burr P5, DC. Local chromatic caps, donor layers and maximum matchings.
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

variable {f₀ i j : ℕ}

def StageFloor (f₀ : ℕ) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t) (m : ℕ) :=
  ∀ (q : Fin c → V) (f : Fin l → V), Path A q → Ends A q u f →
  ∀ Z : Finset V, Z.card≤max m (2*f₀) →
  ∃ J, (univ \ J).card≤m ∧ Can A (Rest q f \ Z) (q ∘ a) (Duties w) J

theorem firstFloor (f₀ : ℕ) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (start : ∃ q f, Path A q ∧ Ends A q u f) (no : ¬Placed A a u w) :
    ∃ m, 0<m ∧ m≤t ∧ StageFloor A f₀ a u w m ∧ ¬StageFloor A f₀ a u w (m-1) := by
  have base : StageFloor A f₀ a u w t := by
    intro q f path ends Z lim
    exact ⟨∅,by simp,fun _ => ∅,by simp [Packed]⟩
  have existsR : ∃ n, StageFloor A f₀ a u w n := ⟨t,base⟩
  let j := Nat.find existsR
  have ok : StageFloor A f₀ a u w j := Nat.find_spec existsR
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
theorem stallFloor (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (start : ∃ q f, Path A q ∧ Ends A q u f) (no : ¬Placed A a u w) :
    ∃ (m : ℕ) (q : Fin c → V) (f : Fin l → V) (Z : Finset V) (J : Finset (Fin t))
      (F : Fin t → Finset V), 0<m ∧ m≤t ∧ StageFloor A f₀ a u w m ∧
      Path A q ∧ Ends A q u f ∧ Z.card≤max (m-1) (2*f₀) ∧ (univ \ J).card=m ∧
      Stalled A (Rest q f \ Z) (q ∘ a) w J F := by
  obtain ⟨m,pos,mt,ok,bad⟩ := firstFloor A f₀ a u w start no
  unfold StageFloor at bad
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
theorem accountFloor (a : Fin t → Fin c) (q : Fin c → V) (f : Fin l → V)
    (w : Fin b → Fin t) (onto : Function.Surjective w) (cost : BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Profile w 1 1 0)
    (Z : Finset V) (J : Finset (Fin t)) (F : Fin t → Finset V)
    (mp : 0<m) (lim : Z.card≤max (m-1) (2*f₀)) (ct : (univ \ J).card=m)
    (bill : c+t+l+b+max (m-1) (2*f₀)+1 ≤ n+2*m)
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
theorem capLevel (hc : 1<c) (ht : 6≤t) (floor : 2≤f₀) (hd : d≤2*f₀)
    (budget : d*(2*f₀)+2*f₀+3≤2*t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A d) (no : ¬Placed A a u w) :
    ∃ H X s, Level A a u w H X s ∧ 2*f₀+1≤X.card ∧ 2*(c+2*t)-2<c+s+d*X.card := by
  have start : ∃ q f, Path A q ∧ Ends A q u f := by
    obtain ⟨q,f,hq,hf,_⟩ := receiver A ori ∅ (nilPaint A) hc u
      (le_trans (by exact_mod_cast (show Need c 0+0 ≤ 2*(c+2*t)-2 by simp [Need];omega)) chi)
    exact ⟨q,f,hq,hf⟩
  obtain ⟨m,p,g,Z,J,F,pos,mt,ok,path,_,lim,ct,stuck⟩ :=
    stallFloor A ori (f₀:=f₀) a u w start no
  let X := Marks p a J
  have sz : X.card=m := by
    unfold X Marks
    rw [card_image_of_injective _ (path.1.comp inj),ct]
  let s := c+t+t+max (m-1) (2*f₀)+1-2*m
  have ones' : BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Profile w 1 1 0 := by simp [BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Profile,ones w onto]
  obtain ⟨H,_,pay,back⟩ := accountFloor A ori a p g w onto ones' Z J F pos lim ct
    (n:=s) (by dsimp [s];omega) stuck
  change PaidOff A H X s at pay
  rw [←sz] at ok
  have bill : s+2*X.card=c+2*t+max (X.card-1) (2*f₀)+1 := by unfold s;omega
  have cap : Caps A H X (d+1) := fun x hx => thin x H (Finset.disjoint_left.mp pay.1 hx)
  have ready : Deferred A a u w X.card := fun q f hq hf Y n =>
    ok q f hq hf Y (by omega)
  have capTime : d≤d*(2*f₀) := Nat.le_mul_of_pos_right _ (by omega)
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
    by_cases low : X.card≤f₀
    · have early : Ready A a u w 1 0 X.card :=
        fun q f hq hf Y n => ok q f hq hf Y (by omega)
      have leaf := leafLists A ori pay back cap chi hq ∅ (by simp;omega)
      rw [union_empty] at leaf
      exact afterPath A a u w onto inj hc early H X pay.1 rfl q hq inside good leaf
    exact finish A ori onto inj hc (by omega) ready pay back cap chi hq inside good (by omega)
  have large : 2*f₀+1≤X.card := by
    by_contra! short
    have := Nat.mul_le_mul_left d (show X.card≤2*f₀ by omega)
    omega
  exact ⟨H,X,s,⟨hc,by omega,inj,onto,chi,by omega,by omega,ready,pay,by omega,back⟩,large,cost⟩


include ori in
theorem eightLevel (hc : 1<c) (ht : 34≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A 7) (no : ¬Placed A a u w) :
    ∃ H X s, Level A a u w H X s ∧ t≤3*X.card := by
  obtain ⟨H,X,s,st,big,cost⟩ := capLevel A ori hc (by omega) (f₀:=4)
    (by decide) (by decide) (by omega) inj onto chi thin no
  have := st.bill
  exact ⟨H,X,s,st,by omega⟩


theorem Level.baseFee (st : Level A a u w H X s) (thin : LocalCap A d)
    (yx : Y ⊆ X) (asym : ∀ x y, A x y → ¬A y x) :
    Paint A (Charge A H Y) ((d+1)*Y.card) := by
  have cost := sharedUnion A asym H Y (e:=d) (fun x hx => Level.localCaps A st thin x (yx hx))
  refine paySubset A _ _ ?_ cost le_rfl
  intro v hv
  rcases mem_union.mp hv with vy|miss
  · exact mem_biUnion.mpr ⟨v,vy,mem_insert_self _ _⟩
  obtain ⟨vh,off⟩ := mem_sdiff.mp miss
  have some : ¬ ∀ x∈Y, A x v := fun hit => off (mem_filter.mpr ⟨vh,hit⟩)
  push Not at some
  obtain ⟨x,hx,lost⟩ := some
  exact mem_biUnion.mpr ⟨x,hx,mem_insert_of_mem (mem_filter.mpr ⟨vh,lost,st.back x (yx hx) v vh⟩)⟩

include ori in
theorem Level.paletteFee (st : Level A a u w H X s) (thin : LocalCap A d) (hd : 0<d)
    (yx : Y ⊆ X) (cheap : Paint A Y n) :
    Paint A (Charge A H Y) (d*Y.card+n) := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases short : Y.card≤n
    · exact paySubset A _ _ Subset.rfl (Level.baseFee A st thin yx ori) (by rw [Nat.add_mul,one_mul];omega)
    obtain ⟨f,lim,proper⟩ := cheap
    have dup : ¬ Set.InjOn f ↑Y := by
      intro inj
      have bound := card_le_card_of_injOn (s:=Y) (t:=range n) f
        (fun x hx => mem_range.mpr (lim x hx)) inj
      rw [card_range] at bound
      omega
    unfold Set.InjOn at dup
    push Not at dup
    obtain ⟨x,hx,y,hy,same,ne⟩ := dup
    have xx : x∈Y := hx
    have yy : y∈Y := hy
    let Z := Y.erase x
    have sub : Z ⊆ Y := erase_subset _ _
    have yz : y∈Z := mem_erase.mpr ⟨Ne.symm ne,yy⟩
    let G := Sends A H Z
    have xh : x∉H := Finset.disjoint_left.mp st.paid.1 (yx xx)
    have old := ih Z (erase_ssubset xx) (sub.trans yx)
      (paySubset A _ _ sub (show Paint A Y n from ⟨f,lim,proper⟩) le_rfl)
    have off : x∉insert y G := fun h => (mem_insert.mp h).elim ne (fun hit => xh (mem_filter.mp hit).1)
    have part : Paint A (Blank A G x) d := by
      refine dropColour A (Blank A G x) y ?_ (fun v hv => (mem_filter.mp (show v∈Sends A H Z from (mem_filter.mp hv).1)).2 y yz)
      refine paySubset A _ _ ?_ (thin x _ off) le_rfl
      intro v hv
      rcases mem_insert.mp hv with rfl|lost
      · exact mem_filter.mpr ⟨mem_insert_self _ _,fun ed => proper x hx _ hy ed same,
          fun ed => proper _ hy x hx ed same.symm⟩
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp lost).1,(mem_filter.mp lost).2⟩
    have extra : Paint A (insert x (Blank A G x)) d := by
      have hd' : d=d-1+1 := by omega
      conv at part => rhs; rw [hd']
      conv => rhs; rw [hd']
      exact share A G x part (fun ed => ori _ _ ed ed)
    have count : Z.card+1=Y.card := card_erase_add_one xx
    refine paySubset A _ _ ?_ (paintUnion A _ _ old extra) (by rw [←count,Nat.mul_add,Nat.mul_one];omega)
    intro v hv
    rcases mem_union.mp hv with vy|bad
    · by_cases ve : v=x
      · exact mem_union_right _ (mem_insert.mpr (.inl ve))
      exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨ve,vy⟩))
    obtain ⟨vh,outside⟩ := mem_sdiff.mp bad
    by_cases vg : v∈G
    · have lost : ¬ A x v := by
        intro ed
        apply outside
        refine mem_filter.mpr ⟨vh,fun z hz => ?_⟩
        by_cases eq : z=x
        · exact eq.symm ▸ ed
        exact (mem_filter.mp vg).2 z (mem_erase.mpr ⟨eq,hz⟩)
      exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨vg,lost,st.back x (yx xx) _ vh⟩))
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨vh,vg⟩))



/- A maximum matching either saturates the marks or leaves a
   single mark that misses every residual target. -/
include ori in
omit [Fintype V] in
theorem coverNeighbours (N W B : Finset V) (p : ℕ)
    (thin : LocalCap A d) (off : Disjoint N W)
    (back : ∀ x∈N, ∀ y∈W, ¬A y x)
    (col : Paint A N n) (bw : B ⊆ W) (blank : Paint A (W \ B) d) :
    ∃ E, Skip A N E p ∧
      Paint A (N ∪ (W \ E)) (n+d+max (d+1) (B.card-(p+N.card))) := by
  suffices aux : ∃ E, Skip A N E p ∧
      Paint A (B \ E) (max (d+1) (B.card-(p+N.card))) by
    obtain ⟨E,skip,pay⟩ := aux
    refine ⟨E,skip,paySubset A _ _ ?_ (paintUnion A _ _ (paintUnion A _ _ col blank) pay) le_rfl⟩
    intro y hy
    rcases mem_union.mp hy with yn|ye
    · exact mem_union_left _ (mem_union_left _ yn)
    by_cases yb : y∈B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨yb,(mem_sdiff.mp ye).2⟩)
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp ye).1,yb⟩))
  by_cases full : N.card ≤ Dual (out A B) N
  · obtain ⟨E,_,skip,size⟩ := rankedSkip A B N p full
    rw [Nat.sub_sub] at size
    exact ⟨E,skip,paySubset A _ _ Subset.rfl (paySet A ori _) (size.trans (le_max_right _ _))⟩
  obtain ⟨U,un,T,_,sz,skip,anti'⟩ := skipMatched A B N
  have := card_sdiff_add_card_eq_card un
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(N \ U).card by omega)
  have xn := (mem_sdiff.mp hx).1
  refine ⟨T,fun C ct => (skip C ct).trans (Nat.add_le_add_right (Nat.zero_le p) _),
    paySubset A _ _ ?_ (thin x W (Finset.disjoint_left.mp off xn)) (le_max_left _ _)⟩
  intro y hy
  have yw := bw (mem_sdiff.mp hy).1
  exact mem_filter.mpr ⟨yw,anti' _ hx _ hy,back x xn y yw⟩

include ori in
theorem Level.receivedPrice (st : Level A a u w H X s) (thin : LocalCap A d)
    (mx : M ⊆ X) (vh : v∈H) (best : ∀ k, Paint A M k → i≤k) :
    i ≤ (Incoming A M v).card+(d+1) := by
  have off : v∉M := fun h => Finset.disjoint_left.mp st.paid.1 (mx h) vh
  have irr (x) (hx : x∈M) : ¬A v x := st.back x (mx hx) _ vh
  apply best
  refine paySubset A _ _ ?_ (paintUnion A _ _ (paySet A ori (Incoming A M v)) (thin v M off)) le_rfl
  intro x hx
  by_cases ed : A x v
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,ed⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hx,irr x hx,ed⟩)

include ori in
theorem Level.priceRow (st : Level A a u w H X s) (thin : LocalCap A d)
    (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card)
    (g : BlockSet X M r) (h : BlockSet X N r) (mn : Disjoint M N)
    (first : ∀ k, Paint A M k → i≤k) (second : ∀ k, Paint A N k → j≤k)
    (size : (LightZone A a w H X (X \ N) r).card ≤ (LightZone A a w H X (X \ M) r).card) :
    ∃ B ⊆ LightZone A a w H X (X \ N) r,
      Paint A (LightZone A a w H X (X \ N) r \ B) d ∧
      B.card+i+j ≤ 2*r+2*(t-X.card)+2*d := by
  let U := LightZone A a w H X (X \ M) r
  let W := LightZone A a w H X (X \ N) r
  have lim (y) (hy : y∈W) : (Incoming A U y).card+j≤r+(t-X.card)+d := by
    have := Level.inCap A ori st thin cash slack h g mn.symm hy
    have := Level.receivedPrice A ori st thin h.sub (mem_filter.mp (mem_filter.mp hy).1).1 second
    unfold U
    omega
  by_cases live : U.Nonempty
  · obtain ⟨v,hv,row⟩ := nestedRow A U W live size
    have up := row W (r+(t-X.card)+d-j) Subset.rfl (fun y hy => by have := lim y hy;omega)
    have ineq := Level.inCap A ori st thin cash slack g h mn hv
    have low := Level.receivedPrice A ori st thin g.sub (mem_filter.mp (mem_filter.mp hv).1).1 first
    have seen := Level.freeColour A ori st thin cash g mn hv
    have sub : W \ Blank A W v ⊆ out A W v ∪ Incoming A W v := by
      intro y hy
      obtain ⟨yw,miss⟩ := mem_sdiff.mp hy
      by_cases ed : A v y
      · exact mem_union_left _ (mem_filter.mpr ⟨yw,ed⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨yw,Classical.byContradiction fun no =>
        miss (mem_filter.mpr ⟨yw,ed,no⟩)⟩)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    refine ⟨W \ Blank A W v,sdiff_subset,paySubset A _ _ ?_ seen le_rfl,?_⟩
    · intro y hy
      exact Classical.byContradiction fun h' =>
        (mem_sdiff.mp hy).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,h'⟩)
    have sj := second _ (paySet A ori N)
    rw [h.size] at sj
    unfold W at up bound ⊢
    omega
  have empty : W=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (size.trans (by
    change U.card ≤ 0
    rw [not_nonempty_iff_eq_empty.mp live,card_empty])))
  have si := first _ (paySet A ori M)
  have sj := second _ (paySet A ori N)
  rw [g.size] at si
  rw [h.size] at sj
  refine ⟨∅,empty_subset _,?_,by rw [card_empty];omega⟩
  change Paint A (W \ ∅) d
  rw [empty,sdiff_empty]
  exact paySubset A _ _ Subset.rfl (nilPaint A) (Nat.zero_le _)


include ori in
theorem Level.paidSide (st : Level A a u w H X s) (thin : LocalCap A d) (hd : 0<d)
    (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card)
    (g : BlockSet X M r) (h : BlockSet X N r) (mn : Disjoint M N)
    (cm : Paint A M i) (cn : Paint A N j)
    (first : ∀ k, Paint A M k → i≤k) (second : ∀ k, Paint A N k → j≤k)
    (low : d*(X.card-r)+(X.card-2*r)+i+j+2*d+3≤2*t+2*X.card)
    (high : d*(X.card-r)+3*d+2≤4*X.card)
    (size : (LightZone A a w H X (X \ N) r).card ≤ (LightZone A a w H X (X \ M) r).card) :
    Placed A a u w := by
  by_contra no
  let W := LightZone A a w H X (X \ N) r
  obtain ⟨B,bw,blank,bd⟩ := Level.priceRow A ori st thin cash slack g h mn first second size
  have wh : W ⊆ H := fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).1
  have off : Disjoint N W := Finset.disjoint_left.mpr fun _ xn yw =>
    Finset.disjoint_left.mp st.paid.1 (h.sub xn) (wh yw)
  obtain ⟨E,skip,pay⟩ := coverNeighbours A ori N W B (X \ N).card thin off
    (fun x xn y yw => st.back x (h.sub xn) y (wh yw)) cn bw blank
  have sub : M ⊆ X \ N := fun _ hx => mem_sdiff.mpr ⟨g.sub hx,Finset.disjoint_left.mp mn hx⟩
  have dye : Paint A (X \ N) (i+(X.card-2*r)) := by
    have := card_sdiff_add_card_eq_card sub
    rw [card_sdiff_of_subset h.sub,h.size,g.size] at this
    exact paySubset A _ _ (by rw [union_sdiff_of_subset sub])
      (paintUnion A _ _ cm (paySet A ori ((X \ N) \ M))) (by omega)
  have fee := Level.paletteFee A ori st thin hd sdiff_subset dye
  have cost := Level.billedCut A ori st thin cash no h fee skip pay
  rw [card_sdiff_of_subset h.sub,h.size] at cost
  have := st.bill
  have := st.mt
  have := g.half
  have := g.big
  omega

include ori in
theorem Level.paidPair (st : Level A a u w H X s) (thin : LocalCap A d) (hd : 0<d)
    (cash : d+3+r≤2*X.card) (slack : d+2*r+2*NeedRow r≤3*X.card)
    (g : BlockSet X M r) (h : BlockSet X N r) (mn : Disjoint M N)
    (cm : Paint A M i) (cn : Paint A N j)
    (low : d*(X.card-r)+(X.card-2*r)+i+j+2*d+3≤2*t+2*X.card)
    (high : d*(X.card-r)+3*d+2≤4*X.card) : Placed A a u w := by
  obtain ⟨f,dye,best,_⟩ := prices A ori
  have := best M _ cm
  have := best N _ cn
  rcases le_total (LightZone A a w H X (X \ N) r).card (LightZone A a w H X (X \ M) r).card with sz|sz
  · exact Level.paidSide A ori st thin hd cash slack g h mn (dye M) (dye N) (best M) (best N)
      (by omega) high sz
  exact Level.paidSide A ori st thin hd cash slack h g mn.symm (dye N) (dye M) (best N) (best M)
    (by omega) high sz

include ori in
theorem Level.paidOverlap (st : Level A a u w H X s) (thin : LocalCap A d) (hd : 0<d)
    (hm : 2*U.card≤X.card) (hm' : 2*W.card≤X.card) (uy : U ⊆ X) (wy : W ⊆ X) (off : Disjoint U W)
    (uc : Paint A U i) (wc : Paint A W j) (big : 5≤X.card)
    (cash : d+3+X.card/2≤2*X.card) (slack : d+2*(X.card/2)+2*NeedRow (X.card/2)≤3*X.card)
    (low : d*(X.card-X.card/2)+X.card+i+j+2*d+3≤2*t+2*X.card+U.card+W.card)
    (high : d*(X.card-X.card/2)+3*d+2≤4*X.card) : Placed A a u w := by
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
  have extend (B Y : Finset V) (by' : Y ⊆ B) (sz : B.card=r) {n : ℕ}
      (paint : Paint A Y n) : Paint A B (n+(r-Y.card)) := by
    exact paySubset A _ _ (by rw [union_sdiff_of_subset by'])
      (paintUnion A _ _ paint (paySet A ori (B \ Y))) (by rw [card_sdiff_of_subset by',sz])
  exact Level.paidPair A ori st thin hd cash slack g other mn (extend _ _ um cm uc)
    (extend _ _ wn cn wc) (by unfold r;omega) high

include ori in
theorem eightShort (hc : 1<c) (ht : 154≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A 7) (no : ¬Placed A a u w) :
    ∃ H X s, Level A a u w H X s ∧ 5*(t-X.card)≤t+33+7*(X.card%2) := by
  obtain ⟨H,X,s,st,bd⟩ := eightLevel A ori hc (by omega) inj onto chi thin no
  refine ⟨H,X,s,st,?_⟩
  by_contra! bad
  have := st.mt
  apply no
  apply Level.paidOverlap A ori st thin (by decide) _ _ (empty_subset _) (empty_subset _)
    (disjoint_empty_left _) (nilPaint A) (nilPaint A) <;>
      (try rw [card_empty]) <;> (try unfold NeedRow) <;> omega


variable {g z : ℕ}

include ori in
theorem Level.balancedLayers (st : Level A a u w H X s)
    (thin : LocalCap A d) (slack : d+3*r+2*NeedRow r≤3*X.card) (pos : 0<r)
    (yx : Y ⊆ X) (uy : U ⊆ X \ Y) (szU : U.card=6*g) (room : (X \ Y).card ≤ 6*k) :
    ∃ P ⊆ X, Y ⊆ P ∧ P.card≤Y.card+2*k ∧ Y.card+2*g≤(P ∩ (Y ∪ U)).card ∧
      ∃ T : Finset V, Paint A T (4*(d+1)) ∧
        ∀ x∈X, ∀ l, 0<l → l≤r →
          (Band A a w H X P {x} r l \ T).card ≤ (l+(t-X.card)-1)+(r+(t-X.card)-1) := by
  classical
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
  let R (i j : Fin 6) := LayerBound A (Band A a w H X (f i) (f j) r) (d+1) r (t-X.card)
  obtain ⟨i,j,ij,dom⟩ := dominateSix R (fun i j => Level.layerOrient A ori st thin slack pos _ _)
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
theorem Level.seedFee (st : Level A a u w H X s) (thin : LocalCap A d) (hd : 0<d)
    (px : P ⊆ X) (yp : Y ⊆ P) (cheap : Paint A Y n) (save : n+h≤Y.card) :
    Paint A (univ \ Sends A H P) (s+d*P.card-h) := by
  obtain ⟨_,j,lim,base⟩ := st.paid
  have yc := paintUnion A _ _ cheap (paySet A ori (P \ Y))
  rw [union_sdiff_of_subset yp,card_sdiff_of_subset yp] at yc
  have cost := Level.paletteFee A ori st thin hd px yc
  have all := paintUnion A _ _ (paintUnion A _ _ base (paySet A ori (X \ P))) cost
  have := card_sdiff_add_card_eq_card px
  have := card_le_card yp
  refine paySubset A _ _ ?_ all (by omega)
  intro v hv
  by_cases vh : v∈H
  · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨vh,(mem_sdiff.mp hv).2⟩))
  by_cases vp : v∈P
  · exact mem_union_right _ (mem_union_left _ vp)
  apply mem_union_left
  by_cases vx : v∈X
  · exact mem_union_right _ (mem_sdiff.mpr ⟨vx,vp⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,vh⟩,vx⟩)

include ori in
theorem Level.capLayers (st : Level A a u w H X s) (thin : LocalCap A d)
    (hm : 5≤X.card) (cash : d+3+r≤2*X.card) (slack : d+3*r+2*NeedRow r≤3*X.card)
    (pos : 0<r) (lim : r≤X.card) (yx : Y ⊆ X) (room : (X \ Y).card≤6*k)
    (hh : h≤X.card) (price : ∀ P ⊆ X, Y ⊆ P → Paint A (univ \ Sends A H P) (s+d*P.card-h))
    (few : ∀ v∈H, ((X \ Y).filter fun x => ¬A x v).card≤r)
    (skip : 2*(r+(t-X.card)-1)<X.card)
    (cost : d*(Y.card+2*k)+4*(d+1)+2 ≤ 2*t+X.card+h) :
    Placed A a u w := by
  obtain ⟨P,px,yp,size,T,pay,exceptions⟩ := Level.selectLayers A ori st thin slack pos yx room
  have paid := paintUnion A _ _ (price P px yp) pay
  have spend := Nat.mul_le_mul_left d size
  have bill := st.bill
  have mt := st.mt
  have cap : c+(s+d*P.card-h+4*(d+1)) ≤ 2*(c+2*t)-2 := by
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




/- Two complementary budgets. The large-rank inequality is independent
   of both chromatic prices. The other inequality uses their sum. -/
include ori in
theorem Level.windowDC (st : Level A a u w H X s) (thin : LocalCap A d) (hd : 0<d)
    (big : 5≤X.card) (pop : k+6*g≤r+1) (zdef : z=k+2*g) (zmin : d+1≤z)
    (pos : 0<r) (bound : 2*(r+1)≤X.card)
    (cash : d+3+X.card/2≤2*X.card)
    (wide : d+2*(X.card/2)+2*NeedRow (X.card/2)≤3*X.card)
    (slack : d+3*r+2*NeedRow r≤3*X.card)
    (skip : 2*(r+(t-X.card)-1)<X.card)
    (cost₀ : d*(2*((X.card+5)/6))+4*(d+1)+2≤2*t+X.card)
    (cost₁ : d*(k+2*((X.card-k+5)/6))+4*(d+1)+2≤2*t+X.card+(z-(d+1)))
    (low : d*(X.card-X.card/2)+X.card+4*d+5≤2*t+2*X.card+z+(r+1))
    (high : d*(X.card-X.card/2)+3*d+2≤4*X.card) :
    Placed A a u w := by
  by_cases few : ∀ v∈H, (X.filter fun x => ¬ A x v).card≤r
  · refine Level.capLayers A ori st thin (by omega) (by omega) slack pos (by omega)
      (empty_subset X) (k:=(X.card+5)/6) (h:=0) (by simp;omega) (by omega) ?_ ?_ skip (by simpa using cost₀)
    · intro P px _
      exact reuseColors A ori _ _ st.paid st.back _ px (e:=d) (fun _ hx => Level.localCaps A st thin _ (px hx))
    · simpa using few
  push Not at few
  have cheap (v) (vh : v∈H) : Paint A (X.filter fun x => ¬A x v) (d+1) := by
    have off : v∉X := fun vx => Finset.disjoint_left.mp st.paid.1 vx vh
    refine paySubset A _ _ ?_ (thin v X off) le_rfl
    intro x hx
    obtain ⟨xx,miss⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xx,st.back x xx _ vh,miss⟩
  obtain ⟨v,vh,many⟩ := few
  obtain ⟨W,sub,ws⟩ := exists_subset_card_eq (show r+1≤(X.filter fun x => ¬A x v).card by omega)
  have wx := sub.trans (filter_subset _ _)
  have wc : Paint A W (d+1) := paySubset A _ _ sub (cheap _ vh) le_rfl
  obtain ⟨Y,yw,ys⟩ := exists_subset_card_eq (show k≤W.card by omega)
  have yx := yw.trans wx
  have := card_sdiff_add_card_eq_card yw
  have := card_sdiff_add_card_eq_card yx
  obtain ⟨U,uw,us⟩ := exists_subset_card_eq (show 6*g≤(W \ Y).card by omega)
  have uy : U ⊆ X \ Y := uw.trans (sdiff_subset_sdiff wx Subset.rfl)
  obtain ⟨P,px,yp,size',hit,T,pay,exceptions⟩ := Level.balancedLayers A ori st thin slack
    (by omega) yx uy us (k:=(X.card-k+5)/6) (by omega)
  obtain ⟨Z,zz,zs⟩ := exists_subset_card_eq (show z≤(P ∩ (Y ∪ U)).card by omega)
  have zp : Z ⊆ P := zz.trans inter_subset_left
  have zw : Z ⊆ W := zz.trans (inter_subset_right.trans (union_subset yw (uw.trans sdiff_subset)))
  have zc : Paint A Z (d+1) := paySubset A _ _ zw wc le_rfl
  have price := Level.seedFee A ori st thin hd px zp zc (h:=z-(d+1)) (by omega)
  have paid := paintUnion A _ _ price pay
  have bill := st.bill
  have mt := st.mt
  have cap : c+(s+d*P.card-(z-(d+1))+4*(d+1)) ≤ 2*(c+2*t)-2 := by
    have spend := Nat.mul_le_mul_left d size'
    rw [ys] at spend
    have := card_le_card zp
    have := Nat.mul_le_mul_right P.card hd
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
    have large : r<M.card := by
      rw [eq]
      have := card_sdiff_add_card_eq_card (show Incoming A X y ⊆ X from filter_subset _ _)
      omega
    obtain ⟨C,cm,cs⟩ := exists_subset_card_eq (show r+1≤M.card by omega)
    have off : Disjoint Z C := Finset.disjoint_left.mpr fun _ xz xc =>
      (mem_filter.mp (cm xc)).2 (all _ (zp xz))
    exact no (Level.paidOverlap A ori st thin hd (by omega) (by omega) (zp.trans px)
      (cm.trans (filter_subset _ _)) off zc (paySubset A _ _ cm (cheap _ yh) le_rfl)
      big cash wide (by omega) high)
  obtain ⟨x,hx,B,bq,sub,more,upper⟩ := Level.needLayer A ori st thin (by omega) big (by omega)
    no deg path inside
  have inc : B ⊆ Band A a w H X P {x} r (B.card-(X.card-r)) \ T := fun _ hv =>
    mem_sdiff.mpr ⟨sub hv,fun vt => Finset.disjoint_left.mp off (bq hv) (mem_union_right _ vt)⟩
  have := (card_le_card inc).trans (exceptions x hx (B.card-(X.card-r)) (by omega) (by omega))
  omega




/- A scalar test for any local cap. Its inputs are independent of D. -/
def PaletteDC (d t m : ℕ) : Prop :=
  d+3+m/2≤2*m ∧ d+2*(m/2)+2*NeedRow (m/2)≤3*m ∧
  d*(m-m/2)+3*d+2≤4*m ∧
  (d*(m-m/2)+m+2*d+3≤2*t+2*m ∨
    ∃ k g r : ℕ, k+6*g≤r+1 ∧ d+1≤k+2*g ∧ 0<r ∧ 2*(r+1)≤m ∧
      d+3*r+2*NeedRow r≤3*m ∧ 2*(r+(t-m)-1)<m ∧
      d*(2*((m+5)/6))+4*(d+1)+2≤2*t+m ∧
      d*(k+2*((m-k+5)/6))+4*(d+1)+2≤2*t+m+(k+2*g-(d+1)) ∧
      d*(m-m/2)+m+4*d+5≤2*t+2*m+(k+2*g)+(r+1))

include ori in
theorem Level.byPalette (st : Level A a u w H X s) (thin : LocalCap A d) (hd : 0<d)
    (big : 5≤X.card) (rule : PaletteDC d t X.card) : Placed A a u w := by
  obtain ⟨cash,wide,high,test⟩ := rule
  rcases test with ok | ⟨k,g,r,pop,zm,pos,bd,slack,skip,cost₀,cost₁,low⟩
  · apply Level.paidOverlap A ori st thin hd _ _ (empty_subset _) (empty_subset _)
      (disjoint_empty_left _) (nilPaint A) (nilPaint A) big cash wide _ high <;> rw [card_empty] <;> omega
  exact Level.windowDC A ori st thin hd big pop rfl zm pos bd cash wide slack skip cost₀ cost₁ low high

theorem paletteHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 6≤t)
    (hd : 0<d) (floor : 2≤f₀) (base : d≤2*f₀) (budget : d*(2*f₀)+2*f₀+3≤2*t)
    (rule : ∀ m : ℕ, 2*f₀+1≤m → m≤t → 2*t+m<d*m+2 → PaletteDC d t m)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) (d+1)) : ContainsSubdigraph D T := by
  apply liftCap D T (d:=d) (by omega : 1<t) _ shape chi small
  intro R inst asym a' u' w' hc inj onto col cap
  rw [show c+t+0+t=c+2*t by omega] at col
  by_contra no
  obtain ⟨H,X,s,st,sz,cost⟩ := capLevel R asym hc ht floor base budget inj onto col cap no
  have := st.bill
  exact no (Level.byPalette R asym st cap hd (by omega) (rule _ sz st.mt (by omega)))


include ori in
theorem Level.eightLayers (st : Level A a u w H X s) (thin : LocalCap A 7)
    (ht : 154≤t) (bound : 5*(t-X.card)≤t+40) : Placed A a u w := by
  have := st.mt
  let R := X.card/2-(t-X.card)-1
  let g := (R+1-19)/6
  apply Level.windowDC A ori st thin (k:=19) (r:=R) (g:=g) (z:=19+2*g) <;>
    (try unfold NeedRow) <;> (try unfold g) <;> (try unfold R) <;> (try omega)
  by_cases cut : (X.card-19+5)/6 ≤ 23 <;> omega

include ori in
theorem Level.eightFull (st : Level A a u w H X s) (thin : LocalCap A 7)
    (ht : 154≤t) (all : X.card=t) : Placed A a u w :=
  Level.eightLayers A ori st thin ht (by omega)

include ori in
theorem eightPlaced (hc : 1<c) (ht : 154≤t)
    (inj : Function.Injective a) (onto : Function.Surjective w)
    (chi : ((2*(c+2*t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (thin : LocalCap A 7) : Placed A a u w := by
  by_contra no
  obtain ⟨H,X,s,st,bd⟩ := eightShort A ori hc ht inj onto chi thin no
  exact no (Level.eightLayers A ori st thin ht (by omega))

theorem eightHost (D : Digraph V) (T : Digraph (Fin k)) (ht : 154≤t)
    (shape : Full c t 0 t true T)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (small : ∀ x, Cheap D (Remote D x) 8) : ContainsSubdigraph D T := by
  apply liftCap D T (d:=7) (by omega : 1<t) _ shape chi small
  intro R inst asym a' u' w' hc inj onto col cap
  rw [show c+t+0+t=c+2*t by omega] at col
  exact eightPlaced R asym hc ht inj onto col cap

#print axioms firstFloor
#print axioms stallFloor
#print axioms accountFloor
#print axioms capLevel
#print axioms eightLevel
#print axioms Level.baseFee
#print axioms Level.paletteFee
#print axioms coverNeighbours
#print axioms Level.receivedPrice
#print axioms Level.priceRow
#print axioms Level.paidSide
#print axioms Level.paidPair
#print axioms Level.paidOverlap
#print axioms eightShort
#print axioms Level.balancedLayers
#print axioms Level.seedFee
#print axioms Level.capLayers
#print axioms Level.windowDC
#print axioms Level.byPalette
#print axioms paletteHost
#print axioms Level.eightLayers
#print axioms Level.eightFull
#print axioms eightPlaced
#print axioms eightHost

end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third.Return.Screen.Plan.Localize.Duo.Late.Focus
