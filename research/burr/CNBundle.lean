import CMBundle
/- Burr L13.5 CN. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   A necessary obstruction for the full family, plus a conditional embedding.
   We work in the reversed asymmetric orientation. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c t b j n r s k h d l m : ℕ}
set_option maxHeartbeats 3500000
section
variable {ι : Type} [DecidableEq ι]
def HallOn (L : ι → Finset V) (X : Finset ι) : Prop :=
  ∀ Y ⊆ X, Y.card ≤ (Y.biUnion L).card

omit [Fintype V] in
theorem assign (L : ι → Finset V) (X : Finset ι) (ok : HallOn L X) (v : V) :
    ∃ f : ι → V, Set.InjOn f ↑X ∧ ∀ i∈X, f i ∈ L i := by
  have good (Y : Finset ↥X) : Y.card ≤ (Y.biUnion fun i => L i.val).card := by
    have sub : Y.image Subtype.val ⊆ X := image_subset_iff.mpr fun i _ => i.property
    have a := ok _ sub
    rw [card_image_of_injective _ Subtype.val_injective] at a
    apply a.trans
    apply card_le_card
    intro y hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨x,hx,h⟩
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' (fun i : ↥X => L i.val)).mp good
  refine ⟨fun i => if h : i∈X then g ⟨i,h⟩ else v,?_,?_⟩
  · intro i hi j hj e
    simp only [dif_pos (show i∈X from hi),dif_pos (show j∈X from hj)] at e
    exact congrArg Subtype.val (gi e)
  intro i hi
  simpa only [dif_pos hi] using gl ⟨i,hi⟩
#print axioms assign

/- One missing request. Its minimal deficient set can expose ANY
   of its labels, with the others still simultaneously assignable. -/
omit [Fintype V] in
theorem expose (L : ι → Finset V) (X : Finset ι) (i : ι)
    (bad : ¬HallOn L X) (almost : HallOn L (X.erase i)) :
    ∃ J ⊆ X, J.Nonempty ∧ (J.biUnion L).card+1=J.card ∧
      ∀ z∈J, HallOn L (X.erase z) := by
  let D := X.powerset.filter fun J => (J.biUnion L).card < J.card
  have ne : D.Nonempty := by
    unfold HallOn at bad
    push Not at bad
    obtain ⟨J,sj,small⟩ := bad
    exact ⟨J,mem_filter.mpr ⟨mem_powerset.mpr sj,small⟩⟩
  obtain ⟨J,hJ,least⟩ := D.exists_min_image Finset.card ne
  obtain ⟨sj,loss⟩ := mem_filter.mp hJ
  have all (Q) (sq : Q ⊆ X) : Q.card ≤ (Q.biUnion L).card + 1 := by
    by_cases hq : i∈Q
    · have le := (almost _ (erase_subset_erase i sq)).trans
        (card_le_card (biUnion_subset_biUnion_of_subset_left L (erase_subset i Q)))
      have := card_erase_add_one hq
      omega
    have sub : Q ⊆ X.erase i := fun x hx => mem_erase.mpr ⟨by rintro rfl;contradiction,sq hx⟩
    exact (almost Q sub).trans (Nat.le_succ _)
  have sub := mem_powerset.mp sj
  have pay := all J sub
  refine ⟨J,sub,card_pos.mp (by omega),by omega,?_⟩
  intro z hz Y sy
  have ys := sy.trans (erase_subset _ _)
  have count := all (J ∪ Y) (union_subset sub ys)
  rw [union_biUnion] at count
  have small : (J ∩ Y).card < J.card := by
    apply card_lt_card
    refine ⟨inter_subset_left,fun big => ?_⟩
    exact (mem_erase.mp (sy (mem_inter.mp (big hz)).2)).1 rfl
  have enough : (J ∩ Y).card ≤ ((J ∩ Y).biUnion L).card := le_of_not_gt fun lt =>
    small.not_ge (least _ (mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left.trans sub),lt⟩))
  have cut : (J ∩ Y).biUnion L ⊆ J.biUnion L ∩ Y.biUnion L :=
    subset_inter (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
  have := enough.trans (card_le_card cut)
  have := card_union_add_card_inter J Y
  have := card_union_add_card_inter (J.biUnion L) (Y.biUnion L)
  omega
#print axioms expose
end

def Parents (F P : Finset V) (target : Branch t l → V) (g : Branch t l → V) : Prop :=
  Function.Injective g ∧ (∀ i, g i ∉ P ∧ A (g i) (target i)) ∧ ∀ z, g (.inl z) ∈ F

def Lists (P : Finset V) (w : Fin b → Fin t) (g : Branch t l → V) (i : Fin b) :=
  out A univ (g (.inl (w i))) \ (P ∪ univ.image g)

def Possible (F P : Finset V) (target : Branch t l → V) (w : Fin b → Fin t)
    (X : Finset (Fin b)) :=
  ∃ g, Parents A F P target g ∧ HallOn (Lists A P w g) X

/- Freeze all other assigned branches. Any new path avoiding K is legal if
   those branches reach their new sites. The replaced parent
   itself is free as a new leaf, including when the new arc is a triangle edge. -/
include ori in
theorem switch (F P : Finset V) (target : Branch t l → V) (w : Fin b → Fin t)
    (X : Finset (Fin b)) (g : Branch t l → V) (ok : Parents A F P target g)
    (z : Fin t) (rest : HallOn (Lists A P w g) (X.filter fun i => w i ≠ z)) :
    ∃ K : Finset V, g (.inl z) ∉ K ∧ Disjoint P K ∧
      K.card + (X.filter fun i => w i=z).card + 1 ≤ t+l+X.card ∧
      ∀ (Q : Finset V) (aim : Branch t l → V), Disjoint Q K →
        (∀ i, i≠.inl z → A (g i) (aim i)) →
        ∀ u, u ∉ Q ∪ K → A u (aim (.inl z)) →
        (X.filter fun i => w i=z).card ≤ (out A univ u \ (Q ∪ K)).card →
        ∀ F' : Finset V, F ⊆ F' → u∈F' → Possible A F' Q aim w X := by
  let Z := X.filter fun i => w i=z
  let Y := X.filter fun i => w i≠z
  let e : Branch t l := .inl z
  let R := (univ.erase e).image g
  obtain ⟨f,fi,fl⟩ := assign _ Y rest (g e)
  let K := R ∪ Y.image f
  have fresh (j) (hj : j∈Y) : f j ∉ P ∪ univ.image g := (mem_sdiff.mp (fl j hj)).2
  have notK : g e ∉ K := by
    intro he
    rcases mem_union.mp he with a|a
    · obtain ⟨i,hi,eq⟩ := mem_image.mp a
      exact (mem_erase.mp hi).1 (ok.1 eq)
    obtain ⟨i,hi,eq⟩ := mem_image.mp a
    exact fresh i hi (mem_union_right _ (mem_image.mpr ⟨e,mem_univ _,eq.symm⟩))
  refine ⟨K,notK,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hk
    rcases mem_union.mp hk with a|a
    · obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact (ok.2.1 i).1 hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    exact fresh i hi (mem_union_left _ hu)
  · have cap := card_union_le R (Y.image f)
    have sz : R.card ≤ (univ.erase e).card := card_image_le
    have sz' : (Y.image f).card ≤ Y.card := card_image_le
    have count : (univ.erase e).card+1=t+l := by
      simpa [Branch] using card_erase_add_one (mem_univ e)
    have split : Z.card+Y.card=X.card := card_filter_add_card_filter_not (fun i => w i=z)
    change K.card+Z.card+1 ≤ _
    unfold K
    omega
  intro Q aim dis compatible u off pt rich F' subF uf
  let g' := Function.update g e u
  have new : g' e=u := Function.update_self _ _ _
  have old (i) (h : i≠e) : g' i=g i := Function.update_of_ne h _ _
  have away (i) (h : i≠e) : g i ∈ K :=
    mem_union_left _ (mem_image_of_mem _ (mem_erase.mpr ⟨h,mem_univ _⟩))
  have uk := (not_or.mp (mt mem_union.mpr off)).2
  have up := (not_or.mp (mt mem_union.mpr off)).1
  refine ⟨g',⟨?_,?_,?_⟩,?_⟩
  · intro i j eq
    by_cases hi : i=e
    · subst i
      by_contra h
      rw [new,old _ (Ne.symm h)] at eq
      exact uk (eq.symm ▸ away _ (Ne.symm h))
    by_cases hj : j=e
    · subst j
      rw [old _ hi,new] at eq
      exact False.elim (uk (eq ▸ away _ hi))
    rw [old _ hi,old _ hj] at eq
    exact ok.1 eq
  · intro i
    by_cases h : i=e
    · rw [h,new];exact ⟨up,pt⟩
    rw [old _ h];exact ⟨fun a => Finset.disjoint_left.mp dis a (away i h),compatible i h⟩
  · intro i
    by_cases h : Sum.inl i=e
    · rw [h,new];exact uf
    rw [old _ h];exact subF (ok.2.2 i)
  intro J sj
  let D := J.filter fun i => w i ≠ z
  let M := J.biUnion (Lists A Q w g')
  have sub : D ⊆ Y := filter_subset_filter _ sj
  have inK : D.image f ⊆ K := fun _ a => mem_union_right _ (image_mono f sub a)
  have inside : D.image f ⊆ M := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨mem,ne⟩ := mem_filter.mp hi
    obtain ⟨a,q⟩ := mem_sdiff.mp (fl i (sub hi))
    refine mem_biUnion.mpr ⟨i,mem,?_⟩
    unfold Lists
    rw [old _ (fun h => ne (Sum.inl.inj h))]
    refine mem_sdiff.mpr ⟨a,fun bad => ?_⟩
    rcases mem_union.mp bad with v|v
    · exact Finset.disjoint_left.mp dis v (inK (mem_image_of_mem _ hi))
    obtain ⟨j,_,eq⟩ := mem_image.mp v
    by_cases h : j=e
    · rw [h,new] at eq
      exact uk (eq.symm ▸ inK (mem_image_of_mem _ hi))
    rw [old _ h] at eq
    exact q (mem_union_right _ (mem_image.mpr ⟨_,mem_univ _,eq⟩))
  have len : (D.image f).card = D.card := card_image_of_injOn (fi.mono sub)
  have sum := card_filter_add_card_filter_not (s:=J) (fun i => w i=z)
  change (J.filter fun i => w i=z).card+D.card=J.card at sum
  change J.card≤M.card
  by_cases act : (J.filter fun i => w i=z).Nonempty
  · obtain ⟨i,hi⟩ := act
    obtain ⟨mem,eq⟩ := mem_filter.mp hi
    let S := out A univ u \ (Q ∪ K)
    have free : S ⊆ M := by
      intro v hv
      obtain ⟨a,r⟩ := mem_sdiff.mp hv
      refine mem_biUnion.mpr ⟨i,mem,?_⟩
      unfold Lists
      rw [eq,show Sum.inl z=e from rfl,new]
      refine mem_sdiff.mpr ⟨a,fun bad => ?_⟩
      rcases mem_union.mp bad with v|v
      · exact r (mem_union_left _ v)
      obtain ⟨j,_,ej⟩ := mem_image.mp v
      by_cases h : j=e
      · rw [h,new] at ej
        rw [← ej] at a
        exact ori _ _ (mem_filter.mp a).2 (mem_filter.mp a).2
      rw [old _ h] at ej
      exact r (mem_union_right _ (ej ▸ away _ h))
    have dis : Disjoint S (D.image f) := Finset.disjoint_left.mpr fun _ a b =>
      (mem_sdiff.mp a).2 (mem_union_right _ (inK b))
    have count := card_le_card (union_subset free inside)
    rw [card_union_of_disjoint dis] at count
    have lower : (J.filter fun i => w i=z).card ≤ S.card :=
      (card_le_card (filter_subset_filter _ sj)).trans rich
    omega
  rw [not_nonempty_iff_eq_empty.mp act,card_empty] at sum
  have := card_le_card inside
  omega
#print axioms switch

/- Among the exposed parents one necessarily points to a large part of P.
   This uses expansion BEFORE deleting the spine. -/
theorem crowded (F P : Finset V) (w : Fin b → Fin t) (onto : Function.Surjective w)
    (g : Branch t l → V) (gi : Function.Injective g) (gf : ∀ i, g (.inl i)∈F)
    (exp : Expand (Thirteen.flip A) (b+l+h-1) t F)
    (J : Finset (Fin b)) (ne : J.Nonempty)
    (loss : (J.biUnion (Lists A P w g)).card+1=J.card) :
    ∃ i ∈ J, h < (out A univ (g (.inl (w i))) ∩ P).card := by
  let v := fun i => g (.inl (w i))
  let U := J.image v
  let G := univ.image g
  have su : U ⊆ F := image_subset_iff.mpr fun _ _ => gf _
  have sg : U ⊆ G := image_subset_iff.mpr fun i _ => mem_image_of_mem _ (mem_univ (.inl (w i) : Branch t l))
  have uall : univ.image v = univ.image (fun i : Fin t => g (.inl i)) := by
    ext x
    constructor
    · rintro e
      obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact mem_image_of_mem _ (mem_univ (w i))
    intro e
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    obtain ⟨j,rfl⟩ := onto i
    exact mem_image_of_mem v (mem_univ j)
  have full : (univ.image v).card=t := by
    rw [uall,card_image_of_injective _ (fun _ _ e => Sum.inl.inj (gi e)),card_univ,Fintype.card_fin]
  have small : U.card ≤ t := (card_le_card (image_mono v (subset_univ J))).trans full.le
  obtain ⟨x,hx,pay⟩ := exp U su (ne.image v) small
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine ⟨i,hi,?_⟩
  let R := out A univ (v i)
  let N := J.biUnion (Lists A P w g)
  have cover : R \ U ⊆ (R ∩ P) ∪ (G \ U) ∪ N := by
    intro y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    by_cases p : y∈P
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨a,p⟩))
    by_cases r : y∈G
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨r,b⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨a,fun e =>
      (mem_union.mp e).elim p r⟩⟩)
  have := (card_le_card cover).trans (card_union_le _ _)
  have := card_union_le (R ∩ P) (G \ U)
  have := card_sdiff_add_card_eq_card sg
  have gc : G.card ≤ t+l := card_image_le.trans (by simp [Branch])
  have num := Half.loadCount v J univ (subset_univ _)
  rw [full,card_univ,Fintype.card_fin] at num
  change J.card+t ≤ b+U.card at num
  change b+l+h-1 < (R \ U).card at pay
  change N.card+1=J.card at loss
  change h < (R ∩ P).card
  omega
#print axioms crowded

/-- The parent y is outside the protected part. Every new parent is
    tested after removing the old parent and its complete private branch. -/
def Locked (F P : Finset V) (v y : V) (t l b h r : ℕ) :=
  y∈F ∧ y∉P ∧ A y v ∧ h < (out A univ y ∩ P).card ∧
  ∃ (m : ℕ) (K : Finset V), 0<m ∧ m≤r ∧ y∉K ∧ Disjoint P K ∧
    K.card+m+1 ≤ t+l+b ∧
    ∀ u, u∈F ∨ K.card+m+1=t+l+b → u ∉ P ∪ K → A u v → (out A univ u \ (P ∪ K)).card < m

/-- Simultaneous change of parent, spine and leaves at a single branch.
    The same protected set rules out every compatible new path. -/
def Barrier (F P : Finset V) (g : Branch t l → V) (z : Fin t) (b r : ℕ)
    (route : Finset V → (Branch t l → V) → Prop) :=
  ∃ (m : ℕ) (K : Finset V), 0<m ∧ m≤r ∧ g (.inl z)∉K ∧
    Disjoint P K ∧ K.card+m+1 ≤ t+l+b ∧
    ∀ Q aim, route Q aim → Disjoint Q K → (∀ i, i≠.inl z → A (g i) (aim i)) →
    ∀ u, u∈F ∨ K.card+m+1=t+l+b → u ∉ Q ∪ K → A u (aim (.inl z)) →
        (out A univ u \ (Q ∪ K)).card < m

include ori in
theorem blocked (F P : Finset V) (target : Branch t l → V) (w : Fin b → Fin t)
    (X : Finset (Fin b)) (g : Branch t l → V) (ok : Parents A F P target g)
    (route : Finset V → (Branch t l → V) → Prop) (here : route P target)
    (failure : ∀ Q aim, route Q aim → ¬ Possible A univ Q aim w univ)
    (bad : ∀ Q aim, route Q aim → ¬Possible A F Q aim w X) (j : Fin b) (mem : j∈X)
    (rematch : HallOn (Lists A P w g) (X.erase j))
    (crowd : h < (out A univ (g (.inl (w j))) ∩ P).card) :
    Locked A F P (target (.inl (w j))) (g (.inl (w j))) t l b h
        (univ.filter fun i => w i=w j).card ∧
    Barrier A F P g (w j) b (univ.filter fun i => w i=w j).card route := by
  let z := w j
  have rest : HallOn (Lists A P w g) (X.filter fun r => w r ≠ z) := by
    intro Q sq
    apply rematch Q
    intro a ha
    obtain ⟨q,e⟩ := mem_filter.mp (sq ha)
    exact mem_erase.mpr ⟨fun p => e (congrArg w p),q⟩
  obtain ⟨K,yk,dis,sz,go⟩ := switch A ori F P target w X g ok z rest
  let m := (X.filter fun r => w r=z).card
  have pos : 0<m := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem,rfl⟩⟩
  have lim : m≤(univ.filter fun r => w r=z).card :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  have all : X.card ≤ b := by simpa using card_le_univ X
  have size : K.card+m+1 ≤ t+l+b := sz.trans (by omega)
  have tight (Q aim) (legal : route Q aim) (d : Disjoint Q K)
      (att : ∀ i, i≠.inl z → A (g i) (aim i))
      (u) (uf : u∈F ∨ K.card+m+1=t+l+b) (off : u∉Q ∪ K) (a : A u (aim (.inl z))) :
      (out A univ u \ (Q ∪ K)).card < m := by
    by_contra! rich
    have doIt := go Q aim d att u off a rich
    rcases uf with uf|full
    · exact bad Q aim legal (doIt F (Subset.refl _) uf)
    have allX : X=univ := eq_univ_of_card X (by rw [Fintype.card_fin];omega)
    have ok' := doIt univ (subset_univ _) (mem_univ _)
    rw [allX] at ok'
    exact failure Q aim legal ok'
  exact ⟨⟨ok.2.2 _,(ok.2.1 _).1,(ok.2.1 _).2,crowd,m,K,pos,lim,yk,dis,size,
    tight P target here dis (fun i _ => (ok.2.1 i).2)⟩,m,K,pos,lim,yk,dis,size,tight⟩
#print axioms blocked

/- With a single private leaf, every opposite edge outside the protected
   vertices is a legal switch. This also covers an edge into y itself. -/
theorem unitLock (F P : Finset V) (v y : V) (lock : Locked A F P v y t l b h 1) :
    ∃ K, y ∉ K ∧ Disjoint P K ∧ K.card+2 ≤ t+l+b ∧
    ∀ u, u∈F ∨ K.card+2=t+l+b → u∉P ∪ K → A u v → ∀ w, A u w → w∈P ∪ K := by
  obtain ⟨_,_,_,_,m,K,lo,hi,yk,dis,size,stop⟩ := lock
  refine ⟨K,yk,dis,by omega,?_⟩
  intro u uf off a w e
  by_contra miss
  have now := stop u (by rcases uf with f|f;exact .inl f;right;omega) off a
  have pos : 0 < (out A univ u \ (P ∪ K)).card := card_pos.mpr
    ⟨w,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,miss⟩⟩
  omega
#print axioms unitLock

/-- Opposite arcs along the actual spine. Both endpoints of every
    chosen pair are distinct from the endpoints of all other pairs. -/
def Track (p : Fin c → V) (B : V → Prop) (d : ℕ) :=
  ∃ n, d<2*n ∧ ∃ u v : Fin n → Fin c,
    Function.Injective u ∧ Function.Injective v ∧ (∀ i j,u i ≠ v j) ∧
    ∀ i, (u i).val+1=(v i).val ∧ B (p (u i)) ∧ B (p (v i))

omit [Fintype V] [DecidableEq V] in
theorem track {B : V → Prop} (p : Fin c → V) (I : Finset (Fin c))
    (sub : ∀ i∈I, i.val<r ∧ B (p i)) (many : r+1+d<2*I.card) :
    Track p B d := by
  let L := I.image Fin.val
  let T := L ∩ L.image Nat.succ
  have short (m) (hm : m ∈ L) : m<r := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact (sub i hi).1
  have cover : L ∪ L.image Nat.succ ⊆ range (r+1) := by
    intro m hm
    apply mem_range.mpr
    rcases mem_union.mp hm with a|a
    · exact Nat.lt_succ_of_lt (short _ a)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    exact Nat.succ_lt_succ (short _ hi)
  have sz : d<T.card := by
    have small := card_le_card cover
    rw [card_range] at small
    have eq := card_union_add_card_inter L (L.image Nat.succ)
    rw [card_image_of_injective _ Nat.succ_injective] at eq
    have len : L.card=I.card := card_image_of_injective _ Fin.val_injective
    unfold T
    omega
  have side : ∃ a : ℕ, d < 2*(T.filter fun i => i%2=a).card := by
    have eq := card_filter_add_card_filter_not (s:=T) (fun i => i%2=0)
    have h : (T.filter fun i => ¬i%2=0)=(T.filter fun i => i%2=1) := by
      ext i; simp only [mem_filter]; exact and_congr_right fun _ => by omega
    rw [h] at eq
    by_cases even : d < 2*(T.filter fun i => i%2=0).card
    · exact ⟨0,even⟩
    exact ⟨1,by omega⟩
  obtain ⟨a,ha⟩ := side
  let W := T.filter fun i => i%2=a
  let e : Fin W.card ≃ ↥W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
  have pairs (i : Fin W.card) : ∃ u v : Fin c,
      u∈I ∧ v∈I ∧ u.val+1=v.val ∧ v.val=(e i).val := by
    obtain ⟨l,hl⟩ := mem_inter.mp (mem_filter.mp (e i).property).1
    obtain ⟨v,hv,ev⟩ := mem_image.mp l
    obtain ⟨m,hm,em⟩ := mem_image.mp hl
    obtain ⟨u,hu,eu⟩ := mem_image.mp hm
    exact ⟨u,v,hu,hv,by omega,ev⟩
  choose u v hu hv adj num using pairs
  refine ⟨W.card,ha,u,v,?_,?_,?_,fun i => ⟨adj i,(sub _ (hu i)).2,(sub _ (hv i)).2⟩⟩
  · intro i j eq
    apply e.injective
    apply Subtype.ext
    rw [←num i,←num j,←adj i,←adj j,eq]
  · intro i j eq
    apply e.injective
    apply Subtype.ext
    rw [←num i,←num j,eq]
  intro i j eq
  have a1 := (mem_filter.mp (e i).property).2
  have a2 := (mem_filter.mp (e j).property).2
  have := adj i
  rw [eq,num i,num j] at this
  omega
#print axioms track

def Path (p : Fin c → V) :=
  Function.Injective p ∧ ∀ i j,i.val+1=j.val → A (p i) (p j)

def Placed (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t) :=
  ∃ f : Tree c t l b → V, Function.Injective f ∧
    ∀ x y, Edge a u w x y → A (f x) (f y)


/- A candidate for position e preserves its two incident path arcs
   when present, and all the attachments at e. -/
def Bypass (p : Fin c → V) (site : Branch t l → Fin c)
    (g : Branch t l → V) (e : Fin c) (u : V) :=
  (∀ i : Fin c, i.val+1=e.val → A (p i) u) ∧
  (∀ i : Fin c, e.val+1=i.val → A u (p i)) ∧
  ∀ z, site z=e → A (g z) u

def Across (F : Finset V) (site : Branch t l → Fin c) (w : Fin b → Fin t)
    (X : Finset (Fin b)) :=
  ∃ p : Fin c → V, Path A p ∧ Possible A F (univ.image p) (p ∘ site) w X

/- Move precisely one position of the spine. Its old image serves
   the exposed request, even when the position itself has attachments. -/
theorem reroute (F : Finset V) (p : Fin c → V) (path : Path A p)
    (site : Branch t l → Fin c) (w : Fin b → Fin t)
    (X : Finset (Fin b)) (g : Branch t l → V)
    (ok : Parents A F (univ.image p) (p ∘ site) g)
    (j : Fin b) (mem : j∈X) (rest : HallOn (Lists A (univ.image p) w g) (X.erase j)) :
    ∃ S : Finset V, S.card+1 ≤ c+t+l+b ∧ univ.image p ∪ univ.image g ⊆ S ∧
      ∀ e, A (g (.inl (w j))) (p e) → ∀ u∉S, Bypass A p site g e u →
        Across A F site w X := by
  let P := univ.image p
  let G := univ.image g
  obtain ⟨f,inj,good⟩ := assign _ _ rest (g (.inl (w j)))
  let S := P ∪ G ∪ (X.erase j).image f
  refine ⟨S,?_,subset_union_left,?_⟩
  · have a := card_union_le (P ∪ G) ((X.erase j).image f)
    have b' := card_union_le P G
    have i : P.card ≤ c := card_image_le.trans (by simp)
    have k : G.card ≤ t+l := card_image_le.trans (by simp [Branch])
    have r : ((X.erase j).image f).card ≤ (X.erase j).card := card_image_le
    have z : X.card ≤ b := by simpa using card_le_univ X
    have := card_erase_add_one mem
    unfold S
    omega
  intro e paid u off byp
  let p' := Function.update p e u
  have pe : p' e=u := Function.update_self _ _ _
  have old (i) (hi : i ≠ e) : p' i=p i := Function.update_of_ne hi _ _
  have free (i) : p i ≠ u := fun a => off
    (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,a⟩)))
  have safe (x) (hx : x∉P) (hu : x≠u) : x∉univ.image p' := by
    intro bad
    obtain ⟨i,_,eq⟩ := mem_image.mp bad
    by_cases hi : i=e
    · rw [hi,pe] at eq; exact hu eq.symm
    rw [old _ hi] at eq
    exact hx (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  have ph : Path A p' := by
    constructor
    · intro i k eq
      by_cases a : i=e
      · by_contra ne
        have b' : k≠e := by grind
        rw [a,pe,old _ b'] at eq
        exact free _ eq.symm
      by_cases b' : k=e
      · rw [old _ a,b',pe] at eq
        exact False.elim (free _ eq)
      rw [old _ a,old _ b'] at eq
      exact path.1 eq
    intro i k ad
    by_cases a : i=e
    · subst i
      rw [pe,old k (by omega)]
      exact byp.2.1 k ad
    rw [old i a]
    by_cases a' : k=e
    · subst k; rw [pe];exact byp.1 i ad
    rw [old k a']
    exact path.2 _ _ ad
  refine ⟨p',ph,g,⟨ok.1,?_,ok.2.2⟩,?_⟩
  · intro z
    refine ⟨safe _ (ok.2.1 z).1 (fun h => off (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨z,mem_univ _,h⟩)))),?_⟩
    change A (g z) (p' (site z))
    by_cases hz : site z=e
    · rw [hz,pe];exact byp.2.2 z hz
    rw [old _ hz];exact (ok.2.1 z).2
  intro J sub
  let U := J.biUnion (Lists A (univ.image p') w g)
  have er : J.erase j ⊆ X.erase j := erase_subset_erase _ sub
  have inside : (J.erase j).image f ⊆ U := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨a,q⟩ := mem_sdiff.mp (good i (er hi))
    have ne : f i ≠ u := fun eq => off (mem_union_right _ (mem_image.mpr ⟨i,er hi,eq⟩))
    exact mem_biUnion.mpr ⟨i,(mem_erase.mp hi).2,mem_sdiff.mpr ⟨a,fun s =>
      (mem_union.mp s).elim (safe _ (fun k => q (mem_union_left _ k)) ne)
        (fun k => q (mem_union_right _ k))⟩⟩
  have count := card_image_of_injOn (inj.mono er)
  change J.card ≤ U.card
  by_cases act : j∈J
  · have extra : p e ∉ (J.erase j).image f := by
      intro hx
      obtain ⟨i,hi,eq⟩ := mem_image.mp hx
      exact (mem_sdiff.mp (good i (er hi))).2
        (mem_union_left _ (mem_image.mpr ⟨e,mem_univ _,eq.symm⟩))
    have use : p e ∈ U := by
      refine mem_biUnion.mpr ⟨j,act,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,paid⟩,?_⟩⟩
      intro b'
      rcases mem_union.mp b' with s|s
      · obtain ⟨i,_,eq⟩ := mem_image.mp s
        by_cases hi : i=e
        · rw [hi,pe] at eq;exact free _ eq.symm
        rw [old i hi] at eq;exact hi (path.1 eq)
      obtain ⟨z,_,eq⟩ := mem_image.mp s
      exact (ok.2.1 z).1 (mem_image.mpr ⟨e,mem_univ _,eq.symm⟩)
    have more := card_le_card (insert_subset use inside)
    rw [card_insert_of_notMem extra,count,card_erase_add_one act] at more
    exact more
  have enough := card_le_card inside
  rw [count,erase_eq_of_notMem act] at enough
  exact enough
#print axioms reroute

theorem finish (F : Finset V) (p : Fin c → V) (path : Path A p)
    (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (ok : Possible A F (univ.image p) (p ∘ Sum.elim a u) w univ) :
    Placed A a u w := by
  obtain ⟨g,⟨gi,att,_⟩,all⟩ := ok
  have dis (i z) : p i ≠ g z := fun e => (att z).1 (mem_image.mpr ⟨i,mem_univ _,e⟩)
  obtain ⟨z,zi,good⟩ := (all_card_le_biUnion_card_iff_existsInjective' (Lists A (univ.image p) w g)).mp
    (fun J => all J (subset_univ _))
  let root := Sum.elim p g
  refine ⟨Sum.elim root z,joinInj (joinInj path.1 gi dis) zi ?_,?_⟩
  · rintro (i|i) j eq
    · exact (mem_sdiff.mp (good j)).2 (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,eq⟩))
    exact (mem_sdiff.mp (good j)).2 (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,eq⟩))
  rintro ((i|(i|i))|i) ((j|(j|j))|j) h <;> simp only [Edge] at h
  all_goals first
    | exact path.2 _ _ h
    | subst j; exact (att _).2
    | subst i; exact (mem_filter.mp (mem_sdiff.mp (good _)).1).2
#print axioms finish

/-- A failed attempt either lacks space at an actual site, with all
    opposite arcs earlier on the path, or has a locked private parent. -/
def First (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (m : ℕ) :=
  ∃ p : Fin c → V, Path A p ∧ (∀ i,p i∈F) ∧
    ∃ z : Branch t l, let i := Sum.elim a u z
    (inc A F (p i) \ univ.image p).card < t+l ∧
    Track p (fun x => A x (p i) ∧ ∃ j : Fin c, j.val < i.val ∧ p j=x) m

def Route (site : Branch t l → Fin c) (Q : Finset V) (aim : Branch t l → V) :=
  ∃ p : Fin c → V, Path A p ∧ Q=univ.image p ∧ aim=p ∘ site

/-- No single replacement can free even one of the positions hit by y.
    This includes both ends of every arc supplied by Track. -/
def Sealed (F : Finset V) (p : Fin c → V) (site : Branch t l → Fin c)
    (z : Fin t) (y : V) (w : Fin b → Fin t) :=
  ∃ g, Parents A F (univ.image p) (p ∘ site) g ∧ g (.inl z)=y ∧
    Barrier A F (univ.image p) g z b (univ.filter fun i => w i=z).card (Route A site) ∧
    ∃ S : Finset V, S.card+1 ≤ c+t+l+b ∧ univ.image p ∪ univ.image g ⊆ S ∧
      ∀ e, A y (p e) → ∀ u∉S, ¬ Bypass A p site g e u

def Second (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t) (h d : ℕ) :=
  ∃ p : Fin c → V, Path A p ∧ (∃ g, Parents A F (univ.image p) (p ∘ Sum.elim a u) g) ∧
    ∃ z : Fin t, ∃ y, Locked A F (univ.image p) (p (a z)) y t l b h
      (univ.filter fun i => w i=z).card ∧ Track p (A y) d ∧
      Sealed A F p (Sum.elim a u) z y w

include ori in
omit [Fintype V] in
theorem deficient (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (hc : 0<c)
    (pay : c+2*(t+l)+m ≤ n+1) (bad : ¬ Density.colours A F n) (ht : 0<t) :
    Chosen A F a u ∨ First A F a u m := by
  let R := fun x y : ↥F => A x.val y.val
  have chi := restrictedChi A ori F (by omega) bad
  obtain ⟨p,pi,path,slots⟩ := Eight.Nine.longPath R (fun x y => ori x.val y.val) hc (by omega) chi
  let L (i : Fin c) := inc R univ (p i) \ univ.image p
  let P := fun i => (p i).val
  have inj : Function.Injective P := fun _ _ e => pi (Subtype.ext e)
  let I (i : Fin c) := univ.filter fun l : Fin c => l.val < i.val ∧ R (p l) (p i)
  have cap (i : Fin c) : n+1 ≤ 2*(L i).card+(c-i.val)+2*(I i).card := by
    have small : (((I i).image p) ∩ univ.image p).card ≤ (I i).card :=
      (card_le_card inter_subset_left).trans card_image_le
    exact (slots _ Subset.rfl i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 small) _)
  let idx := Sum.elim a u
  by_cases enough : ∀ z, t+l ≤ (L (idx z)).card
  case neg =>
    push Not at enough
    obtain ⟨z,small⟩ := enough
    let i := idx z
    have weak : (L i).card < t+l := small
    right
    refine ⟨P,⟨inj,path⟩,fun j => (p j).property,z,?_,?_⟩
    · have sub : inc A F (P i) \ univ.image P ⊆ (L i).image Subtype.val := by
        intro v hv
        obtain ⟨a,b⟩ := mem_sdiff.mp hv
        obtain ⟨vf,arc⟩ := mem_filter.mp a
        refine mem_image.mpr ⟨⟨v,vf⟩,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,arc⟩,?_⟩,rfl⟩
        intro e
        obtain ⟨j,_,eq⟩ := mem_image.mp e
        exact b (mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val eq⟩)
      exact lt_of_le_of_lt ((card_le_card sub).trans card_image_le) weak
    apply track P (I i) (r:=i.val)
      (fun j h => ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2,j,(mem_filter.mp h).2.1,rfl⟩)
    have := cap i
    omega
  left
  have hall (J : Finset (Branch t l)) : J.card ≤ (J.biUnion (L ∘ idx)).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have ct : J.card ≤ t+l := by simpa [Branch] using card_le_univ J
      have sz := ct.trans (enough z)
      exact sz.trans (card_le_card (fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' (L ∘ idx)).mp hall
  refine ⟨P,fun z => (g z).val, ?_, ?_, ?_, path, ?_, fun z => (g (.inl z)).property⟩
  · intro i j eq;exact pi (Subtype.ext eq)
  · intro z w eq;exact gi (Subtype.ext eq)
  · intro i z eq;exact (mem_sdiff.mp (gl z)).2 (mem_image.mpr ⟨_,mem_univ i,Subtype.ext eq⟩)
  · intro z;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
#print axioms deficient

include ori in
theorem jammed (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c) (w : Fin b → Fin t)
    (onto : Function.Surjective w) (exp : Expand (Thirteen.flip A) (b+l+h-1) t F)
    (ok : Chosen A F a u) (size : c+d ≤ 2*h ∨ c≤h)
    (fail : ¬ Placed A a u w) : Second A F a u w h d := by
  let site := Sum.elim a u
  have empty : Across A F site w ∅ := by
    obtain ⟨p,g,pi,gi,off,path,arcs,gf⟩ := ok
    refine ⟨p,⟨pi,path⟩,g,⟨gi,fun z => ⟨?_,arcs z⟩,gf⟩,fun Y sy => ?_⟩
    · intro q
      obtain ⟨i,_,eq⟩ := mem_image.mp q
      exact off i z eq
    simp [subset_empty.mp sy]
  have no : ¬ Across A F site w univ := by
    rintro ⟨p,hp,good⟩
    exact fail (finish A F p hp a u w good)
  let D := univ.filter fun X => ¬Across A F site w X
  obtain ⟨X,hx,least⟩ := D.exists_min_image Finset.card ⟨univ,mem_filter.mpr ⟨mem_univ _,no⟩⟩
  have bad := (mem_filter.mp hx).2
  have ne : X.Nonempty := by
    by_contra n
    rw [not_nonempty_iff_eq_empty.mp n] at bad
    exact bad empty
  obtain ⟨i,hi⟩ := ne
  have smaller : Across A F site w (X.erase i) := by
    by_contra n
    exact (card_erase_lt_of_mem hi).not_ge (least _ (mem_filter.mpr ⟨mem_univ _,n⟩))
  obtain ⟨p,hp,g,pg,al⟩ := smaller
  let P := univ.image p
  have stuck : ¬Possible A F P (p ∘ site) w X := fun s => bad ⟨p,hp,s⟩
  obtain ⟨J,sj,nj,eq,ex⟩ := expose _ X i (fun a => stuck ⟨g,pg,a⟩) al
  obtain ⟨j,hj,crowd⟩ := crowded A F P w onto g pg.1 pg.2.2 exp J nj eq
  let y := g (.inl (w j))
  have noAny (Q aim) (r : Route A site Q aim) : ¬Possible A univ Q aim w univ := by
    obtain ⟨q,path,rfl,rfl⟩ := r
    exact fun x => fail (finish A univ q path a u w x)
  have noX (Q aim) (r : Route A site Q aim) : ¬Possible A F Q aim w X := by
    obtain ⟨q,path,rfl,rfl⟩ := r
    exact fun x => bad ⟨q,path,x⟩
  obtain ⟨lock,barrier⟩ := blocked A ori F P _ w X g pg (Route A site)
    ⟨p,hp,rfl,rfl⟩ noAny noX j (sj hj) (ex j hj) crowd
  obtain ⟨S,sz,sub,go⟩ := reroute A F p hp site w X g pg j (sj hj) (ex j hj)
  refine ⟨p,hp,⟨g,pg⟩,w j,y,lock,?_,g,pg,rfl,barrier,S,sz,sub,fun e ey v vs det =>
    bad (go e ey v vs det)⟩
  let I := univ.filter fun i => A y (p i)
  have sub : out A univ y ∩ P ⊆ I.image p := by
    intro v hv
    obtain ⟨a,b⟩ := mem_inter.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp b
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩,rfl⟩
  have many : h<I.card := lt_of_lt_of_le lock.2.2.2.1 ((card_le_card sub).trans card_image_le)
  have bound : I.card ≤ c := by simpa using card_le_univ I
  exact track p I (r:=c) (fun i hi => ⟨i.isLt,(mem_filter.mp hi).2⟩) (by omega)
#print axioms jammed

include ori in
theorem dichotomy (hc : 0<c) (ht : 0<t)
    (a : Fin t → Fin c) (u : Fin l → Fin c) (fits : Fits a j)
    (w : Fin b → Fin t) (onto : Function.Surjective w)
    (chi : ((2*(c+t+l+b)-2-s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (inCost : m+s+1 ≤ 2*b)
    (outCost : d+s+(t-1)/2+j+2 ≤ c+2*t) (span : c≤j)
    (miss : ¬ Placed A a u w) :
    ∃ F, let h := min c ((c+d+1)/2)
         Expand (Thirteen.flip A) (b+l+h-1) t F ∧
         (∀ x ∉ F, (out A univ x).card ≤ b+l+h-1+(t-1)/2) ∧
         (First A F a u m ∨ Second A F a u w h d) := by
  have tb : t≤b := by simpa using Fintype.card_le_of_surjective w onto
  let h := min c ((c+d+1)/2)
  have cost : c+d ≤ 2*h ∨ c≤h := by unfold h;omega
  have less : h≤c := min_le_left _ _
  have cap : 2*h ≤ c+d+1 := by unfold h;omega
  obtain ⟨F,exp,thin⟩ := reserve A ori (D:=b+l+h-1) ht
  refine ⟨F,exp,fun x hx => (thin x hx).2,?_⟩
  have use (ok : Chosen A F a u) := jammed A ori F a u w onto exp ok cost miss
  let n := c+2*(t+b+l)-2-s
  by_cases pal : Density.colours A F n
  · let r := 2*(c+t+l+b)-3-s
    have large : ((r+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
      rwa [show r+1=2*(c+t+l+b)-2-s by unfold r;omega]
    obtain ⟨Z,_,bad,deg⟩ := Density.core A ori (p:=r) (by unfold r;omega) large
    right
    apply use
    apply fullOutside A ori Z F hc a u fits thin _ bad pal (by unfold r n;omega)
      (by unfold r;omega) (by omega)
    intro x hx
    obtain ⟨xz,xf⟩ := mem_sdiff.mp hx
    have degZ : r ≤ (inc A Z x).card+(out A Z x).card := deg _ xz
    have := (thin x xf).2
    have := liftOut A x Z
    have i : (inc A Z x).card ≤ (inc A univ x).card := liftOut (Thirteen.flip A) x Z
    unfold r at degZ
    omega
  rcases deficient A ori F a u hc (m:=m) (by unfold n;omega) pal ht with solved|low
  · exact Or.inr (use solved)
  exact Or.inl low
#print axioms dichotomy

/-- A set of internal directed arcs using 2n separate vertices. -/
def Pairs (S : V → Prop) (d : ℕ) :=
  ∃ n, d<2*n ∧ ∃ u v : Fin n → V, Function.Injective u ∧ Function.Injective v ∧
    (∀ i j,u i ≠ v j) ∧ (∀ i,S (u i) ∧ S (v i) ∧ A (u i) (v i))

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem extract {S B : V → Prop} (p : Fin c → V) (path : Path A p)
    (tr : Track p S d) (sub : ∀ x,S x → B x) : Pairs A B d := by
  obtain ⟨n,high,u,v,ui,vi,dis,ed⟩ := tr
  refine ⟨n,high,p ∘ u,p ∘ v,path.1.comp ui,path.1.comp vi,
    fun i j eq => dis _ _ (path.1 eq),fun i => ?_⟩
  obtain ⟨e,a,b⟩ := ed i
  exact ⟨sub _ a,sub _ b,path.2 _ _ e⟩
#print axioms extract

/- In particular, on a path of at most 2b vertices at the Burr
    threshold, the internal obstruction is impossible. -/
omit [Fintype V] in
theorem early (F : Finset V) (a : Fin t → Fin c) (u : Fin l → Fin c)
    (first : First A F a u m) :
    ∃ i : Branch t l, m < (Sum.elim a u i).val ∧ ∃ x∈F, Pairs A (fun y => A y x) m := by
  obtain ⟨p,path,pf,z,_,tr⟩ := first
  let i := Sum.elim a u z
  refine ⟨z,?_,p i,pf i,extract A p path tr (fun _ h => h.1)⟩
  obtain ⟨n,hi,g,f,gi,fi,dis,edges⟩ := tr
  let L := (univ : Finset (Fin c)).filter fun j => j.val < i.val
  have cover : univ.image g ∪ univ.image f ⊆ L := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with l|l
    · obtain ⟨r,_,rfl⟩ := mem_image.mp l
      obtain ⟨j,hj,eq⟩ := (edges r).2.1.2
      exact path.1 eq ▸ hj
    obtain ⟨r,_,rfl⟩ := mem_image.mp l
    obtain ⟨j,hj,eq⟩ := (edges r).2.2.2
    exact path.1 eq ▸ hj
  have dd : Disjoint (univ.image g) (univ.image f) := by
    apply Finset.disjoint_left.mpr
    intro x xg xf
    obtain ⟨k,_,rfl⟩ := mem_image.mp xg
    obtain ⟨j,_,e⟩ := mem_image.mp xf
    exact dis k j e.symm
  have len := card_le_card cover
  rw [card_union_of_disjoint dd,card_image_of_injective _ gi,card_image_of_injective _ fi,
    card_univ,Fintype.card_fin] at len
  have sub : L.image Fin.val ⊆ range i.val := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (mem_filter.mp hj).2
  have cte := card_le_card sub
  rw [card_range,card_image_of_injective _ Fin.val_injective] at cte
  change m < i.val
  omega
#print axioms early

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem turn {S B : V → Prop} {R : V → V → Prop} (sub : ∀ x y, A x y → R y x)
    (p : Pairs A S d) (sb : ∀ x, S x → B x) : Pairs R B d := by
  obtain ⟨n,hn,u,v,ui,vi,dis,ed⟩ := p
  exact ⟨n,hn,v,u,vi,ui,fun i j => (dis j i).symm,fun i =>
    ⟨sb _ (ed i).2.1,sb _ (ed i).1,sub _ _ (ed i).2.2⟩⟩
#print axioms turn

/-- Many alternatives u with u → y and u → v can re-use y as a leaf.
    For a single missing leaf these are the only two arcs needed.
    For a larger branch the surplus outputs may include the old leaves. -/
def Alternatives (F P : Finset V) (v y : V) (t l b r : ℕ) :=
  ∀ m, 0<m → m≤r → ∃ U : Finset V, t+l+b ≤ U.card+m ∧
    ∀ u∈U, u∈F ∧ u∉P ∧ A u v ∧ A u y ∧
      (1<m → t+l+b-1 ≤ (out A univ u \ P).card)

theorem escape (F P : Finset V) (v y : V) (lock : Locked A F P v y t l b h r) :
    ¬ Alternatives A F P v y t l b r := by
  obtain ⟨_,yp,_,_,m,K,pos,le,yk,_,size,stop⟩ := lock
  intro alt
  obtain ⟨U,len,all⟩ := alt m pos le
  obtain ⟨u,hu,free⟩ := exists_mem_notMem_of_card_lt_card (show K.card<U.card by omega)
  obtain ⟨uf,up,a,e,large⟩ := all u hu
  have low := stop u (.inl uf) (fun w => (mem_union.mp w).elim up free) a
  have one : 0 < (out A univ u \ (P ∪ K)).card := card_pos.mpr
    ⟨y,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,fun w => (mem_union.mp w).elim yp yk⟩⟩
  have many := large (by omega)
  have sub : out A univ u \ P ⊆ (out A univ u \ (P ∪ K)) ∪ K := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    by_cases hx : x ∈ K
    · exact mem_union_right _ hx
    exact mem_union_left _ (mem_sdiff.mpr ⟨a,fun w => (mem_union.mp w).elim b hx⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega
#print axioms escape

/- A sufficient condition allowing both kinds of triangle. Only a
    path carrying all the parents has to pass the exchange test. -/
include ori in
theorem byExchange (hc : 0<c) (ht : 0<t)
    (a : Fin t → Fin c) (u : Fin l → Fin c) (fits : Fits a j)
    (w : Fin b → Fin t) (onto : Function.Surjective w)
    (chi : ((2*(c+t+l+b)-2-s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (inCost : m+s+1 ≤ 2*b)
    (outCost : d+s+(t-1)/2+j+2 ≤ c+2*t) (span : c≤j)
    (inner : ∀ i : Branch t l, m < (Sum.elim a u i).val → ∀ x, ¬ Pairs A (fun y => A y x) m)
    (outer : ∀ F, let h := min c ((c+d+1)/2)
      Expand (Thirteen.flip A) (b+l+h-1) t F →
      (∀ x ∉ F, (out A univ x).card ≤ b+l+h-1+(t-1)/2) →
      ∀ p : Fin c → V, Path A p → (∃ g, Parents A F (univ.image p) (p ∘ Sum.elim a u) g) →
      ∀ z : Fin t, ∀ y∈F, y∉univ.image p → A y (p (a z)) →
      h < (out A univ y ∩ univ.image p).card → Track p (A y) d →
      Sealed A F p (Sum.elim a u) z y w →
      Alternatives A F (univ.image p) (p (a z)) y t l b (univ.filter fun i => w i=z).card) :
    Placed A a u w := by
  by_contra miss
  obtain ⟨F,exp,thin,first|second⟩ := dichotomy A ori hc ht a u fits w onto chi inCost outCost span miss
  · obtain ⟨i,big,x,_,pairs⟩ := early A F a u first
    exact inner i big x pairs
  obtain ⟨p,path,start,z,y,lock,tr,shut⟩ := second
  exact escape A F _ _ _ lock (outer F exp thin p path start z y lock.1 lock.2.1 lock.2.2.1 lock.2.2.2.1 tr shut)
#print axioms byExchange

/- A lock is confined to a degree interval. Even without knowing
   the protected vertices, very large alternative parents are excluded. -/
include ori in
theorem narrow (F P : Finset V) (v y : V) (sz : P.card ≤ c)
    (lock : Locked A F P v y t l b h r)
    (exp : Expand (Thirteen.flip A) (b+l+h-1) t F)
    (thin : ∀ x ∉ F, (out A univ x).card ≤ b+l+h-1+(t-1)/2)
    (ht : 0<t) (tb : t≤b) :
    b+l+h ≤ (out A univ y).card ∧ (out A univ y).card+2 ≤ c+t+l+b ∧
    ∃ m, 0<m ∧ m≤r ∧ ∀ U : Finset V,
      (∀ u∈U, A u v ∧ A u y ∧ b+l+h+(t-1)/2 ≤ (out A univ u).card ∧
        (1<m → c+t+l+b-1 ≤ (out A univ u).card)) →
      U.card+h+m+2 ≤ c+t+l+b := by
  obtain ⟨yf,yp,arc,hits,m,K,pos,le,yk,_,size,stop⟩ := lock
  obtain ⟨x,hx,pay⟩ := exp {y} (singleton_subset_iff.mpr yf) (singleton_nonempty _)
    (by rw [card_singleton];omega)
  rw [mem_singleton.mp hx] at pay
  change b+l+h-1 < (out A univ y \ {y}).card at pay
  have upper (u : V) (uf : u∈F) (off : u ∉ P ∪ K) (a : A u v) :
      (out A univ u).card + 2 ≤ c+t+l+b := by
    have := stop u (.inl uf) off a
    have := card_sdiff_add_card_inter (out A univ u) (P ∪ K)
    have more : (out A univ u ∩ (P ∪ K)).card ≤ P.card+K.card :=
      (card_le_card inter_subset_right).trans (card_union_le _ _)
    omega
  have base : b+l+h ≤ (out A univ y).card := by
    have := pay.trans_le (card_le_card (sdiff_subset (s:=out A univ y) (t:={y})))
    omega
  refine ⟨base,upper y yf
    (fun a => (mem_union.mp a).elim yp yk) arc,m,pos,le,?_⟩
  intro U good
  have sub : U ⊆ (P \ (out A univ y ∩ P)) ∪ K := by
    intro u hu
    obtain ⟨a,e,high,rich⟩ := good u hu
    by_cases uP : u∈P
    · exact mem_union_left _ (mem_sdiff.mpr ⟨uP,fun c =>
        ori u y e (mem_filter.mp (mem_inter.mp c).1).2⟩)
    apply mem_union_right
    by_contra uK
    have uf : u∈F := by by_contra h; have := thin u h; omega
    have off : u ∉ P ∪ K := fun r => (mem_union.mp r).elim uP uK
    have low := stop u (.inl uf) off a
    have one : 0 < (out A univ u \ (P ∪ K)).card := card_pos.mpr
      ⟨y,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,fun r => (mem_union.mp r).elim yp yk⟩⟩
    have := rich (by omega)
    have := upper _ uf off a
    omega
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card (show out A univ y ∩ P ⊆ P from inter_subset_right)
  omega
#print axioms narrow

variable {separate : Bool}
/-- In the reversed orientation a failure with arbitrary sites forces
    either an actual late site or a parent in a narrow degree band. -/
def Trouble (c t l b s d : ℕ) :=
  let h := min c ((c+d+1)/2)
  (2*b < c+s ∧ ∃ x, Pairs A (fun y => A y x) (2*b-1-s)) ∨
    (d+1<c ∧ ∃ y, Pairs A (A y) d ∧ b+l+h ≤ (out A univ y).card ∧
      (out A univ y).card+2 ≤ c+t+l+b ∧
      ∃ v, A y v ∧ ∃ m, 0<m ∧ m+t ≤ b+1 ∧ ∀ U : Finset V,
        (∀ u∈U, A u v ∧ A u y ∧ b+l+h+(t-1)/2 ≤ (out A univ u).card ∧
          (1<m → c+t+l+b-1 ≤ (out A univ u).card)) →
        U.card+h+m+2 ≤ c+t+l+b)

include ori in
theorem locate (hc : 0<c) (ht : 0<t)
    (a : Fin t → Fin c) (u : Fin l → Fin c) (inj : separate=true → Function.Injective a)
    (w : Fin b → Fin t) (onto : Function.Surjective w)
    (chi : ((2*(c+t+l+b)-2-s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (saving : s ≤ budget t separate) (miss : ¬ Placed A a u w) :
    Trouble A c t l b s (budget t separate-s) := by
  have tb : t≤b := by simpa using Fintype.card_le_of_surjective w onto
  let d := budget t separate-s
  let j := if separate then c else c+t-1
  have span : c≤j := by unfold j;split <;> omega
  have bill : d+s+(t-1)/2+j+2 ≤ c+2*t := by
    unfold d j; cases separate <;> simp [budget] at saving ⊢ <;> omega
  have fit : Fits a j := by
    unfold j
    split
    · exact fitsDistinct a (inj (by assumption)) (fun z => (a z).isLt)
    intro z
    have ct : (univ.filter fun v => (a z).val≤(a v).val).card ≤ t :=
      (card_le_univ _).trans (by simp)
    omega
  have lim : budget t separate ≤ 2*t-2 := by unfold budget;split <;> omega
  obtain ⟨F,exp,thin,first|second⟩ := dichotomy A ori hc ht a u fit w onto chi
    (m:=2*b-1-s) (by omega) bill span miss
  · obtain ⟨i,big,x,_,pairs⟩ := early A F a u first
    exact .inl ⟨by have := (Sum.elim a u i).isLt;omega,x,pairs⟩
  obtain ⟨p,path,_,z,y,lock,tr,_⟩ := second
  let h := min c ((c+d+1)/2)
  have cap : (univ.image p).card ≤ c := card_image_le.trans (by simp)
  have lo : h<c := lt_of_lt_of_le lock.2.2.2.1 ((card_le_card inter_subset_right).trans cap)
  have size : d+1<c := by unfold h at lo;omega
  obtain ⟨base,up,m,pos,le,common⟩ := narrow A ori F _ _ _ cap lock exp thin ht tb
  have load : m+t ≤ b+1 := by
    let S := univ.filter fun i => w i=z
    have all : univ.image w=univ := by
      ext x
      obtain ⟨i,rfl⟩ := onto x
      exact iff_of_true (mem_image_of_mem _ (mem_univ i)) (mem_univ _)
    have sub : S.image w ⊆ {z} := image_subset_iff.mpr
      fun i hi => mem_singleton.mpr (mem_filter.mp hi).2
    have bound := card_le_card sub
    rw [card_singleton] at bound
    have n := Half.loadCount w S univ (subset_univ _)
    rw [all,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at n
    change m≤S.card at le
    omega
  exact .inr ⟨size,y,extract A p path tr (fun _ e => e),base,up,p (a z),lock.2.2.1,m,pos,load,common⟩
#print axioms locate

/-- Natural orientation, no hypothesis on loops or double arcs.
    All triangles in the resulting family are vertex disjoint except
    for the shared extreme. -/
theorem necessary (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2-s : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l b separate T)
    (saving : s ≤ budget t separate) (miss : ¬ ContainsSubdigraph D T) :
    (2*b < c+s ∧ ∃ x, Pairs D.Adj (fun y => x ≠ y ∧ D.Adj x y) (2*b-1-s)) ∨
    (budget t separate-s+1<c ∧ ∃ x, Pairs D.Adj (fun y => x ≠ y ∧ D.Adj y x) (budget t separate-s)) := by
  classical
  obtain ⟨e,a,u,w,inj,onto,arcs⟩ := shape
  have hc : 0<c := by have := (a ⟨0,ht⟩).isLt;omega
  have sz : k = c+(t+l)+b := by simpa [Tree,Branch] using Fintype.card_congr e
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  rw [← mirror D,← eq,show k=c+t+l+b by omega] at chi
  have no : ¬Placed E.Adj a u w := by
    rintro ⟨f,fi,fe⟩
    exact miss ⟨f ∘ e,fi.comp e.injective,fun x y ar => sub _ _ (fe _ _ (arcs _ _ ar))⟩
  have ne (x y) (a : E.Adj x y) : x ≠ y := by rintro rfl;exact asym _ _ a a
  rcases locate E.Adj asym hc ht a u inj w onto chi saving no with
    ⟨big,x,pairs⟩|⟨big,x,pairs,_⟩
  · exact .inl ⟨big,x,turn E.Adj sub pairs (fun _ e => ⟨(ne _ _ e).symm,sub _ _ e⟩)⟩
  exact .inr ⟨big,x,turn E.Adj sub pairs (fun _ e => ⟨ne _ _ e,sub _ _ e⟩)⟩
#print axioms necessary

theorem matchingBound (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l b separate T)
    (outgoing : c≤2*b ∨ ∀ x, ¬Pairs D.Adj (fun y => x ≠ y ∧ D.Adj x y) (2*b-1))
    (incoming : c≤budget t separate+1 ∨ ∀ x, ¬Pairs D.Adj (fun y => x ≠ y ∧ D.Adj y x) (budget t separate)) :
    ContainsSubdigraph D T := by
  by_contra miss
  rcases necessary D ht (s:=0) chi T shape (Nat.zero_le _) miss with ⟨big,x,p⟩|⟨big,x,p⟩
  · exact (outgoing.resolve_left (by omega)) x p
  exact (incoming.resolve_left (by omega)) x p
#print axioms matchingBound

theorem shortSpine (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l b separate T ∨ Full c t l b separate (rev T))
    (short : c ≤ budget t separate+1) : ContainsSubdigraph D T := by
  rcases shape with norm|back
  · obtain ⟨_,_,_,_⟩ := sizes _ norm ht
    exact matchingBound D ht chi T norm (.inl (by omega)) (.inl short)
  rw [←mirror D] at chi
  obtain ⟨_,_,_,_⟩ := sizes _ back ht
  obtain ⟨f,fi,fe⟩ := matchingBound (rev D) ht chi (rev T) back (.inl (by omega)) (.inl short)
  exact ⟨f,fi,fun x y e => fe y x e⟩
#print axioms shortSpine

/-- Strengthening of CM after deleting an arbitrary s-colourable set.
    Pairs in the output share no endpoint. The chosen centre is excluded. -/
theorem afterDeletion (D : Digraph V) (ht : 0<t)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l b separate T)
    (miss : ¬ ContainsSubdigraph D T) (saving : s ≤ budget t separate)
    (W : Set V) (pal : (fromRel (fun x y : ↥(Wᶜ) => D.Adj x.val y.val)).Colorable s) :
    let R := fun i j : ↥W => D.Adj i.val j.val
    (2*b < c+s ∧ ∃ x, Pairs R (fun y => x≠y ∧ R x y) (2*b-1-s)) ∨
    (budget t separate-s+1<c ∧ ∃ x, Pairs R (fun y => x≠y ∧ R y x) (budget t separate-s)) := by
  classical
  obtain ⟨_,_,_,_⟩ := sizes _ shape ht
  have arith : s < 2*k-2 := by omega
  let R : Digraph ↥W := ⟨fun x y => D.Adj x.val y.val⟩
  have big : ((2*k-2-s : ℕ) : ℕ∞) ≤ (fromRel R.Adj).chromaticNumber :=
    keep D W (by omega) (by rwa [Nat.sub_add_cancel arith.le]) pal
  apply necessary R ht big T shape saving
  rintro ⟨f,fi,fe⟩
  exact miss ⟨fun i => (f i).val,fun _ _ e => fi (Subtype.ext e),fe⟩
#print axioms afterDeletion

/- In a critical orientation numerous incoming edges are free of the
    protected set. If the frozen set has maximum size, even a candidate
    outside the reserve must fail the swap. -/
include ori in
theorem supply (F P : Finset V) (v y : V) (sz : P.card ≤ c)
    (lock : Locked A F P v y t l b h r)
    (deg : 2*(c+t+l+b)-3 ≤ (inc A univ y).card+(out A univ y).card) :
    ∃ (m : ℕ) (K U : Finset V), 0<m ∧ m≤r ∧ y∉K ∧ Disjoint P K ∧
      K.card+m+1 ≤ t+l+b ∧ h+m+1 ≤ U.card ∧
      (K.card+m+1<t+l+b → h+m+2 ≤ U.card) ∧
      ∀ u∈U, A u y ∧ u∉P ∪ K ∧
        (A u v → u∈F ∨ K.card+m+1=t+l+b →
          1<m ∧ (out A univ u \ (P ∪ K)).card<m) := by
  obtain ⟨yf,yp,arc,hits,m,K,pos,le,yk,dis,size,stop⟩ := lock
  let U := inc A univ y \ (P ∪ K)
  have free : y∉P ∪ K := fun r => (mem_union.mp r).elim yp yk
  have low := stop y (.inl yf) free arc
  have part := card_sdiff_add_card_inter (out A univ y) (P ∪ K)
  have cap : (out A univ y ∩ (P ∪ K)).card ≤ P.card+K.card :=
    (card_le_card inter_subset_right).trans (card_union_le _ _)
  have space := card_sdiff_add_card_eq_card (show out A univ y ∩ P ⊆ P from inter_subset_right)
  have cover : inc A univ y ∩ (P ∪ K) ⊆ (P \ (out A univ y ∩ P)) ∪ K := by
    intro x hx
    obtain ⟨u,e⟩ := mem_inter.mp hx
    rcases mem_union.mp e with a|a
    · exact mem_union_left _ (mem_sdiff.mpr ⟨a,fun z =>
        ori _ _ (mem_filter.mp u).2 (mem_filter.mp (mem_inter.mp z).1).2⟩)
    exact mem_union_right _ a
  have few := (card_le_card cover).trans (card_union_le _ _)
  have eq := card_sdiff_add_card_inter (inc A univ y) (P ∪ K)
  change U.card+_=_ at eq
  refine ⟨m,K,U,pos,le,yk,dis,size,by omega,by omega,?_⟩
  intro u hu
  obtain ⟨i,off⟩ := mem_sdiff.mp hu
  have ey := (mem_filter.mp i).2
  refine ⟨ey,off,fun a f => ⟨?_,stop u f off a⟩⟩
  have one : 0 < (out A univ u \ (P ∪ K)).card := card_pos.mpr
    ⟨y,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ey⟩,free⟩⟩
  exact lt_of_le_of_lt (show 1 ≤ _ from one) (stop u f off a)
#print axioms supply
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch
