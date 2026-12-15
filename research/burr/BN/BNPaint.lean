import BNSeed

/- A primeira ordenação fixa as cores dos postos baixos e de C.
   As classes da segunda ordenação recebem cores consecutivas.
   A prova de extensão adapta AUBranch e usa Thirteen.biPaint. -/
namespace BurrP1.Twin.Spine.Fresh
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A] {c m a r : ℕ} {f L : V → ℕ}
set_option maxHeartbeats 5000000

/-- O corte do último posto de saída abaixo de r paga as cores baixas. -/
theorem earlyFee (ori : ∀ x y,A x y → ¬ A y x)
    (peak : DownCut.Peak A r a m (r-1) f) (hr : 4≤r)
    (p : V → Fin (2*(m+1)+1)) (low : ∀ y, 0<f y → f y<r → (p y).val+1=f y)
    (x : V) (z : f x=0) :
    ∃ q<r, (∀ y, A x y → f y<r → f y≤q) ∧
      2*(inc A (pool f q) x).card+
        (((out A (Rich.Low f q) x ∪ inc A (Rich.Low f q) x).image p).card) ≤
          2*m+(inc A (High f q) x).card := by
  let O := out A (Rich.Low f (r-1)) x
  let q := O.sup f
  have small : q<r := by
    have b : q ≤ r-1 := Finset.sup_le fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.2
    omega
  have arc (pos : 0<q) : ∃ y, A x y ∧ f y=q := by
    have ne : O.Nonempty := by
      by_contra h
      simp [q,not_nonempty_iff_eq_empty.mp h] at pos
    obtain ⟨y,hy,h⟩ := O.exists_max_image f ne
    exact ⟨y,(mem_filter.mp hy).2,le_antisymm (le_sup hy) (Finset.sup_le h)⟩
  have pay : 2*(inc A (pool f q) x).card+TightStage.cost A f r a q x ≤
          2*m+(inc A (High f q) x).card := by
    by_cases b : q<r-1
    · exact peak.1.fee x z q b arc
    have eq : q=r-1 := by omega
    rw [eq]
    apply (DownCut.enroll A ori peak z (by omega) ?_).resolve_right
    · rintro ⟨e,_⟩;omega
    intro pos
    obtain ⟨y,e,h⟩ := arc (by omega)
    exact ⟨y,e,by omega⟩
  refine ⟨q,small,?_,le_trans (Nat.add_le_add_left ?_ _) pay⟩
  · intro y e hy
    by_cases h : f y=0
    · omega
    exact le_sup (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩,e⟩ : y∈O)
  rw [TightStage.cost,if_neg small.ne]
  apply le_min
  · apply smallImage
    intro y hy
    have info : y∈Rich.Low f q := by
      rcases mem_union.mp hy with e|e <;> exact (mem_filter.mp e).1
    have z := (mem_filter.mp info).2
    have := low y z.1 (by omega)
    omega
  let D := out A (Rich.Low f q) x
  have few : (D.image p).card≤(D.image f).card := by
    apply card_le_card_of_injOn (fun t => t.val+1)
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      have k := (mem_filter.mp (mem_filter.mp hv).1).2
      exact mem_image.mpr ⟨v,hv,(low v k.1 (by omega)).symm⟩
    intro u _ v _ e;apply Fin.ext;dsimp at e;omega
  rw [image_union]
  exact (card_union_le _ _).trans (Nat.add_le_add few card_image_le)
#print axioms earlyFee

/-- Sem saída para os níveis, o custo inicial basta.
    Adiciona-se uma cor para o posto r e uma para a única saída a C. -/
theorem quiet (ori : ∀ x y,A x y → ¬ A y x)
    (peak : DownCut.Peak A r a m (r-1) f) (hr : 4≤r)
    (old : ∀ x,0<f x → (0<L x ↔ 0<P A f r x))
    (p : V → Fin (2*(m+1)+1)) (low : ∀ y, 0<f y → f y≤r → (p y).val+1=f y)
    (x : V) (z : f x=0)
    (none : ∀ y, A x y → L y=0)
    (one : ¬∃ y w, A x y ∧ A x w ∧ y≠w ∧ C A f r y ∧ C A f r w) :
    let F := univ.filter (fun v => 0<f v ∨ 0<L v)
    let B := univ.filter (fun v => f v=0 ∧ L v=0)
    2*(inc A B x).card + ((out A F x ∪ inc A F x).image p).card ≤ 2*(m+1) := by
  intro F B
  obtain ⟨q,qr,ceiling,pay⟩ := earlyFee A ori peak hr p (fun y a b => low y a b.le) x z
  let D := out A (Rich.Low f q) x ∪ inc A (Rich.Low f q) x
  let S := inc A (F ∩ pool f q) x
  let R := (out A F x).filter fun y => f y=r
  let U := (out A F x).filter fun y => r<f y
  have rc : (R.image p).card≤1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    have := (mem_filter.mp hy).2
    have := (mem_filter.mp hv).2
    have := low y (by omega) (by omega)
    have := low v (by omega) (by omega)
    apply Fin.ext;omega
  have cc (v) (hv : v∈U) : A x v ∧ C A f r v := by
    obtain ⟨mem,lt⟩ := mem_filter.mp hv
    have e := (mem_filter.mp mem).2
    have := old v (by omega)
    have := none v e
    exact ⟨e,lt,by omega⟩
  have uc : (U.image p).card≤1 := by
    refine card_image_le.trans (card_le_one.mpr ?_)
    intro y hy v hv
    by_contra ne
    exact one ⟨y,v,(cc y hy).1,(cc v hv).1,ne,(cc y hy).2,(cc v hv).2⟩
  have cover : out A F x ∪ inc A F x ⊆ D ∪ S ∪ R ∪ U := by
    intro y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨mem,e⟩ := mem_filter.mp h
      rcases lt_trichotomy (f y) r with lt|eq|gt
      · have := (mem_filter.mp mem).2
        have := none y e
        exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_univ _,by omega,ceiling y e lt⟩,e⟩))))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,eq⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨h,gt⟩)
    obtain ⟨mem,e⟩ := mem_filter.mp h
    apply mem_union_left
    apply mem_union_left
    by_cases low : 0<f y ∧ f y≤q
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,low⟩,e⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr
      ⟨mem,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩,e⟩)
  have colors := card_le_card (image_mono (f:=p) cover)
  rw [image_union (s₁:=D ∪ S ∪ R),image_union (s₁:=D ∪ S),image_union (s₁:=D)] at colors
  have b1 := card_union_le (D.image p) (S.image p)
  have b2 := card_union_le (D.image p ∪ S.image p) (R.image p)
  have b3 := card_union_le (D.image p ∪ S.image p ∪ R.image p) (U.image p)
  have im := card_image_le (s:=S) (f:=p)
  have sub : inc A (High f q) x ⊆ S := by
    intro y hy
    obtain ⟨h,e⟩ := mem_filter.mp hy
    have gt := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inl (by omega)⟩,
      mem_filter.mpr ⟨mem_univ _,.inr gt⟩⟩,e⟩
  have ds : Disjoint (inc A B x) S := by
    apply Finset.disjoint_left.mpr
    intro y hy ys
    have := (mem_filter.mp (mem_filter.mp hy).1).2
    have := (mem_filter.mp (mem_inter.mp (mem_filter.mp ys).1).1).2
    omega
  have incs : inc A B x ∪ S ⊆ inc A (pool f q) x := by
    apply union_subset
    · apply filter_subset_filter
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _,.inl (mem_filter.mp hy).2.1⟩
    exact filter_subset_filter _ inter_subset_right
  have tot := card_le_card incs
  rw [card_union_of_disjoint ds] at tot
  have := card_le_card sub
  change 2*_+(D.image p).card≤_ at pay
  omega
#print axioms quiet
theorem paint (ori : ∀ x y,A x y → ¬ A y x)
    (peak : DownCut.Peak A r a m (r-1) f)
    (hr : 4≤r) (arm : 2≤a) (sz : r+a+1=c) (bd : c≤m+2)
    (no : ¬∃ x y w, Ascent.Forked A f r a x y w)
    (chi : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (old : ∀ x,0<f x → (0<L x ↔ 0<P A f r x))
    (cap : ∀ x,L x≤a)
    (untied : ∀ x y,A x y → 0<L x → L x≠L y)
    (fee : ∀ x, f x=0 → L x=0 → ∀ j, j≤a →
       ((j=0 ∧ ∃ y w, A x y ∧ A x w ∧ y≠w ∧ C A f r y ∧ C A f r w) ∨
        (0<j ∧ ∃ y, A x y ∧ L y=j)) →
       2*(inc A (univ.filter fun v => (f v=0 ∧ L v=0) ∨ j<L v) x).card+c+j ≤
         2*(m+1)+(inc A (High L j) x).card) : False := by
  let F := univ.filter (fun v => 0<f v ∨ 0<L v)
  let B := univ.filter (fun v => f v=0 ∧ L v=0)
  let E (x) := out A F x ∪ inc A F x
  let dye (x : V) := if 0<L x then c+L x-1 else
    if r<f x then r+f x%(a+1) else f x-1
  have bound (x : V) (j : ℕ) (u : L x≤j) : dye x<c+j := by
    have := Nat.mod_lt (f x) (by omega : 0<a+1)
    unfold dye
    split_ifs <;> omega
  let p (x : V) : Fin (2*(m+1)+1) :=
    ⟨dye x,by have := bound x a (cap x);omega⟩
  have low (y) (pos : 0<f y) (le : f y≤r) : (p y).val+1=f y := by
    have nz : ¬0<L y := fun h => le.not_gt (high A ((old y pos).mp h))
    dsimp only [p,dye]
    rw [if_neg nz,if_neg le.not_gt]
    omega
  have diff (x) (hx : x∈F) (y) (hy : y∈F) (e : A x y) : p x≠p y := by
    intro eq
    have ex := (mem_filter.mp hx).2
    have ey := (mem_filter.mp hy).2
    have same : dye x=dye y := congrArg Fin.val eq
    have mx := Nat.mod_lt (f x) (by omega : 0<a+1)
    have my := Nat.mod_lt (f y) (by omega : 0<a+1)
    by_cases lx : 0<L x
    · have := untied x y e lx
      unfold dye at same
      rw [if_pos lx] at same
      split_ifs at same <;> omega
    by_cases ly : 0<L y
    · unfold dye at same
      rw [if_neg lx,if_pos ly] at same
      split at same <;> omega
    have px : 0<f x := ex.resolve_right lx
    have py : 0<f y := ey.resolve_right ly
    unfold dye at same
    rw [if_neg lx,if_neg ly] at same
    by_cases h : r<f x ∧ r<f y
    · have cx : C A f r x := ⟨h.1,by have := old x px;omega⟩
      have cy : C A f r y := ⟨h.2,by have := old y py;omega⟩
      have := proper A ori peak hr arm no e cx cy
      rw [if_pos h.1,if_pos h.2] at same
      omega
    have ef : f x=f y := by split_ifs at same <;> omega
    by_cases l : f x≤r-1
    · exact peak.1.low _ _ e px l ef
    exact DownCut.breakTie A peak (by omega) e (by rintro rfl;exact ori _ _ e e) (by omega) ef
  have cost (x) (hx : x∈B) :
      2*(inc A B x).card + (∅ : Finset V).card + ((E x).image p).card ≤ 2*(m+1) := by
    rw [card_empty,add_zero]
    obtain ⟨z,lz⟩ := (mem_filter.mp hx).2
    let O := out A F x
    let j := O.sup L
    have stop (y) (e : A x y) : L y≤j := by
      by_cases pos : 0<L y
      · exact le_sup (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inr pos⟩,e⟩ : y∈O)
      omega
    by_cases eligible : (j=0 ∧ ∃ y w, A x y ∧ A x w ∧ y≠w ∧ C A f r y ∧ C A f r w) ∨
        (0<j ∧ ∃ y, A x y ∧ L y=j)
    · have pay := fee x z lz j (Finset.sup_le (fun y _ => cap y)) eligible
      let S := inc A (High L j) x
      let T := F.filter (fun y => L y≤j)
      have sub : E x ⊆ T ∪ S := by
        intro y hy
        rcases mem_union.mp hy with h|h
        · obtain ⟨mem,e⟩ := mem_filter.mp h
          exact mem_union_left _ (mem_filter.mpr ⟨mem,stop y e⟩)
        obtain ⟨mem,e⟩ := mem_filter.mp h
        by_cases l : L y≤j
        · exact mem_union_left _ (mem_filter.mpr ⟨mem,l⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,e⟩)
      have colors := card_le_card (image_mono (f:=p) sub)
      rw [image_union (s₁:=T)] at colors
      have col := colors.trans (card_union_le _ _)
      have cs : (T.image p).card≤c+j := smallImage p T _ fun y hy => bound y j (mem_filter.mp hy).2
      have im := card_image_le (s:=S) (f:=p)
      have dis : Disjoint (inc A B x) S := by
        apply Finset.disjoint_left.mpr
        intro y by' sy
        have := (mem_filter.mp (mem_filter.mp by').1).2
        have := (mem_filter.mp (mem_filter.mp sy).1).2
        omega
      have part : inc A B x ∪ S ⊆ inc A (univ.filter fun v => (f v=0 ∧ L v=0) ∨ j<L v) x := by
        apply union_subset
        · apply filter_subset_filter
          intro y hy
          exact mem_filter.mpr ⟨mem_univ _,.inl (mem_filter.mp hy).2⟩
        apply filter_subset_filter
        intro y hy
        exact mem_filter.mpr ⟨mem_univ _,.inr (mem_filter.mp hy).2⟩
      have count := card_le_card part
      rw [card_union_of_disjoint dis] at count
      change _ ≤ 2*(m+1)+S.card at pay
      omega
    have zero : j=0 := by
      by_contra! h
      have pos : 0<j := Nat.pos_of_ne_zero h
      have ne : O.Nonempty := by
        by_contra g
        simp [j,not_nonempty_iff_eq_empty.mp g] at pos
      obtain ⟨y,hy,top⟩ := O.exists_max_image L ne
      exact eligible (.inr ⟨pos,y,(mem_filter.mp hy).2,le_antisymm (le_sup hy) (Finset.sup_le top)⟩)
    exact quiet A ori peak hr old p low x z (fun y e => by have := stop y e;omega)
      (fun pair => eligible (.inl ⟨zero,pair⟩))
  have dis : Disjoint B F := by
    apply Finset.disjoint_left.mpr
    intro x xb xf
    have := (mem_filter.mp xb).2
    have := (mem_filter.mp xf).2
    omega
  obtain ⟨g,_,pg⟩ := biPaint (fromRel A) (m:=m+1) dis (inc A B) (fun _ => ∅) E p cost
    (by
      intro x hx y hy e
      rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact .inr (.inl (mem_filter.mpr ⟨hx,a⟩))
      exact .inl (mem_filter.mpr ⟨hy,a⟩))
    (by
      intro x hx y hy e
      right;right
      rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,a⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hy,a⟩))
    (by
      intro x hx y hy e
      rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact diff x hx y hy a
      exact (diff y hy x hx a).symm)
  have all (x) : x ∈ B ∪ F := by
    by_cases h : f x=0 ∧ L x=0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have col : (fromRel A).Colorable (2*(m+1)+1) :=
    ⟨Coloring.mk g (fun {x y} e => pg _ (all x) _ (all y) e)⟩
  have : 2*(m+1)+2 ≤ 2*(m+1)+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  omega
#print axioms paint
end BurrP1.Twin.Spine.Fresh
