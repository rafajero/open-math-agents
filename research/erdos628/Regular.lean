import Nine

/- Erdős 628 P35. Rafael Jerônimo (@rafajero) with Codex.
   Ten distinct pairs on two five-element palettes. Pick two rows
   meeting four columns, then cover every remaining label. -/
namespace E628.Regular
open Finset
variable {V : Type} [DecidableEq V] {S D : Finset V}

omit [DecidableEq V] in
theorem pairSize (f : V → Fin 5) (sz : S.card = 10)
    (lf : ∀ c, (S.filter fun x => f x = c).card ≤ 2) (c : Fin 5) :
    (S.filter fun x => f x = c).card = 2 := by
  let T := S.filter fun x => f x ≠ c
  have sub : T.image f ⊆ univ.erase c := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
  have bound := card_le_card sub
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at bound
  have d := card_le_mul_card_image (f:=f) T 2 (fun i _ =>
    (card_le_card (filter_subset_filter (fun x => f x = i)
      (show T ⊆ S from filter_subset _ _))).trans (lf i))
  have e : (S.filter fun x => f x = c).card + T.card = S.card :=
    card_filter_add_card_filter_not _
  have le := lf c
  omega

omit [DecidableEq V] in
theorem pairImage (f g : V → Fin 5) (sz : S.card = 10)
    (lf : ∀ c, (S.filter fun x => f x = c).card ≤ 2)
    (uniq : Set.InjOn (fun x => (f x,g x)) (S : Set V)) (c : Fin 5) :
    ((S.filter fun x => f x = c).image g).card = 2 := by
  have inj : Set.InjOn g (↑(S.filter fun x => f x = c) : Set V) := by
    intro x hx y hy e
    obtain ⟨xs,xc⟩ := mem_filter.mp hx
    obtain ⟨ys,yc⟩ := mem_filter.mp hy
    exact uniq xs ys (Prod.ext (xc.trans yc.symm) e)
  rw [card_image_of_injOn inj,pairSize f sz lf]

omit [DecidableEq V] in
theorem hit (f : V → Fin 5) (sz : S.card = 10)
    (lf : ∀ c, (S.filter fun x => f x = c).card ≤ 2) (c : Fin 5) :
    ∃ x ∈ S, f x = c := by
  obtain ⟨x,hx⟩ := card_pos.mp ((pairSize f sz lf c).symm ▸
    (by decide : 0 < 2) : 0 < (S.filter fun x => f x = c).card)
  exact ⟨x,mem_filter.mp hx⟩

#print axioms pairSize
#print axioms pairImage
#print axioms hit

/-- Two full f-classes whose union meets four distinct g-classes. -/
theorem rows (f g : V → Fin 5) (sz : S.card = 10)
    (lf : ∀ c, (S.filter fun x => f x = c).card ≤ 2)
    (lg : ∀ c, (S.filter fun x => g x = c).card ≤ 2)
    (uniq : Set.InjOn (fun x => (f x,g x)) (S : Set V)) :
    ∃ P ⊆ S, (P.image f).card = 2 ∧ (P.image g).card = 4 ∧
      ∀ x ∈ S, f x ∈ P.image f → x ∈ P := by
  let A := S.filter fun x => f x = 0
  let T := S.filter fun x => g x ∈ A.image g
  have ts : T ⊆ S := filter_subset _ _
  have ag : (A.image g).card = 2 := pairImage f g sz lf uniq 0
  have tg : T.image g ⊆ A.image g := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2
  have size := card_le_mul_card_image (f:=g) T 2 (fun i _ =>
    (card_le_card (filter_subset_filter (fun x => g x = i) ts)).trans (lg i))
  have small : (T.image f).card < (univ : Finset (Fin 5)).card := by
    have h := card_le_card tg
    rw [card_univ,Fintype.card_fin]
    exact card_image_le.trans_lt (by omega)
  obtain ⟨b,_,missing⟩ := exists_mem_notMem_of_card_lt_card small
  let B := S.filter fun x => f x = b
  have bg : (B.image g).card = 2 := pairImage f g sz lf uniq b
  have ds : Disjoint (A.image g) (B.image g) := by
    refine disjoint_left.mpr ?_
    intro j ja jb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp jb
    obtain ⟨xs,xb⟩ := mem_filter.mp hx
    exact missing (mem_image.mpr ⟨x,mem_filter.mpr ⟨xs,ja⟩,xb⟩)
  obtain ⟨u,us,uz⟩ := hit f sz lf 0
  obtain ⟨v,vs,vb⟩ := hit f sz lf b
  have ne : (0 : Fin 5) ≠ b := fun e => missing (mem_image.mpr ⟨u,
    mem_filter.mpr ⟨us,mem_image_of_mem g (mem_filter.mpr ⟨us,uz⟩)⟩,uz.trans e⟩)
  have eq : (A ∪ B).image f = {0,b} := by
    ext i
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      rcases mem_union.mp hx with ha|hb
      · exact Or.inl (mem_filter.mp ha).2
      · exact Or.inr (mem_filter.mp hb).2
    · rintro (rfl|rfl)
      · exact mem_image.mpr ⟨u,mem_union_left _ (mem_filter.mpr ⟨us,uz⟩),uz⟩
      · exact mem_image.mpr ⟨v,mem_union_right _ (mem_filter.mpr ⟨vs,vb⟩),vb⟩
  refine ⟨A ∪ B,union_subset (filter_subset _ _) (filter_subset _ _),?_,?_,?_⟩
  · rw [eq,card_pair ne]
  · rw [image_union,card_union_of_disjoint ds,ag,bg]
  · intro x xs xf
    rw [eq] at xf
    simp only [mem_insert,mem_singleton] at xf
    exact mem_union.mpr (xf.imp (fun h => mem_filter.mpr ⟨xs,h⟩) (fun h => mem_filter.mpr ⟨xs,h⟩))
#print axioms rows

/-- A set hitting every label leaves an injective complement when
there are at most two points per label. -/
theorem rainbow {α : Type} [Fintype α] [DecidableEq α] (h : V → α)
    (light : ∀ c, (S.filter fun x => h x = c).card ≤ 2)
    (ds : D ⊆ S) (all : D.image h = univ) : Set.InjOn h (↑(S \ D) : Set V) := by
  intro x hx y hy xy
  obtain ⟨xs,xd⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yd⟩ := mem_sdiff.mp hy
  obtain ⟨z,zd,zx⟩ := mem_image.mp (show h x ∈ D.image h by rw [all]; exact mem_univ _)
  by_contra ne
  have nz : z ∉ ({x,y} : Finset V) := by
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact xd zd
    · exact yd zd
  have inc : ({z,x,y} : Finset V) ⊆ S.filter fun a => h a = h x :=
    insert_subset (mem_filter.mpr ⟨ds zd,zx⟩) (insert_subset (mem_filter.mpr ⟨xs,rfl⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨ys,xy.symm⟩)))
  have bound := (card_le_card inc).trans (light (h x))
  rw [card_insert_of_notMem nz,card_pair ne] at bound
  omega
#print axioms rainbow

/-- The regular ten-point case of the four-class deletion problem. -/
theorem classes (f g : V → Fin 5) (sz : S.card = 10)
    (lf : ∀ c, (S.filter fun x => f x = c).card ≤ 2)
    (lg : ∀ c, (S.filter fun x => g x = c).card ≤ 2)
    (uniq : Set.InjOn (fun x => (f x,g x)) (S : Set V)) :
    ∃ U ⊆ S, ∃ J ⊆ U, ((S \ U).image f).card ≤ 2 ∧ ((U \ J).image g).card ≤ 2 ∧
      Set.InjOn f (J : Set V) ∧ Set.InjOn g (J : Set V) := by
  obtain ⟨P,ps,pf,pg,closed⟩ := rows f g sz lf lg uniq
  obtain ⟨c,_,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (P.image g).card < (univ : Finset (Fin 5)).card by rw [pg,card_univ,Fintype.card_fin]; decide)
  let C := S.filter fun x => g x = c
  have cs : C ⊆ S := filter_subset _ _
  have swap : Set.InjOn (fun x => (g x,f x)) (S : Set V) := by
    intro x hx y hy e
    exact uniq hx hy (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
  have cf : (C.image f).card = 2 := pairImage g f sz lg swap c
  have ds : Disjoint (P.image f) (C.image f) := by
    refine disjoint_left.mpr ?_
    intro i ip ic
    obtain ⟨y,yc,rfl⟩ := mem_image.mp ic
    exact miss (mem_image.mpr ⟨y,closed y (cs yc) ip,(mem_filter.mp yc).2⟩)
  let R := P ∪ C
  have rs : R ⊆ S := union_subset ps cs
  have rf : (R.image f).card = 4 := by
    unfold R
    rw [image_union,card_union_of_disjoint ds,pf,cf]
  obtain ⟨d,_,absent⟩ := exists_mem_notMem_of_card_lt_card
    (show (R.image f).card < (univ : Finset (Fin 5)).card by rw [rf,card_univ,Fintype.card_fin]; decide)
  obtain ⟨x,xs,xd⟩ := hit f sz lf d
  let D := insert x R
  have sub : D ⊆ S := insert_subset xs rs
  have df : D.image f = univ := by
    apply eq_univ_of_card
    unfold D
    rw [image_insert,xd,card_insert_of_notMem absent,rf,Fintype.card_fin]
  have dg : D.image g = univ := by
    obtain ⟨y,ys,yc⟩ := hit g sz lg c
    have inc : insert c (P.image g) ⊆ D.image g := by
      apply insert_subset
      · exact mem_image.mpr ⟨y,mem_insert_of_mem (mem_union_right _
          (mem_filter.mpr ⟨ys,yc⟩)),yc⟩
      · exact image_subset_image (subset_union_left.trans (subset_insert _ _))
    apply eq_of_subset_of_card_le (subset_univ _)
    apply le_trans _ (card_le_card inc)
    rw [card_univ,Fintype.card_fin,card_insert_of_notMem miss,pg]
  have pd : P ⊆ D := subset_union_left.trans (subset_insert _ _)
  refine ⟨S \ P,sdiff_subset,S \ D,sdiff_subset_sdiff (Subset.refl _) pd,?_,?_,
    rainbow f lf sub df,rainbow g lg sub dg⟩
  · have inc : S \ (S \ P) ⊆ P := by
      intro y hy
      simp only [mem_sdiff] at hy
      tauto
    exact (card_le_card (image_subset_image inc)).trans pf.le
  · have inc : ((S \ P) \ (S \ D)).image g ⊆ {g x,c} := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      have alt : y = x ∨ y ∈ C := by
        simp only [mem_sdiff,D,R,mem_insert,mem_union] at hy
        tauto
      simp only [mem_insert,mem_singleton]
      rcases alt with rfl|yc
      · exact Or.inl rfl
      · exact Or.inr (mem_filter.mp yc).2
    exact (card_le_card inc).trans card_le_two
#print axioms classes
end E628.Regular
