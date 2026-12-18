import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
/- Burr HC01. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Research on Hall and coloring for the outward reduction by @zxcipo753.
   Reuses parents (H1, bef817c) and Paint (DH, 32e9bf5). -/
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open private OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.listColor from
  OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
open private OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.choices
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.ThreeSpine
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared
  OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch from
  OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
namespace OutwardChain
open scoped Classical
variable {k : ℕ}
set_option maxHeartbeats 1200000 in
lemma parents {T : Digraph (Fin k)} (tree : IsOrientedTree T) {r : Fin k}
    (root : ∀ v, Relation.ReflTransGen T.Adj r v) :
    (∀ x, ¬ T.Adj x r) ∧ ∀ x y z, T.Adj x z → T.Adj y z → x=y := by
  let R (x y : Fin k) := T.Adj y x
  let G := fromRel R
  have symm : G = fromRel T.Adj := by
    ext x y
    simp only [G,fromRel_adj,R,or_comm]
  have gt : G.IsTree := symm.symm ▸ tree.2
  let L x := univ.filter (R x)
  have sum : (∑ x, (L x).card)+1=k := by
    have a := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees R
      (fun x y => tree.1 y x) univ
    change (∑ x, (univ.filter (G.Adj x)).card) = 2*∑ x, (L x).card at a
    have w (x : Fin k) : (univ.filter (G.Adj x)).card = G.degree x := by
      rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
    simp only [w] at a
    have b := gt.card_edgeFinset
    rw [Fintype.card_fin] at b
    have d := G.sum_degrees_eq_twice_card_edges
    omega
  let need x := if x=r then 0 else 1
  have lower (x) : need x ≤ (L x).card := by
    unfold need
    split
    · exact Nat.zero_le _
    next ne =>
      obtain ⟨y,_,e⟩ := (root x).cases_tail.resolve_left ne
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have total : (∑ x, need x)+1=k := by
    have e := sum_erase_add univ need (mem_univ r)
    have a : (∑ x∈univ.erase r, need x) = (univ.erase r).card :=
      (sum_congr rfl (fun x hx => show need x = 1 from if_neg (mem_erase.mp hx).1)).trans
        (by simp)
    have b := card_erase_add_one (mem_univ r)
    rw [card_univ,Fintype.card_fin] at b
    have : need r=0 := if_pos rfl
    omega
  have tight (x) : (L x).card ≤ need x := by
    by_contra! gt'
    have := sum_lt_sum (s:=univ) (fun z _ => lower z) ⟨x,mem_univ x,gt'⟩
    omega
  constructor
  · intro x edge
    have z := tight r
    have t : 0 < (L r).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,edge⟩⟩
    rw [show need r=0 from if_pos rfl] at z
    omega
  intro x y z e h
  exact card_le_one.mp ((tight z).trans (by unfold need;split <;> omega)) x (mem_filter.mpr ⟨mem_univ _,e⟩)
    y (mem_filter.mpr ⟨mem_univ _,h⟩)
end OutwardChain
namespace HallColor
open scoped Classical
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
def Paint (A : V → V → Prop) (B : Finset V) (p : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ B, f x < p) ∧ ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y

theorem splitColors {a b : ℕ} (h : Paint A C a) (j : Paint A (S \ C) b) :
    Paint A S (a+b) := by
  obtain ⟨f,u,p⟩ := h
  obtain ⟨g,v,q⟩ := j
  refine ⟨fun x => if x ∈ C then f x else a+g x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    next h => exact (u x h).trans_le (Nat.le_add_right _ _)
    next h => exact Nat.add_lt_add_left (v x (mem_sdiff.mpr ⟨hx,h⟩)) _
  intro x hx y hy e
  dsimp only
  split_ifs with i l l
  · exact p _ i _ l e
  · have := u _ i
    omega
  · have := u _ l
    omega
  · exact fun z => q _ (mem_sdiff.mpr ⟨hx,i⟩) _ (mem_sdiff.mpr ⟨hy,l⟩) e
      (Nat.add_left_cancel z)

theorem addColor {v : V} {f : V → ℕ} {a t : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x)
    (small : ∀ x ∈ C, f x < t)
    (good : ∀ x ∈ C, ∀ y ∈ C, A x y → f x ≠ f y)
    (ha : a < t)
    (miss : ∀ y ∈ C, A v y ∨ A y v → f y ≠ a) :
    Paint A (insert v C) t := by
  refine ⟨fun x => if x = v then a else f x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    · exact ha
    next ne => exact small _ ((mem_insert.mp hx).resolve_left ne)
  intro x hx y hy e
  dsimp only
  split_ifs with i j j
  · subst x y
    exact (ori _ _ e e).elim
  · subst x
    exact (miss _ ((mem_insert.mp hy).resolve_left j) (.inl e)).symm
  · subst y
    exact miss _ ((mem_insert.mp hx).resolve_left i) (.inr e)
  exact good _ ((mem_insert.mp hx).resolve_left i) _ ((mem_insert.mp hy).resolve_left j) e

theorem palette {v : V} {P : V → Prop} [DecidablePred P] {n : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x) (col : Paint A C n)
    (blocked : ¬ Paint A (insert v C) n)
    (cover : ∀ y ∈ C, A v y ∨ A y v → P y) :
    n ≤ (C.filter P).card := by
  obtain ⟨f,b,d⟩ := col
  have h : range n ⊆ (C.filter P).image f := by
    intro a ha
    by_contra h
    exact blocked (addColor ori b d (mem_range.mp ha) fun y hy e eq =>
      h (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,cover y hy e⟩,eq⟩))
  simpa only [card_range] using (card_le_card h).trans card_image_le

def Absorbs (A : V → V → Prop) (K C : Finset V) : Prop :=
  ∀ x ∈ K, x ∉ C → ∃ y ∈ C, A x y

def Cheap (A : V → V → Prop) (K : Finset V) : Prop :=
  ∃ C ⊆ K, Paint A C 2 ∧ Absorbs A K C

variable {R : V → Finset V → Prop}
def Hit (R : V → Finset V → Prop) (K C : Finset V) : Prop :=
  ∀ x ∈ K, ∀ W, R x W → ∃ y ∈ W, y ∈ C

def Block (A : V → V → Prop) (R : V → Finset V → Prop) (K : Finset V) : Prop :=
  ∃ C ⊆ K, Paint A C 2 ∧ Hit R K C

def Locked (A : V → V → Prop) (R : V → Finset V → Prop) (K : Finset V) : Prop :=
  ∀ x ∈ K, ∀ W, R x W → x ∈ W ∧ ∀ y ∈ K, A x y → y ∈ W

def Tight (A : V → V → Prop) (R : V → Finset V → Prop) (K : Finset V) : Prop :=
  ¬ Block A R K ∧ ∀ D ⊂ K, Block A R D

theorem lockAbsorb (lock : Locked A R K) (cheap : Cheap A K) : Block A R K := by
  obtain ⟨C,hC,c,d⟩ := cheap
  refine ⟨C,hC,c,?_⟩
  intro x hx W w
  obtain ⟨hw,e⟩ := lock _ hx _ w
  by_cases h : x ∈ C
  · exact ⟨x,hw,h⟩
  obtain ⟨y,hy,z⟩ := d _ hx h
  exact ⟨y,e y (hC hy) z,hy⟩

theorem minSupport (fail : ¬ Block A R S) :
    ∃ K ⊆ S, K.Nonempty ∧ Tight A R K := by
  let F := S.powerset.filter fun B => ¬ Block A R B
  obtain ⟨K,h,m⟩ := exists_min_image F Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S),fail⟩⟩
  obtain ⟨s,n⟩ := mem_filter.mp h
  have sk := mem_powerset.mp s
  refine ⟨K,sk,?_,n,?_⟩
  · by_contra empty
    exact n ⟨∅,empty_subset _,⟨fun _ => 0,by simp,by simp⟩,
      fun x hx => (empty ⟨x,hx⟩).elim⟩
  intro D sub
  by_contra bad
  exact (card_lt_card sub).not_ge (m D
    (mem_filter.mpr ⟨mem_powerset.mpr (sub.1.trans sk),bad⟩))

theorem privateCopy (tight : Tight A R K) {x : V} (hx : x ∈ K) :
    ∃ C ⊆ K.erase x, Paint A C 2 ∧ Hit R (K.erase x) C ∧
      ∃ W, R x W ∧ ∀ y ∈ W, y ∉ C := by
  obtain ⟨C,s,c,h⟩ := tight.2 _ (erase_ssubset hx)
  refine ⟨C,s,c,h,?_⟩
  by_contra! no
  apply tight.1
  refine ⟨C,s.trans (erase_subset _ _),c,?_⟩
  intro z hz W w
  by_cases eq : z=x
  · subst z
    exact no W w
  exact h z (mem_erase.mpr ⟨eq,hz⟩) W w

set_option maxHeartbeats 1000000 in
theorem twoWays (ori : ∀ x y, A x y → ¬ A y x)
    (tight : Tight A R K) (lock : Locked A R K) {x : V} (hx : x ∈ K) :
    2 ≤ (K.filter (A x)).card ∧ 2 ≤ (K.filter fun y => A y x).card := by
  constructor
  · let D := K.filter fun y => y ≠ x ∧ ¬ A y x
    have s : D ⊂ K := ⟨filter_subset _ _,fun l => (mem_filter.mp (l hx)).2.1 rfl⟩
    obtain ⟨C,sub,c,h⟩ := tight.2 D s
    have m := sub.trans s.1
    have fail : ¬ Paint A (insert x C) 2 := by
      intro col
      apply tight.1
      refine ⟨insert x C,insert_subset hx m,col,?_⟩
      intro z hz W w
      by_cases ze : z=x
      · subst z
        exact ⟨x,(lock _ hx _ w).1,mem_insert_self _ _⟩
      by_cases e : A z x
      · exact ⟨x,(lock _ hz _ w).2 _ hx e,mem_insert_self _ _⟩
      obtain ⟨y,hy,u⟩ := h _ (mem_filter.mpr ⟨hz,ze,e⟩) _ w
      exact ⟨y,hy,mem_insert_of_mem u⟩
    have q : 2 ≤ (C.filter (A x)).card := palette ori c fail
      fun y hy e => e.resolve_right (mem_filter.mp (sub hy)).2.2
    exact q.trans (card_le_card (filter_subset_filter _ m))
  obtain ⟨C,s,c,h,W,w,b⟩ := privateCopy tight hx
  have m := s.trans (erase_subset _ _)
  have fail : ¬ Paint A (insert x C) 2 := by
    intro col
    apply tight.1
    refine ⟨insert x C,insert_subset hx m,col,?_⟩
    intro z hz U u
    by_cases ze : z=x
    · subst z
      exact ⟨x,(lock _ hx _ u).1,mem_insert_self _ _⟩
    obtain ⟨y,hy,l⟩ := h _ (mem_erase.mpr ⟨ze,hz⟩) _ u
    exact ⟨y,hy,mem_insert_of_mem l⟩
  have q : 2 ≤ (C.filter fun y => A y x).card := palette ori c fail
    fun y hy e => e.resolve_left fun a => b _ ((lock _ hx _ w).2 _ (m hy) a) hy
  exact q.trans (card_le_card (filter_subset_filter _ m))

variable {T : Digraph (Fin k)} {J : Finset (Fin k)} {r l p : Fin k}

def Closed (T : Digraph (Fin k)) (r : Fin k) (J : Finset (Fin k)) : Prop :=
  r ∈ J ∧ ∀ x y, T.Adj x y → y ∈ J → x ∈ J

def Bud (T : Digraph (Fin k)) (J : Finset (Fin k)) (l p : Fin k) : Prop :=
  l ∈ J ∧ p ∈ J ∧ T.Adj p l ∧ ∀ z ∈ J, ¬ T.Adj l z

theorem getBud (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (many : 2 ≤ J.card) : ∃ l p, Bud T J l p := by
  obtain ⟨nr,unq⟩ := OutwardChain.parents tree root
  have tip : ∃ l ∈ J, ∀ z ∈ J, ¬ T.Adj l z := by
    by_contra! bad
    choose! f m e using bad
    have u : J.card ≤ (J.erase r).card := by
      apply card_le_card_of_injOn f
      · intro i hi
        refine mem_erase.mpr ⟨?_,m i hi⟩
        intro eq
        exact nr i (eq ▸ e i hi)
      intro i hi j hj eq
      exact unq _ _ _ (e i hi) (eq.symm ▸ e j hj)
    exact (card_erase_lt_of_mem cl.1).not_ge u
  obtain ⟨l,h,t⟩ := tip
  have ne : l ≠ r := by
    rintro rfl
    obtain ⟨q,hq,nq⟩ := exists_mem_ne many l
    have step : ∀ a, Relation.ReflTransGen T.Adj l a → a ∈ J → a = l := by
      intro a path
      induction path with
      | refl => exact fun _ => rfl
      | @tail b c _ e ih =>
        intro hc
        exact (t c hc ((ih (cl.2 _ _ e hc)) ▸ e)).elim
    exact nq (step _ (root q) hq)
  obtain ⟨p,_,e⟩ := (root l).cases_tail.resolve_left ne
  exact ⟨l,p,h,cl.2 _ _ e h,e,t⟩

theorem prune (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (b : Bud T J l p) : Closed T r (J.erase l) := by
  obtain ⟨_,_,e,t⟩ := b
  refine ⟨mem_erase.mpr ⟨?_,cl.1⟩,?_⟩
  · intro eq
    exact (OutwardChain.parents tree root).1 p (eq.symm ▸ e)
  intro x y edge hy
  have h := (mem_erase.mp hy).2
  exact mem_erase.mpr ⟨fun eq => t y h (eq ▸ edge),cl.2 x y edge h⟩

def Fits (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (S : Finset V) (f : Fin k → V) : Prop :=
  Set.MapsTo f J S ∧ Set.InjOn f J ∧
    ∀ i ∈ J, ∀ j ∈ J, T.Adj i j → A (f i) (f j)

def Copies (A : V → V → Prop) (T : Digraph (Fin k)) (U : Finset (Fin k))
    (S : Finset V) (p : Fin k) (x : V) (W : Finset V) : Prop :=
  ∃ f, Fits A T U S f ∧ f p = x ∧ W = U.image f

theorem pin (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (b : Bud T J l p) (no : ¬ ∃ f, Fits A T J S f) :
    Locked A (Copies A T (J.erase l) S p) S := by
  obtain ⟨_,hp,e,t⟩ := b
  have ne : p ≠ l := by rintro rfl;exact tree.1 _ _ e e
  have m := mem_erase.mpr ⟨ne,hp⟩
  rintro x _ W ⟨f,⟨fS,inj,arc⟩,rfl,rfl⟩
  refine ⟨mem_image_of_mem _ m,?_⟩
  intro y hy a
  by_contra fresh
  have diff (i) (hi : i ∈ J) (hl : i ≠ l) : f i ≠ y :=
    fun eq => fresh (mem_image.mpr ⟨i,mem_erase.mpr ⟨hl,hi⟩,eq⟩)
  apply no
  refine ⟨fun i => if i = l then y else f i,?_,?_,?_⟩
  · intro i hi
    dsimp only
    split
    · exact hy
    next n => exact fS (mem_erase.mpr ⟨n,hi⟩)
  · intro i hi j hj eq
    dsimp only at eq
    split_ifs at eq with il jl jl
    · exact il.trans jl.symm
    · exact (diff _ hj jl eq.symm).elim
    · exact (diff _ hi il eq).elim
    · exact inj (mem_erase.mpr ⟨il,hi⟩) (mem_erase.mpr ⟨jl,hj⟩) eq
  intro i hi j hj ij
  have ni : i ≠ l := fun eq => t _ hj (eq ▸ ij)
  dsimp only
  rw [if_neg ni]
  split
  next eq =>
    subst j
    rw [(OutwardChain.parents tree root).2 _ _ _ ij e]
    exact a
  next nj => exact arc _ (mem_erase.mpr ⟨ni,hi⟩) _ (mem_erase.mpr ⟨nj,hj⟩) ij

def Lower (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k)
    (J : Finset (Fin k)) (S : Finset V) : Prop :=
  ∀ I ⊂ J, Closed T r I → ∀ U ⊆ S, ¬ Paint A U (2*I.card-3) → ∃ f, Fits A T I U f

def Critical (A : V → V → Prop) (S : Finset V) (n : ℕ) : Prop :=
  ¬ Paint A S n ∧ ∀ x ∈ S, Paint A (S.erase x) n

theorem smallest (cl : Closed T r J) (bad : ¬ Paint A S (2*J.card-3))
    (no : ¬ ∃ f, Fits A T J S f) :
    ∃ I ⊆ J, ∃ U ⊆ S, Closed T r I ∧ Critical A U (2*I.card-3) ∧
      Lower A T r I U ∧ ¬ ∃ f, Fits A T I U f := by
  let fail (I : Finset (Fin k)) (U : Finset V) :=
    ¬ Paint A U (2*I.card-3) ∧ ¬ ∃ f, Fits A T I U f
  let M := J.powerset.filter fun I => Closed T r I ∧ ∃ U ⊆ S, fail I U
  obtain ⟨I,h,m⟩ := exists_min_image M Finset.card
    ⟨J,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl J),cl,S,Subset.refl S,bad,no⟩⟩
  obtain ⟨i,c,W,sw,w⟩ := mem_filter.mp h
  have sub := mem_powerset.mp i
  obtain ⟨U,u,d⟩ := exists_min_image (S.powerset.filter (fail I)) Finset.card
    ⟨W,mem_filter.mpr ⟨mem_powerset.mpr sw,w⟩⟩
  obtain ⟨u',b,n⟩ := mem_filter.mp u
  have su := mem_powerset.mp u'
  refine ⟨I,sub,U,su,c,⟨b,?_⟩,?_,n⟩
  · intro x hx
    by_contra noPaint
    apply (card_erase_lt_of_mem hx).not_ge (d _ _)
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x U).trans su),noPaint,?_⟩
    rintro ⟨f,fs,fi,fa⟩
    exact n ⟨f,fun _ h' => (mem_erase.mp (fs h')).2,fi,fa⟩
  intro L lt a B sb hB
  by_contra nB
  exact (card_lt_card lt).not_ge (m L (mem_filter.mpr
    ⟨mem_powerset.mpr (lt.1.trans sub),a,B,sb.trans su,hB,nB⟩))

theorem smallFits (ori : ∀ x y, A x y → ¬ A y x) (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (bad : ¬ Paint A S (2*J.card-3)) (sm : J.card ≤ 2) :
    ∃ f, Fits A T J S f := by
  have nr := (OutwardChain.parents tree root).1
  by_cases one : J.card ≤ 1
  · have nz : S.Nonempty := by
      by_contra h
      exact bad ⟨fun _ => 0,fun _ hx => (h ⟨_,hx⟩).elim,fun _ hx => (h ⟨_,hx⟩).elim⟩
    obtain ⟨v,hv⟩ := nz
    refine ⟨fun _ => v,fun _ _ => hv,fun _ h _ g _ => card_le_one.mp one _ h _ g,?_⟩
    intro i _ j hj e
    have eq := card_le_one.mp one _ hj _ cl.1
    exact (nr i (eq ▸ e)).elim
  obtain ⟨l,p,b⟩ := getBud tree root cl (by omega)
  have ar : ∃ x ∈ S, ∃ y ∈ S, A x y := by
    by_contra! h
    exact bad ⟨fun _ => 0,fun _ _ => by dsimp only;omega,fun _ i _ j e => (h _ i _ j e).elim⟩
  obtain ⟨x,hx,y,hy,e⟩ := ar
  have two : J.card = 2 := by omega
  have lt := card_erase_add_one b.1
  have sole : (J.erase l).card ≤ 1 := by omega
  have npl : p ≠ l := by
    intro eq
    exact b.2.2.2 _ b.1 (eq ▸ b.2.2.1)
  by_contra n
  have lock := pin tree root b n
  have fr : Copies A T (J.erase l) S p x {x} := by
    refine ⟨fun _ => x,⟨fun _ _ => hx,fun _ h _ g _ => card_le_one.mp sole _ h _ g,?_⟩,rfl,?_⟩
    · intro i hi j hj a
      have eq := card_le_one.mp sole _ hi _ hj
      subst j
      exact (tree.1 _ _ a a).elim
    ext z
    simp only [mem_singleton,mem_image]
    exact ⟨fun h => ⟨p,mem_erase.mpr ⟨npl,b.2.1⟩,h.symm⟩,fun ⟨_,_,h⟩ => h.symm⟩
  have eq : y = x := mem_singleton.mp ((lock x hx _ fr).2 y hy e)
  subst y
  exact ori _ _ e e

theorem avoidTwo (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (b : Bud T J l p) (many : 3 ≤ J.card)
    (big : ¬ Paint A S (2*J.card-3)) (lo : Lower A T r J S) :
    ¬ Block A (Copies A T (J.erase l) S p) S := by
  rintro ⟨C,_,col,hit⟩
  have low : ¬ Paint A (S \ C) (2*(J.erase l).card-3) := by
    intro h
    have := card_erase_add_one b.1
    have eq : 2+(2*(J.erase l).card-3) = 2*J.card-3 := by omega
    exact big (eq ▸ splitColors col h)
  obtain ⟨f,fs,fi,fa⟩ := lo _ (erase_ssubset b.1) (prune tree root cl b) _
    sdiff_subset low
  have ne : p ≠ l := fun eq => b.2.2.2 _ b.1 (eq ▸ b.2.2.1)
  have m := mem_erase.mpr ⟨ne,b.2.1⟩
  obtain ⟨y,hy,cy⟩ := hit (f p) (mem_sdiff.mp (fs m)).1 _
    ⟨f,⟨fun _ hi => (mem_sdiff.mp (fs hi)).1,fi,fa⟩,rfl,rfl⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact (mem_sdiff.mp (fs hi)).2 cy

/-- No requirement on exits to the rest of the host. -/
def Obstruction (A : V → V → Prop) (R : V → Finset V → Prop) (S K : Finset V) : Prop :=
  K ⊆ S ∧ K.Nonempty ∧ Tight A R K ∧ Locked A R K ∧ ¬ Cheap A K ∧
    ∀ x ∈ K, 2 ≤ (K.filter (A x)).card ∧ 2 ≤ (K.filter fun y => A y x).card

theorem witnesses (ori : ∀ x y, A x y → ¬ A y x)
    (stuck : ¬ Block A R S) (lock : Locked A R S) :
    ∃ K, Obstruction A R S K := by
  obtain ⟨K,s,h,t⟩ := minSupport stuck
  have l : Locked A R K := by
    intro x hx U hu
    have q := lock _ (s hx) _ hu
    exact ⟨q.1,fun y hy => q.2 y (s hy)⟩
  exact ⟨K,s,h,t,l,fun h' => t.1 (lockAbsorb l h'),fun _ hx => twoWays ori t l hx⟩

/-- Positions of p in copies of the same pruning. -/
noncomputable def active (R : V → Finset V → Prop) (S : Finset V) :=
  S.filter fun x => ∃ W, R x W

def Pressure (A : V → V → Prop) (R : V → Finset V → Prop) (S : Finset V)
    (n : ℕ) (isRoot : Prop) : Prop :=
  Locked A R (active R S) ∧ ∀ x ∈ active R S,
    (S.filter (A x)).card + 2 ≤ n ∧ (¬ isRoot → (S.filter (A x)).card + 3 ≤ n)

theorem ceilingOfPin (ori : ∀ x y, A x y → ¬ A y x)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v) (cl : Closed T r J)
    (b : Bud T J l p) (lock : Locked A (Copies A T (J.erase l) S p) S) :
    Pressure A (Copies A T (J.erase l) S p) S J.card (p = r) := by
  constructor
  · intro x hx W h
    have m := lock x (mem_filter.mp hx).1 W h
    exact ⟨m.1,fun _ hy => m.2 _ (mem_filter.mp hy).1⟩
  intro x hx
  obtain ⟨h, W, w⟩ := mem_filter.mp hx
  have m := lock x h W w
  have sub : S.filter (A x) ⊆ W.erase x := by
    intro y hy
    obtain ⟨s,e⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,m.2 _ s e⟩
  have c := card_erase_add_one m.1
  have a := card_erase_add_one b.1
  obtain ⟨f,⟨_,_,arc⟩,fx,rfl⟩ := w
  have le : ((J.erase l).image f).card ≤ (J.erase l).card := card_image_le
  constructor
  · have := card_le_card sub
    omega
  intro ne
  obtain ⟨q,_,e⟩ := (root p).cases_tail.resolve_left ne
  have qp := cl.2 _ _ e b.2.1
  have qu : q ∈ J.erase l := mem_erase.mpr
    ⟨fun eq => b.2.2.2 _ b.2.1 (eq ▸ e),qp⟩
  have pu : p ∈ J.erase l := mem_erase.mpr
    ⟨fun eq => b.2.2.2 _ b.1 (eq ▸ b.2.2.1),b.2.1⟩
  have eq : A (f q) x := fx ▸ arc q qu p pu e
  have extra : f q ∈ ((J.erase l).image f).erase x := by
    exact mem_erase.mpr ⟨fun z => by have z' : A x x := z ▸ eq;exact ori _ _ z' z',
      mem_image_of_mem _ qu⟩
  have lt := card_lt_card (show S.filter (A x) ⊂ ((J.erase l).image f).erase x from
    ⟨sub,fun r' => ori _ _ eq (mem_filter.mp (r' extra)).2⟩)
  omega

theorem sparsePoint (ori : ∀ x y, A x y → ¬ A y x) (ne : K.Nonempty) :
    ∃ x ∈ K, 2 * (K.filter (A x)).card < K.card := by
  by_contra! h
  have lo := card_nsmul_le_sum K (fun x => 2 * (K.filter (A x)).card) K.card h
  have hi (x) (hx : x ∈ K) : (K.filter ((fromRel A).Adj x)).card < K.card := by
    apply card_lt_card
    exact ⟨filter_subset _ _,fun t => (mem_filter.mp (t hx)).2.ne rfl⟩
  have up := sum_lt_sum_of_nonempty ne hi
  have a := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees A ori K
  change (∑ x ∈ K, (K.filter ((fromRel A).Adj x)).card) =
    2 * ∑ x ∈ K, (K.filter (A x)).card at a
  rw [← mul_sum] at lo
  simp only [smul_eq_mul,sum_const] at up lo
  omega

variable {E : Type} [Fintype E] {W : Finset V} {a : E → V} {P : Finset V}

theorem savedPair (ori : ∀ x y, A x y → ¬ A y x) (sub : K ⊆ W)
    (z : K.Nonempty) (pred : ∀ x ∈ K, ∃ v ∈ W, v ∉ K ∧ A v x) :
    ∃ x ∈ K, (W.filter (A x)).card + 2 + K.card/2 ≤ W.card := by
  obtain ⟨x,s,h⟩ := sparsePoint ori z
  obtain ⟨v,u,n,e⟩ := pred x s
  have cut : (W.filter (A x)) \ (K.filter (A x)) ⊆ (W \ K).erase v := by
    intro y hy
    obtain ⟨j,l⟩ := mem_sdiff.mp hy
    obtain ⟨w,f⟩ := mem_filter.mp j
    exact mem_erase.mpr ⟨fun eq => ori v x e (eq ▸ f),
      mem_sdiff.mpr ⟨w,fun k' => l (mem_filter.mpr ⟨k',f⟩)⟩⟩
  have c := card_le_card cut
  have b := card_erase_add_one (mem_sdiff.mpr ⟨u,n⟩)
  have d := card_sdiff_add_card_eq_card sub
  have j := card_sdiff_add_card_eq_card (filter_subset_filter (A x) sub)
  exact ⟨x,s,by omega⟩

/- Simultaneous Hall with a uniform degree discount for marked positions. -/
set_option maxHeartbeats 1400000 in
theorem halfHall (ori : ∀ x y, A x y → ¬ A y x)
    (inside : ∀ i, a i ∈ W) (sub : P ⊆ univ.image a)
    (pred : ∀ x ∈ P, ∃ v ∈ W, v ∉ P ∧ A v x)
    (special : P.Nonempty)
    (deg : ∀ i, W.card + Fintype.card E ≤ (S.filter (A (a i))).card + 2 + P.card/2 ∨
      Fintype.card E ≤ ((S \ W).filter (A (a i))).card) :
    ∀ Y : Finset E, Y.card ≤ (Y.biUnion fun i => (S \ W).filter (A (a i))).card := by
  intro Y
  let N := Y.biUnion fun i => (S \ W).filter (A (a i))
  let Q := P ∩ Y.image a
  have many : P.card + Y.card ≤ Q.card + Fintype.card E := by
    have small : P \ Q ⊆ (univ \ Y).image a := by
      intro x hx
      obtain ⟨m,n⟩ := mem_sdiff.mp hx
      obtain ⟨i,h,rfl⟩ := mem_image.mp (sub m)
      exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨h,fun t => n
        (mem_inter.mpr ⟨m,mem_image_of_mem _ t⟩)⟩,rfl⟩
    have a₁ := (card_le_card small).trans card_image_le
    have a₂ := card_sdiff_add_card_eq_card (show Q ⊆ P from inter_subset_left)
    have a₃ := card_sdiff_add_card_eq_card (subset_univ Y)
    rw [card_univ] at a₃
    omega
  by_cases fast : ∃ i ∈ Y, Fintype.card E ≤ ((S \ W).filter (A (a i))).card
  · obtain ⟨i,h,z⟩ := fast
    exact (card_le_univ Y).trans (z.trans (card_le_card
      (fun _ t => mem_biUnion.mpr ⟨i,h,t⟩)))
  have pay (i) (hi : i ∈ Y) :
      W.card + Fintype.card E ≤ (W.filter (A (a i))).card + N.card + 2 + P.card/2 := by
    have s : S.filter (A (a i)) ⊆ W.filter (A (a i)) ∪ N := by
      intro y hy
      obtain ⟨m,e⟩ := mem_filter.mp hy
      by_cases z : y ∈ W
      · exact mem_union_left _ (mem_filter.mpr ⟨z,e⟩)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i,hi,mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,z⟩,e⟩⟩)
    have := (card_le_card s).trans (card_union_le _ _)
    have := (deg i).resolve_right (fun e => fast ⟨i,hi,e⟩)
    omega
  change Y.card ≤ N.card
  by_cases q : Q.Nonempty
  · have v : Q ⊆ P := inter_subset_left
    have p : Q ⊆ W := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
      exact inside i
    have b (x) (hx : x ∈ Q) : ∃ y ∈ W, y ∉ Q ∧ A y x := by
      obtain ⟨y,h,n,e⟩ := pred x (v hx)
      exact ⟨y,h,fun g => n (v g),e⟩
    obtain ⟨x,hx,c⟩ := savedPair ori p q b
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    have := pay i hi
    have m := card_le_univ Y
    omega
  have pq : Q.card = 0 := Nat.eq_zero_of_not_pos (fun h => q (card_pos.mp h))
  have pp := card_pos.mpr special
  by_cases z : Y.Nonempty
  · obtain ⟨i,hi⟩ := z
    have h : (W.filter (A (a i))).card < W.card :=
      card_lt_card ⟨filter_subset _ _,fun t =>
        have e := (mem_filter.mp (t (inside i))).2
        ori _ _ e e⟩
    have := pay i hi
    omega
  exact (Nat.eq_zero_of_not_pos (fun h => z (card_pos.mp h))).le.trans (Nat.zero_le _)

variable {I M : Finset (Fin k)}
def Marks (T : Digraph (Fin k)) (J I M : Finset (Fin k)) : Prop :=
  I ⊂ J ∧ (∀ x y, x ∈ J → y ∈ J → T.Adj x y → x ∈ I) ∧
  M.Nonempty ∧ M ⊆ I ∧ ∀ m ∈ M, (∃ l ∈ J \ I, T.Adj m l) ∧
    ∃ q ∈ I, q ∉ M ∧ T.Adj q m

def Reserve (A : V → V → Prop) (S C : Finset V) (n t d : ℕ) : Prop :=
  Paint A C (2*d) ∧ ∀ x ∈ S \ C,
    n ≤ (S.filter (A x)).card + 2 + t/2 ∨ d ≤ ((S ∩ C).filter (A x)).card

set_option maxHeartbeats 1500000 in
theorem payMarked (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (ci : Closed T r I) (mark : Marks T J I M)
    (save : Reserve A S C J.card M.card (J \ I).card) {f : Fin k → V}
    (fit : Fits A T I (S \ C) f) : ∃ g, Fits A T J S g := by
  obtain ⟨incl,live,mn,ms,role⟩ := mark
  obtain ⟨toS,inj,arc⟩ := fit
  let L := J \ I
  let U := ↥L
  have parent (i : U) : ∃ p ∈ I, T.Adj p i.val := by
    have v := mem_sdiff.mp i.property
    have ne : i.val ≠ r := by
      intro eq
      exact v.2 (eq.symm ▸ ci.1)
    obtain ⟨p,_,e⟩ := (root i.val).cases_tail.resolve_left ne
    exact ⟨p,live _ _ (cl.2 _ _ e v.1) v.1 e,e⟩
  choose p pi pe using parent
  let a (i : U) := f (p i)
  let W := I.image f
  let P := M.image f
  have inside (i) : a i ∈ W := mem_image_of_mem _ (pi i)
  have sub : P ⊆ univ.image a := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := (role m hm).1
    let i : U := ⟨j,hj⟩
    have eq := (OutwardChain.parents tree root).2 _ _ _ (pe i) e
    exact mem_image.mpr ⟨i,mem_univ _,congrArg f eq⟩
  have pred (x) (hx : x ∈ P) : ∃ v ∈ W, v ∉ P ∧ A v x := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,n,e⟩ := (role m hm).2
    refine ⟨f q,mem_image_of_mem _ hq,?_,arc _ hq _ (ms hm) e⟩
    intro h
    obtain ⟨u,hu,eq⟩ := mem_image.mp h
    exact n ((inj (ms hu) hq eq) ▸ hu)
  have sizeW : W.card = I.card := card_image_iff.mpr inj
  have sizeP : P.card = M.card := card_image_iff.mpr (fun _ h _ g => inj (ms h) (ms g))
  have sizeL : Fintype.card U = (J \ I).card := Fintype.card_coe L
  have total : W.card + Fintype.card U = J.card := by
    rw [sizeW,sizeL,add_comm]
    exact card_sdiff_add_card_eq_card incl.1
  have price (i : U) : W.card + Fintype.card U ≤ (S.filter (A (a i))).card + 2 + P.card/2 ∨
      Fintype.card U ≤ ((S \ W).filter (A (a i))).card := by
    rw [total,sizeL,sizeP]
    rcases save.2 _ (toS (pi i)) with h|h
    · exact .inl h
    right
    apply h.trans
    apply card_le_card (filter_subset_filter _ _)
    intro y hy
    obtain ⟨sy,cy⟩ := mem_inter.mp hy
    refine mem_sdiff.mpr ⟨sy,?_⟩
    intro z
    obtain ⟨u,hu,rfl⟩ := mem_image.mp z
    exact (mem_sdiff.mp (toS hu)).2 cy
  obtain ⟨g,gi,ga⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp
    (halfHall ori inside sub pred (mn.image _) price)
  have apart (i : U) (j) (hj : j ∈ I) : g i ≠ f j := by
    intro eq
    exact (mem_sdiff.mp (mem_filter.mp (ga i)).1).2 (mem_image.mpr ⟨j,hj,eq.symm⟩)
  let h (i : Fin k) := if hi : i ∈ L then g ⟨i,hi⟩ else f i
  have alt (i) (hi : i ∈ J) (n : i ∉ L) : i ∈ I := by
    by_contra a'
    exact n (mem_sdiff.mpr ⟨hi,a'⟩)
  refine ⟨h,?_,?_,?_⟩
  · intro i hi
    unfold h
    split
    next m => exact (mem_sdiff.mp (mem_filter.mp (ga ⟨i,m⟩)).1).1
    next n => exact (mem_sdiff.mp (toS (alt i hi n))).1
  · intro i hi j hj eq
    unfold h at eq
    split_ifs at eq with t u u
    · exact congrArg Subtype.val (gi eq)
    · exact (apart _ j (alt _ hj u) eq).elim
    · exact (apart _ i (alt _ hi t) eq.symm).elim
    exact inj (alt _ hi t) (alt _ hj u) eq
  intro i hi j hj e
  have mi := live _ _ hi hj e
  have ni : i ∉ L := fun z => (mem_sdiff.mp z).2 mi
  unfold h
  rw [dif_neg ni]
  split
  next m =>
    let u : U := ⟨j,m⟩
    have eq := (OutwardChain.parents tree root).2 _ _ _ e (pe u)
    rw [eq]
    exact (mem_filter.mp (ga u)).2
  next n => exact arc _ mi _ (alt _ hj n) e

def Barrier (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k)
    (J : Finset (Fin k)) (S : Finset V) : Prop :=
  ∀ I M, Closed T r I → Marks T J I M → ∀ C ⊆ S,
    ¬ Reserve A S C J.card M.card (J \ I).card

theorem avoidReserve (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (big : ¬ Paint A S (2*J.card-3))
    (lo : Lower A T r J S) (no : ¬ ∃ f, Fits A T J S f) : Barrier A T r J S := by
  intro I M ci mark C _ save
  have cardI : 2 ≤ I.card := by
    obtain ⟨m,hm⟩ := mark.2.2.1
    obtain ⟨q,hq,u,_⟩ := (mark.2.2.2.2 _ hm).2
    exact one_lt_card.mpr ⟨q,hq,m,mark.2.2.2.1 hm,fun e => u (e.symm ▸ hm)⟩
  have low : ¬ Paint A (S \ C) (2*I.card-3) := by
    intro p
    have := card_sdiff_add_card_eq_card mark.1.1
    have eq : 2*(J \ I).card + (2*I.card-3) = 2*J.card-3 := by omega
    exact big (eq ▸ splitColors save.1 p)
  obtain ⟨f,hf⟩ := lo _ mark.1 ci _ sdiff_subset low
  exact no (payMarked ori tree root cl ci mark save hf)

noncomputable def lowSet (A : V → V → Prop) (S : Finset V) (n t : ℕ) :=
  S.filter fun x => (S.filter (A x)).card + 2 + t/2 < n

theorem lowColors (b : Barrier A T r J S) (ci : Closed T r I) (mark : Marks T J I M) :
    ¬ Paint A (lowSet A S J.card M.card) (2*(J \ I).card) := by
  intro c
  apply b I M ci mark (lowSet A S J.card M.card) (filter_subset _ _) 
  refine ⟨c,?_⟩
  intro x hx
  obtain ⟨h,n⟩ := mem_sdiff.mp hx
  exact Or.inl (le_of_not_gt fun e => n (mem_filter.mpr ⟨h,e⟩))

/- No full-copy failure is assumed in this predicate. -/
def Residue (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k)
    (J : Finset (Fin k)) (S : Finset V) : Prop :=
  Closed T r J ∧ 3 ≤ J.card ∧ Critical A S (2*J.card-3) ∧ Lower A T r J S ∧ Barrier A T r J S ∧
    ∀ l p, Bud T J l p → Pressure A (Copies A T (J.erase l) S p) S J.card (p = r) ∧
      ∃ K, Obstruction A (Copies A T (J.erase l) S p) S K

theorem extract (ori : ∀ x y, A x y → ¬ A y x) (tree : IsOrientedTree T)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v) (cl : Closed T r J)
    (big : ¬ Paint A S (2*J.card-3)) (no : ¬ ∃ f, Fits A T J S f) :
    ∃ I ⊆ J, ∃ U ⊆ S, Residue A T r I U := by
  obtain ⟨I,u,U,v,c,q,h,n⟩ := smallest cl big no
  have many : 3 ≤ I.card := by
    by_contra! z
    exact n (smallFits ori tree root c q.1 (by omega))
  refine ⟨I,u,U,v,c,many,q,h,avoidReserve ori tree root c q.1 h n,?_⟩
  intro l p b
  refine ⟨ceilingOfPin ori root c b (pin tree root b n),?_⟩
  exact witnesses ori (avoidTwo tree root c b many q.1 h) (pin tree root b n)

theorem kernelOfOrder {w : V → ℕ} (order : ∀ i ∈ K, ∀ j ∈ K, A i j → w i < w j) :
    ∃ C ⊆ K, Paint A C 1 ∧ Absorbs A K C := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases h : K.Nonempty
    · obtain ⟨x,hx,m⟩ := exists_max_image K w h
      let B := K.filter fun y => y ≠ x ∧ ¬ A y x
      have u : B ⊂ K := ⟨filter_subset _ _,fun hh => (mem_filter.mp (hh hx)).2.1 rfl⟩
      obtain ⟨C,s,⟨g,b,c⟩,d⟩ := ih B u (fun i hi j hj => order i (u.1 hi) j (u.1 hj))
      have l := s.trans u.1
      refine ⟨insert x C,insert_subset hx l,⟨fun _ => 0,by simp,?_⟩,?_⟩
      · intro i hi j hj e
        rcases mem_insert.mp hi with eq|a
        · subst i
          have z := insert_subset hx l hj
          exact ((m j z).not_gt (order x hx j z e)).elim
        rcases mem_insert.mp hj with eq|f
        · subst j
          exact ((mem_filter.mp (s a)).2.2 e).elim
        have ne := c i a j f e
        have := b i a
        have := b j f
        omega
      intro i hi n
      by_cases e : A i x
      · exact ⟨x,mem_insert_self _ _,e⟩
      have z : i ≠ x := fun eq => n (mem_insert.mpr (.inl eq))
      obtain ⟨j,hj,a⟩ := d i (mem_filter.mpr ⟨hi,z,e⟩) (fun q => n (mem_insert_of_mem q))
      exact ⟨j,mem_insert_of_mem hj,a⟩
    exact ⟨∅,empty_subset _,⟨fun _ => 0,by simp,by simp⟩,fun _ a => (h ⟨_,a⟩).elim⟩

def TwoOrders (A : V → V → Prop) (S : Finset V) : Prop :=
  ∃ (b : V → Bool) (w : V → ℕ), ∀ x ∈ S, ∀ y ∈ S, A x y → b x = b y → w x < w y

theorem ordersCheap (ord : TwoOrders A S) (s : K ⊆ S) : Cheap A K := by
  obtain ⟨b,w,o⟩ := ord
  have h (a : Bool) : ∃ C ⊆ K.filter (fun x => b x = a),
      Paint A C 1 ∧ Absorbs A (K.filter fun x => b x = a) C := by
    apply kernelOfOrder (w := w)
    intro i hi j hj e
    obtain ⟨u,t⟩ := mem_filter.mp hi
    obtain ⟨v,r⟩ := mem_filter.mp hj
    exact o _ (s u) _ (s v) e (t.trans r.symm)
  obtain ⟨C,c,m,d⟩ := h true
  obtain ⟨D,f,n,u⟩ := h false
  refine ⟨C ∪ D,union_subset (c.trans (filter_subset _ _)) (f.trans (filter_subset _ _)),?_,?_⟩
  · have y : (C ∪ D) \ C ⊆ D := by
      intro z hz
      exact (mem_union.mp (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2
    obtain ⟨g,a,t⟩ := n
    exact splitColors (b := 1) m
      ⟨g,fun i hi => a i (y hi),fun i hi j hj => t i (y hi) j (y hj)⟩
  intro i hi ne
  cases eq : b i with
  | true =>
    obtain ⟨j,hj,e⟩ := d i (mem_filter.mpr ⟨hi,eq⟩) fun z => ne (mem_union_left _ z)
    exact ⟨j,mem_union_left _ hj,e⟩
  | false =>
    obtain ⟨j,hj,e⟩ := u i (mem_filter.mpr ⟨hi,eq⟩) fun z => ne (mem_union_right _ z)
    exact ⟨j,mem_union_right _ hj,e⟩

theorem noResidueOfCheap (tree : IsOrientedTree T)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (d : ∀ K ⊆ S, Cheap A K) : ¬ Residue A T r J S := by
  rintro ⟨c,h,_,_,_,u⟩
  obtain ⟨l,p,b⟩ := getBud tree root c (by omega)
  obtain ⟨K,s,_,_,_,n,_⟩ := (u l p b).2
  exact n (d K s)

theorem wholeFits [Fintype V] {f : Fin k → V} (fit : Fits A T univ univ f) :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  obtain ⟨_,inj,arc⟩ := fit
  have i : Function.Injective f := fun _ _ h => inj (mem_univ _) (mem_univ _) h
  refine ⟨f,i.injOn,fun a b e _ => arc a (mem_univ _) b (mem_univ _) e,?_⟩
  intro D
  apply card_le_card_of_injOn (fun j => f j.val) _
    (show Function.Injective (fun j : ↥((OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.internal T)ᶜ : Finset (Fin k)) => f j.val)
      from fun _ _ h => Subtype.ext (i h)).injOn
  intro j hj
  refine mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,?_,
    fun a e => arc a (mem_univ _) _ (mem_univ _) e⟩⟩
  intro h
  obtain ⟨a,ha,eq⟩ := mem_image.mp h
  exact (mem_compl.mp j.property) ((i eq) ▸ ha)

theorem asColor [Fintype V] {n : ℕ} (h : Paint A univ n) :
    (fromRel A).chromaticNumber ≤ (n : ℕ∞) := by
  obtain ⟨f,b,d⟩ := h
  apply chromaticNumber_le_iff_colorable.mpr
  refine ⟨Coloring.mk (fun i => (⟨f i,b _ (mem_univ _)⟩ : Fin n)) ?_⟩
  intro x y e eq
  have a : f x = f y := congrArg Fin.val eq
  rcases ((fromRel_adj _ _ _).mp e).2 with g|g
  · exact d x (mem_univ _) y (mem_univ _) g a
  exact d y (mem_univ _) x (mem_univ _) g a.symm

theorem colorByExclusion [Fintype V] (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (exclude : ∀ I U, ¬ Residue A T r I U) (fail : ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) :
    (fromRel A).chromaticNumber ≤ ((2*k-3 : ℕ) : ℕ∞) := by
  apply asColor
  by_contra big
  have m : ¬ Paint A univ (2*(univ : Finset (Fin k)).card-3) := by simpa using big
  have cl : Closed T r univ := ⟨mem_univ _,fun _ _ _ _ => mem_univ _⟩
  obtain ⟨I,_,U,_,q⟩ := extract ori tree root cl m
    (fun ⟨_,f⟩ => fail (wholeFits f))
  exact exclude I U q

theorem colorByAbsorption [Fintype V] (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (absorb : ∀ K, Cheap A K) (fail : ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) :
    (fromRel A).chromaticNumber ≤ ((2*k-3 : ℕ) : ℕ∞) :=
  colorByExclusion ori tree root (fun _ _ => noResidueOfCheap tree root
    (fun K _ => absorb K)) fail

theorem colorTwoOrders [Fintype V] (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (ord : TwoOrders A univ) (fail : ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) :
    (fromRel A).chromaticNumber ≤ ((2*k-3 : ℕ) : ℕ∞) :=
  colorByAbsorption ori tree root (fun K => ordersCheap ord (subset_univ K)) fail

theorem expandTwoOrders [Fintype V] (hk : 2 ≤ k) (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (ord : TwoOrders A univ) : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T := by
  by_contra fail
  have := ENat.natCast_le_natCast.mp (chi.trans (colorTwoOrders ori tree root ord fail))
  omega

def Exclusion : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (A : V → V → Prop),
    (∀ x y, A x y → ¬ A y x) → ∀ T : Digraph (Fin k), IsOrientedTree T →
    ∀ r, (∀ v, Relation.ReflTransGen T.Adj r v) →
    ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.ThreeSpine T → ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared A T → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch T → ∀ J S, ¬ Residue A T r J S

theorem reduceH2 (suff : Exclusion) : H2 := by
  intro n hn W i A ori chi T tree reach s p b
  obtain ⟨r,root⟩ := reach
  by_contra fail
  have a := colorByExclusion ori tree root (suff n hn W A ori T tree r root s p b) fail
  have := ENat.natCast_le_natCast.mp (chi.trans a)
  omega

theorem incoming {n : ℕ} (ori : ∀ x y, A x y → ¬ A y x)
    (crit : Critical A S (2*n-3)) {x : V} (h : x ∈ S) (w : x ∈ W)
    (size : W.card < n) (lock : ∀ y ∈ S, A x y → y ∈ W) :
    n - 1 ≤ ((S \ W).filter fun y => A y x).card := by
  have no : ¬ Paint A (insert x (S.erase x)) (2*n-3) := by
    rw [insert_erase h]
    exact crit.1
  have b := palette (P := fun y => A x y ∨ A y x) ori (crit.2 _ h) no (fun _ _ e => e)
  have cover : (S.erase x).filter (fun y => A x y ∨ A y x) ⊆
      W.erase x ∪ (S \ W).filter fun y => A y x := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    by_cases i : y ∈ W
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,i⟩)
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨m,i⟩,e.resolve_left (fun a => i (lock _ m a))⟩)
  have := (b.trans (card_le_card cover)).trans (card_union_le _ _)
  have := card_erase_add_one w
  omega

theorem rigidArc (ori : ∀ x y, A x y → ¬ A y x) (obs : Obstruction A R S K) :
    ∀ x ∈ K, ∃ W, R x W ∧ (∀ z ∈ K, R z W → z = x) ∧
      ∃ y ∈ K, ∃ z ∈ K, y ≠ z ∧ A x y ∧ A x z ∧
        ∀ U, R x U → y ∈ U ∧ z ∈ U := by
  intro x hx
  obtain ⟨C,_,_,hit,W,w,n⟩ := privateCopy obs.2.2.1 hx
  have lock := obs.2.2.2.1
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (twoWays ori obs.2.2.1 lock hx).1
  obtain ⟨m,a⟩ := mem_filter.mp hy
  obtain ⟨u,b⟩ := mem_filter.mp hz
  refine ⟨W,w,?_,y,m,z,u,ne,a,b,fun U r' =>
    ⟨(lock x hx U r').2 y m a,(lock x hx U r').2 z u b⟩⟩
  intro i hi q
  by_contra neg
  obtain ⟨j,hj,c⟩ := hit _ (mem_erase.mpr ⟨neg,hi⟩) W q
  exact n j hj c

theorem activeMem {x : V} (hx : x ∈ S) (w : R x W) : x ∈ active R S :=
  mem_filter.mpr ⟨hx,W,w⟩

theorem colorByRoleExchange [Fintype V] (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (escape : ∀ I U, Residue A T r I U →
      ∃ l p, Bud T I l p ∧ ∃ x ∈ U, ∃ y ∈ U, A x y ∧
        (∃ W, Copies A T (I.erase l) U p x W ∧ y ∉ W) ∧
        ∃ Z, Copies A T (I.erase l) U p y Z)
    (fail : ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) :
    (fromRel A).chromaticNumber ≤ ((2*k-3 : ℕ) : ℕ∞) := by
  apply colorByExclusion ori tree root _ fail
  intro I U h
  obtain ⟨i,j,b,x,hx,y,hy,a,⟨W,w,n⟩,Z,z⟩ := escape I U h
  have l := (h.2.2.2.2.2 i j b).1.1
  exact n ((l x (activeMem hx w) W w).2 y (activeMem hy z) a)

/-- A change of label may rearrange any number of roles, using at most
    one new point of the ground set. -/
noncomputable def switches (R : V → Finset V → Prop) (S K : Finset V)
    (x : V) (W : Finset V) : Finset V :=
  S.filter fun z => ∃ y ∈ K.erase x, ∃ Z, R y Z ∧ Z ⊆ insert z W

theorem switchColors (tight : Tight A R K) {x : V} (hx : x ∈ K) (S : Finset V) :
    ∃ W, R x W ∧ switches R S K x W ⊆ K \ W ∧ Paint A (switches R S K x W) 2 := by
  obtain ⟨C,c,⟨f,b,p⟩,hit,W,w,n⟩ := privateCopy tight hx
  have sub : switches R S K x W ⊆ C := by
    intro z hz
    obtain ⟨_,y,m,Z,r',u⟩ := mem_filter.mp hz
    obtain ⟨a,ha,hc⟩ := hit y m Z r'
    have eq := (mem_insert.mp (u ha)).resolve_right (fun h => n _ h hc)
    exact eq ▸ hc
  refine ⟨W,w,?_,f,fun _ h => b _ (sub h),fun _ i _ j => p _ (sub i) _ (sub j)⟩
  intro z hz
  exact mem_sdiff.mpr ⟨(mem_erase.mp (c (sub hz))).2,fun h => n z h (sub hz)⟩

/-- The label set need not be minimal to apply this sufficient condition. -/
def Moves (A : V → V → Prop) (R : V → Finset V → Prop) (S K : Finset V) : Prop :=
  ∃ x ∈ K, ∀ W, R x W → ¬ (switches R S K x W ⊆ K \ W ∧
    Paint A (switches R S K x W) 2)

theorem excludeByMoves (ori : ∀ x y, A x y → ¬ A y x)
    (stuck : ¬ Block A R S) (lock : Locked A R S) :
    ∃ K ⊆ S, K.Nonempty ∧ ¬ Cheap A K ∧
      (∀ x ∈ K, 2 ≤ (K.filter (A x)).card ∧ 2 ≤ (K.filter fun y => A y x).card) ∧
      ¬ Moves A R S K := by
  obtain ⟨K,u,ne,t,_,n,h⟩ := witnesses ori stuck lock
  refine ⟨K,u,ne,n,h,?_⟩
  rintro ⟨x,hx,m⟩
  obtain ⟨W,w,sub,c⟩ := switchColors t hx S
  exact m W w ⟨sub,c⟩

/-- Only the points which cannot play p remain to be tested. -/
def External (A : V → V → Prop) (R : V → Finset V → Prop) (S : Finset V) : Prop :=
  ∃ x ∈ S, ∃ W, R x W ∧ ∃ y ∈ S \ active R S, y ∉ W ∧ A x y

theorem outsideIff (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (h : Residue A T r J S) (b : Bud T J l p) :
    (∃ f, Fits A T J S f) ↔ External A (Copies A T (J.erase l) S p) S := by
  constructor
  · rintro ⟨f,toS,inj,arc⟩
    have sub := erase_subset l J
    have pm : p ∈ J.erase l :=
      mem_erase.mpr ⟨fun e => b.2.2.2 _ b.1 (e ▸ b.2.2.1),b.2.1⟩
    have c : Copies A T (J.erase l) S p (f p) ((J.erase l).image f) :=
      ⟨f,⟨fun _ m => toS (sub m),fun _ i _ j => inj (sub i) (sub j),
       fun _ i _ j => arc _ (sub i) _ (sub j)⟩,rfl,rfl⟩
    have n : f l ∉ (J.erase l).image f := by
      intro z
      obtain ⟨i,u,t⟩ := mem_image.mp z
      exact (mem_erase.mp u).1 (inj (sub u) b.1 t)
    have a := arc p b.2.1 l b.1 b.2.2.1
    refine ⟨f p,toS b.2.1,_,c,f l,mem_sdiff.mpr ⟨toS b.1,?_⟩,n,a⟩
    intro e
    have lock := (h.2.2.2.2.2 _ _ b).1.1
    exact n ((lock _ (activeMem (toS (sub pm)) c) _ c).2 _ e a)
  rintro ⟨x,hx,W,w,y,hy,n,e⟩
  by_contra no
  exact n ((pin tree root b no x hx W w).2 y (mem_sdiff.mp hy).1 e)

def OutsideStep (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k) : Prop :=
  ∀ J S, Residue A T r J S → ∃ l p, Bud T J l p ∧
    External A (Copies A T (J.erase l) S p) S

/-- Reduction to the part of the host not represented by the pruned label. -/
theorem colorOutside [Fintype V] (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (step : OutsideStep A T r)
    (fail : ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) :
    (fromRel A).chromaticNumber ≤ ((2*k-3 : ℕ) : ℕ∞) := by
  apply asColor
  by_contra big
  have m : ¬ Paint A univ (2*(univ : Finset (Fin k)).card-3) := by simpa using big
  have cl : Closed T r univ := ⟨mem_univ _,fun _ _ _ _ => mem_univ _⟩
  obtain ⟨I,_,U,_,c,q,h,n⟩ := smallest cl m (fun ⟨_,f⟩ => fail (wholeFits f))
  have many : 3 ≤ I.card := by
    by_contra! z
    exact n (smallFits ori tree root c q.1 (by omega))
  have res : Residue A T r I U := by
    refine ⟨c,many,q,h,avoidReserve ori tree root c q.1 h n,?_⟩
    intro l p b
    have lck := pin tree root b n
    exact ⟨ceilingOfPin ori root c b lck,witnesses ori
      (avoidTwo tree root c b many q.1 h) lck⟩
  obtain ⟨l,p,b,y⟩ := step I U res
  exact n ((outsideIff tree root res b).mpr y)

theorem h2Outside (step : ∀ (n : ℕ), 2 ≤ n → ∀ (W : Type) [Fintype W] (D : W → W → Prop),
    (∀ x y, D x y → ¬ D y x) → ((2*n-2 : ℕ) : ℕ∞) ≤ (fromRel D).chromaticNumber →
    ∀ F : Digraph (Fin n), IsOrientedTree F → ∀ r, (∀ v, Relation.ReflTransGen F.Adj r v) →
    ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.ThreeSpine F → ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared D F → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch F → OutsideStep D F r) : H2 := by
  intro n hn W i D ori chi F tree reach s p b
  obtain ⟨r,root⟩ := reach
  by_contra fail
  have a := colorOutside ori tree root (step n hn W D ori chi F tree r root s p b) fail
  have := ENat.natCast_le_natCast.mp (chi.trans a)
  omega

end HallColor
/- Burr, Hall and coloring. Strengthening for the inactive vertices.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. -/
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open private OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees from
  OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
namespace HallColor
open scoped Classical
variable {V : Type} {A : V → V → Prop} {k : ℕ} {S B U : Finset V}
  {T : Digraph (Fin k)} {J I M : Finset (Fin k)} {r l p : Fin k}

theorem regularPart (ori : ∀ x y, A x y → ¬ A y x) {d : ℕ}
    (cap : ∀ x ∈ B, (B.filter (A x)).card ≤ d) (big : ¬ Paint A B (2*d)) :
    ∃ U ⊆ B, U.Nonempty ∧ ∀ x ∈ U, (U.filter (A x)).card = d := by
  obtain ⟨U,h,m⟩ := exists_min_image
    (B.powerset.filter fun H => ¬ Paint A H (2*d)) Finset.card
    ⟨B,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),big⟩⟩
  obtain ⟨z,n⟩ := mem_filter.mp h
  have sub := mem_powerset.mp z
  have ne : U.Nonempty := by
    by_contra h'
    exact n ⟨fun _ => 0,fun _ hi => (h' ⟨_,hi⟩).elim,fun _ hi => (h' ⟨_,hi⟩).elim⟩
  have deg (x) (hx : x ∈ U) : 2*d ≤ (U.filter ((fromRel A).Adj x)).card := by
    have c : Paint A (U.erase x) (2*d) := by
      by_contra bad
      exact (card_erase_lt_of_mem hx).not_ge (m _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),bad⟩))
    have no : ¬ Paint A (insert x (U.erase x)) (2*d) := by rwa [insert_erase hx]
    have q := palette (P := (fromRel A).Adj x) ori c no
      (fun _ hy e => (fromRel_adj _ _ _).mpr ⟨(mem_erase.mp hy).1.symm,e⟩)
    exact q.trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))
  have bound (x) (hx : x ∈ U) : (U.filter (A x)).card ≤ d :=
    (card_le_card (filter_subset_filter _ sub)).trans (cap _ (sub hx))
  refine ⟨U,sub,ne,?_⟩
  intro x hx
  apply le_antisymm (bound x hx)
  by_contra! lt
  have hi := sum_lt_sum (s := U) bound ⟨x,hx,lt⟩
  have lo := card_nsmul_le_sum U (fun v => (U.filter ((fromRel A).Adj v)).card) _ deg
  have a := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees A ori U
  change (∑ x ∈ U, (U.filter ((fromRel A).Adj x)).card) =
    2 * ∑ x ∈ U, (U.filter (A x)).card at a
  simp only [sum_const,smul_eq_mul] at hi lo
  rw [a,mul_left_comm] at lo
  omega

theorem greedyClosed (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (ne : U.Nonempty) (cl : Closed T r I)
    (deg : ∀ x ∈ U, I.card ≤ (U.filter (A x)).card + 1) :
    ∃ f, Fits A T I U f := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases big : 2 ≤ I.card
    · obtain ⟨l,p,b⟩ := getBud tree root cl big
      have ss := erase_ssubset b.1
      obtain ⟨f,toU,i,a⟩ := ih _ ss (prune tree root cl b)
        (fun _ h => (card_lt_card ss).le.trans (deg _ h))
      have pm : p ∈ I.erase l :=
        mem_erase.mpr ⟨fun e => b.2.2.2 _ b.1 (e ▸ b.2.2.1),b.2.1⟩
      have c : Copies A T (I.erase l) U p (f p) ((I.erase l).image f) :=
        ⟨f,⟨toU,i,a⟩,rfl,rfl⟩
      by_contra fail
      have lim := ceilingOfPin ori root cl b (pin tree root b fail)
      have := (lim.2 _ (activeMem (toU pm) c)).1
      have := deg _ (toU pm)
      omega
    obtain ⟨x,hx⟩ := ne
    have small := card_le_one.mp (show I.card ≤ 1 by omega)
    refine ⟨fun _ => x,fun _ _ => hx,fun _ h _ g _ => small _ h _ g,?_⟩
    intro i hi j hj a
    have e := small _ hi _ hj
    subst j
    exact (tree.1 _ _ a a).elim

theorem markedCore (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (ci : Closed T r I) (m : Marks T J I M)
    (ne : U.Nonempty) (deg : ∀ x ∈ U,
      J.card ≤ (U.filter (A x)).card + 2 + M.card/2) : ∃ f, Fits A T J U f := by
  have mt : M.card ≤ (J \ I).card := by
    have leaf (x : Fin k) (hx : x ∈ M) : ∃ z ∈ J \ I, T.Adj x z := (m.2.2.2.2 _ hx).1
    choose! g s e using leaf
    refine card_le_card_of_injOn g (fun _ hi => s _ hi) ?_
    intro i hi j hj eq
    exact (OutwardChain.parents tree root).2 _ _ _ (e i hi) (eq.symm ▸ e j hj)
  have n := card_pos.mpr m.2.2.1
  have total := card_sdiff_add_card_eq_card m.1.1
  obtain ⟨f,h⟩ := greedyClosed ori tree root ne ci (fun x hx => by have := deg _ hx;omega)
  have a : Reserve A U ∅ J.card M.card (J \ I).card :=
    ⟨⟨fun _ => 0,by simp,by simp⟩,fun x hx => .inl (deg _ (mem_sdiff.mp hx).1)⟩
  exact payMarked ori tree root cl ci m a (f := f) (by simpa using h)

theorem shadeLow (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (ci : Closed T r I) (m : Marks T J I M)
    (no : ¬ ∃ f, Fits A T J S f) (sub : B ⊆ S) {d : ℕ}
    (pay : J.card ≤ d+2+M.card/2) (cap : ∀ x ∈ B, (B.filter (A x)).card ≤ d) :
    Paint A B (2*d) := by
  by_contra bad
  obtain ⟨U,s,h,q⟩ := regularPart ori cap bad
  obtain ⟨f,v,i,a⟩ := markedCore ori tree root cl ci m h
    (fun x hx => by rw [q _ hx];exact pay)
  exact no ⟨f,fun _ j => sub (s (v j)),i,a⟩

theorem fourInactive (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (h : Residue A T r J S) (b : Bud T J l p) (nr : p ≠ r)
    (ci : Closed T r I) (m : Marks T J I M) (pair : 2 ≤ M.card)
    (small : Paint A (S \ active (Copies A T (J.erase l) S p) S) 3) :
    External A (Copies A T (J.erase l) S p) S := by
  apply (outsideIff tree root h b).mp
  by_contra no
  have many := h.2.1
  have q := (h.2.2.2.2.2 l p b).1
  have sub : active (Copies A T (J.erase l) S p) S ⊆ S := filter_subset _ _
  have up := shadeLow ori tree root h.1 ci m no sub (d := J.card-3) (by omega)
    (fun x hx => (card_le_card (filter_subset_filter (A x) sub)).trans
      (by have := (q.2 x hx).2 nr;omega))
  have eq : 2*(J.card-3)+3 = 2*J.card-3 := by omega
  exact h.2.2.1.1 (eq ▸ splitColors up small)

theorem fourSupport {K : Finset V} {R : V → Finset V → Prop}
    (obs : Obstruction A R S K) : ¬ Paint A K 3 := by
  rintro ⟨c,b,e⟩
  let C := K.filter fun x => c x < 2
  apply obs.2.2.2.2.1
  refine ⟨C,filter_subset _ _,⟨c,fun _ h => (mem_filter.mp h).2,
    fun _ i _ j => e _ (mem_filter.mp i).1 _ (mem_filter.mp j).1⟩,?_⟩
  intro x hx n
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (K.filter (A x)).card from
    lt_of_lt_of_le (by decide : 0 < 2) (obs.2.2.2.2.2 _ hx).1)
  obtain ⟨m,a⟩ := mem_filter.mp hy
  have lt : ¬ c x < 2 := fun h => n (mem_filter.mpr ⟨hx,h⟩)
  have := e x hx y m a
  have := b x hx
  have := b y m
  exact ⟨y,mem_filter.mpr ⟨m,by omega⟩,a⟩

theorem fourActive (h : Residue A T r J S) (b : Bud T J l p) :
    ¬ Paint A (active (Copies A T (J.erase l) S p) S) 3 := by
  obtain ⟨K,o⟩ := (h.2.2.2.2.2 _ _ b).2
  have sub : K ⊆ active (Copies A T (J.erase l) S p) S := by
    intro x hx
    obtain ⟨_,_,_,_,_,w,_⟩ := privateCopy o.2.2.1 hx
    exact activeMem (o.1 hx) w
  rintro ⟨f,m,a⟩
  exact fourSupport o ⟨f,fun _ g => m _ (sub g),
    fun _ i _ j => a _ (sub i) _ (sub j)⟩

def Wide (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k)
    (J : Finset (Fin k)) (S : Finset V) : Prop :=
  Residue A T r J S ∧
    (∀ l p, Bud T J l p → ¬ Paint A (active (Copies A T (J.erase l) S p) S) 3) ∧
    (∀ l p, Bud T J l p → p ≠ r →
      ∀ I M, Closed T r I → Marks T J I M → 2 ≤ M.card →
        ¬ Paint A (S \ active (Copies A T (J.erase l) S p) S) 3)

theorem outsideOfWide (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (goal : ∀ J S, Wide A T r J S → ∃ l p, Bud T J l p ∧
      External A (Copies A T (J.erase l) S p) S) : OutsideStep A T r := by
  intro J S h
  by_cases done : ∃ l p, Bud T J l p ∧ External A (Copies A T (J.erase l) S p) S
  · exact done
  apply goal J S
  refine ⟨h,fun _ _ b => fourActive h b,?_⟩
  intro l p b nr I M ci m pair c
  exact done ⟨l,p,b,fourInactive ori tree root h b nr ci m pair c⟩

end HallColor

/- HC02. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. -/
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K W : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D F J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V}
section Cut
variable {ι : Type} [Fintype ι] {g : ι → V} {L : ι → Finset V} {u : ι}

def Room (M : ι → Finset V) : Prop := ∀ Q : Finset ι, Q.card ≤ (Q.biUnion M).card

omit [Fintype ι] in
theorem cutAt (inj : Function.Injective g) (own : ∀ i, g i ∈ L i) :
    ¬ Room (fun i => (L i).erase (g u)) ↔
      ∃ Q : Finset ι, u ∈ Q ∧ Q.biUnion L = Q.image g ∧
        (Q.biUnion fun i => (L i).erase (g u)).card + 1 = Q.card := by
  have del (Q : Finset ι) :
      (Q.biUnion fun i => (L i).erase (g u)) = (Q.biUnion L).erase (g u) := by
    ext v
    simp only [mem_biUnion,mem_erase]
    grind
  constructor
  · unfold Room
    push Not
    rintro ⟨Q,h⟩
    rw [del] at h
    have sub : Q.image g ⊆ Q.biUnion L := by
      intro y hy
      obtain ⟨i,m,rfl⟩ := mem_image.mp hy
      exact mem_biUnion.mpr ⟨i,m,own i⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ inj] at le
    have m : g u ∈ Q.biUnion L := by
      by_contra t
      rw [erase_eq_of_notMem t] at h
      omega
    have count := card_erase_add_one m
    have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ inj];omega)
    rw [← eq] at m
    obtain ⟨j,hj,e⟩ := mem_image.mp m
    exact ⟨Q,inj e ▸ hj,eq.symm,by rw [del];omega⟩
  · rintro ⟨Q,_,_,lt⟩ h
    have := h Q
    omega

def ReachRole (g : ι → V) (L : ι → Finset V) (u i : ι) :=
  Relation.ReflTransGen (fun a b => g b ∈ L a) u i

theorem cutReach (inj : Function.Injective g) (own : ∀ i, g i ∈ L i) :
    Room (fun i => (L i).erase (g u)) ↔
    ∃ i, ReachRole g L u i ∧ ∃ z ∈ L i, ∀ j, g j ≠ z := by
  constructor
  · intro h
    by_contra! stuck
    let Q := univ.filter (ReachRole g L u)
    have a : g u ∈ Q.image g := mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,.refl⟩,rfl⟩
    have sub : (Q.biUnion fun i => (L i).erase (g u)) ⊆ (Q.image g).erase (g u) := by
      intro z hz
      obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
      obtain ⟨nz,w⟩ := mem_erase.mp hz
      have r' := (mem_filter.mp hi).2
      obtain ⟨j,rfl⟩ := stuck _ r' _ w
      exact mem_erase.mpr ⟨nz,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,r'.tail w⟩,rfl⟩⟩
    have le := (h Q).trans (card_le_card sub)
    have := card_erase_add_one a
    rw [card_image_of_injective _ inj] at this
    omega
  · rintro ⟨i,reach,z,hz,out⟩
    by_contra fail
    obtain ⟨Q,hu,e,_⟩ := (cutAt inj own).mp fail
    have closed : ∀ j, ReachRole g L u j → j ∈ Q := by
      intro j path
      induction path with
      | refl => exact hu
      | @tail a b _ step ih =>
        have m : g b ∈ Q.image g := e ▸ mem_biUnion.mpr ⟨a,ih,step⟩
        obtain ⟨c,hc,eq⟩ := mem_image.mp m
        exact inj eq ▸ hc
    obtain ⟨j,_,eq⟩ := mem_image.mp (show z ∈ Q.image g from e ▸
      mem_biUnion.mpr ⟨i,closed _ reach,hz⟩)
    exact out j eq
end Cut

def Stable {α : Type} (E : α → α → Prop) (U : Finset α) :=
  ∀ i ∈ U, ∀ j ∈ U, ¬ E i j

noncomputable def options (A : V → V → Prop) (T : Digraph (Fin k)) (S : Finset V)
    (F D : Finset (Fin k)) (f : Fin k → V) (i : ↥D) : Finset V :=
  S.filter fun v => ∀ j ∈ F, j ∉ D → v ≠ f j ∧
    (T.Adj i j → A v (f j)) ∧ (T.Adj j i → A (f j) v)

theorem initialList (fit : Fits A T F S f) (sub : D ⊆ F) :
    Function.Injective (fun i : ↥D => f i) ∧ ∀ i : ↥D, f i ∈ options A T S F D f i := by
  refine ⟨fun i j e => Subtype.ext (fit.2.1 (sub i.2) (sub j.2) e),fun i =>
    mem_filter.mpr ⟨fit.1 (sub i.2),?_⟩⟩
  intro j hj out
  exact ⟨fun e => out (fit.2.1 (sub i.2) hj e ▸ i.2),fit.2.2 _ (sub i.2) _ hj,
    fit.2.2 _ hj _ (sub i.2)⟩

theorem relocate (fit : Fits A T F S f) (ind : Stable T.Adj D)
    {M : ↥D → Finset V} (legal : ∀ i, M i ⊆ options A T S F D f i) (hall : Room M) :
    ∃ g, Fits A T F S g ∧ (∀ i : ↥D, g i ∈ M i) ∧ ∀ j, j ∉ D → g j = f j := by
  obtain ⟨h,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  let g (j : Fin k) := if m : j ∈ D then h ⟨j,m⟩ else f j
  have eq (j : Fin k) (m : j ∈ D) : g j = h ⟨j,m⟩ := dif_pos m
  have old (j : Fin k) (m : j ∉ D) : g j = f j := dif_neg m
  have stay (i : Fin k) (m : i ∈ D) := mem_filter.mp (legal ⟨i,m⟩ (mem _))
  refine ⟨g,⟨?_,?_,?_⟩,fun i => (eq i i.2).symm ▸ mem i,old⟩
  · intro j hj
    by_cases m : j ∈ D
    · rw [eq j m]
      exact (stay _ m).1
    rw [old j m]
    exact fit.1 hj
  · intro i hi j hj e
    by_cases a : i ∈ D <;> by_cases b : j ∈ D
    · rw [eq i a,eq j b] at e
      exact congrArg Subtype.val (inj e)
    · rw [eq i a,old j b] at e
      exact ((stay i a).2 j hj b).1 e |>.elim
    · rw [old i a,eq j b] at e
      exact ((stay j b).2 i hi a).1 e.symm |>.elim
    rw [old i a,old j b] at e
    exact fit.2.1 hi hj e
  · intro i hi j hj e
    by_cases a : i ∈ D <;> by_cases b : j ∈ D
    · exact (ind _ a _ b e).elim
    · rw [eq i a,old j b]
      exact ((stay i a).2 j hj b).2.1 e
    · rw [old i a,eq j b]
      exact ((stay j b).2 i hi a).2.2 e
    rw [old i a,old j b]
    exact fit.2.2 _ hi _ hj e

theorem freeDestination (fit : Fits A T F S f) (sub : D ⊆ F) (ind : Stable T.Adj D)
    (hp : p ∈ F) (fixp : p ∉ D) (u : ↥D)
    (dest : f u ∈ S \ active (Copies A T F S p) S) (arc : A (f p) (f u))
    (hall : Room (fun i => (options A T S F D f i).erase (f u))) :
    External A (Copies A T F S p) S := by
  obtain ⟨g,ok,new,old⟩ := relocate fit ind (fun _ => erase_subset _ _) hall
  refine ⟨f p,fit.1 hp,F.image g,⟨g,ok,old _ fixp,rfl⟩,f u,dest,?_,arc⟩
  intro h
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  by_cases m : j ∈ D
  · exact (mem_erase.mp (new ⟨j,m⟩)).1 e
  rw [old _ m] at e
  exact m ((fit.2.1 hj (sub u.2) e).symm ▸ u.2)

theorem commonSwitch (tight : Tight A R K) {x : V} (hx : x ∈ K) :
    ∃ C ⊆ K.erase x, Paint A C 2 ∧ Hit R (K.erase x) C ∧
      (∃ W, R x W ∧ Disjoint W C) ∧ ∀ W, R x W → Disjoint W C →
        (∀ y ∈ K.erase x, ∀ Z, R y Z → ∃ z ∈ Z \ W, z ∈ C) ∧
        ∀ S, switches R S K x W ⊆ C := by
  obtain ⟨C,s,c,h,W,w,n⟩ := privateCopy tight hx
  refine ⟨C,s,c,h,⟨W,w,disjoint_left.mpr n⟩,?_⟩
  intro U _ d
  constructor
  · intro y hy Z hz
    obtain ⟨z,m,t⟩ := h y hy Z hz
    exact ⟨z,mem_sdiff.mpr ⟨m,fun i => disjoint_left.mp d i t⟩,t⟩
  intro S z hz
  obtain ⟨_,y,m,Z,r',u⟩ := mem_filter.mp hz
  obtain ⟨a,ha,hc⟩ := h y m Z r'
  exact (mem_insert.mp (u ha)).resolve_right (fun i => disjoint_left.mp d i hc) ▸ hc

noncomputable def relabelLists (A : V → V → Prop) (T : Digraph (Fin k))
    (S K C : Finset V) (F D : Finset (Fin k)) (f : Fin k → V) (p : Fin k)
    (i : ↥D) : Finset V :=
  (options A T S F D f i).filter fun y => y ∉ C ∧ (i.val = p → y ∈ K.erase (f p))

theorem relabelCut (fit : Fits A T F S f) (sub : D ⊆ F) (ind : Stable T.Adj D)
    (hp : p ∈ D) (avoid : Disjoint (F.image f) C)
    (hit : Hit (Copies A T F S p) (K.erase (f p)) C) :
    ∃ Q : Finset ↥D, (⟨p,hp⟩ : ↥D) ∈ Q ∧
       Q.biUnion (relabelLists A T S K C F D f p) =
       (Q.erase ⟨p,hp⟩).image (fun i => f i.val) := by
  let M := relabelLists A T S K C F D f p
  have no : ¬ Room M := by
    intro h
    obtain ⟨g,gg,new,old⟩ := relocate fit ind (fun _ => filter_subset _ _) h
    have q := (mem_filter.mp (new ⟨p,hp⟩)).2.2 rfl
    obtain ⟨z,m,t⟩ := hit _ q _ ⟨g,gg,rfl,rfl⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    by_cases a : j ∈ D
    · exact (mem_filter.mp (new ⟨j,a⟩)).2.1 t
    rw [old _ a] at t
    exact disjoint_left.mp avoid (mem_image_of_mem _ hj) t
  unfold Room at no
  push Not at no
  obtain ⟨Q,h⟩ := no
  obtain ⟨inj,start⟩ := initialList fit sub
  let a : ↥D := ⟨p,hp⟩
  have s : (Q.erase a).image (fun i => f i.val) ⊆ Q.biUnion M := by
    intro z hz
    obtain ⟨i,m,rfl⟩ := mem_image.mp hz
    obtain ⟨n,b⟩ := mem_erase.mp m
    exact mem_biUnion.mpr ⟨i,b,mem_filter.mpr ⟨start i,disjoint_left.mp avoid
      (mem_image_of_mem _ (sub i.2)),fun e => (n (Subtype.ext e)).elim⟩⟩
  have le := card_le_card s
  rw [card_image_of_injective _ inj] at le
  have m : a ∈ Q := by
    by_contra out
    rw [erase_eq_of_notMem out] at le
    omega
  have := card_erase_add_one m
  exact ⟨Q,m,(eq_of_subset_of_card_le s (by rw [card_image_of_injective _ inj];omega)).symm⟩

noncomputable def avoiding (R : V → Finset V → Prop) (K P : Finset V) :=
  K.filter fun x => ∃ W, R x W ∧ Disjoint W P

def Kernel (A : V → V → Prop) (U D : Finset V) : Prop :=
  D ⊆ U ∧ Stable A D ∧ Absorbs A U D

variable {P U : Finset V}

theorem skipColor (lock : Locked A R K) (sub : P ⊆ K) :
    avoiding R K P ⊆ K \ P ∧ ∀ x ∈ avoiding R K P, ∀ y ∈ P, ¬ A x y := by
  constructor
  · intro x hx
    obtain ⟨q,W,w,d⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨q,disjoint_left.mp d (lock x q W w).1⟩
  intro x hx y hy e
  obtain ⟨q,W,w,d⟩ := mem_filter.mp hx
  exact disjoint_left.mp d ((lock x q W w).2 _ (sub hy) e) hy

theorem noKernel (lock : Locked A R K) (fail : ¬ Block A R K)
    (sub : P ⊆ K) (ind : Stable A P) :
    ¬ ∃ U, Kernel A (avoiding R K P) U := by
  rintro ⟨U,s,ok,h⟩
  apply fail
  have us : U ⊆ K := s.trans (filter_subset _ _)
  refine ⟨P ∪ U,union_subset sub us,⟨fun v => if v ∈ P then 0 else 1,
    fun _ _ => by dsimp only;split <;> decide,?_⟩,?_⟩
  · intro i hi j hj a
    simp only [mem_union] at hi hj
    dsimp only
    split <;> split <;> first | decide | exact (ind _ (by tauto) _ (by tauto) a).elim
  intro x hx W w
  by_cases d : Disjoint W P
  · by_cases t : x ∈ U
    · exact ⟨x,(lock x hx W w).1,mem_union_right _ t⟩
    obtain ⟨y,m,a⟩ := h x (mem_filter.mpr ⟨hx,W,w,d⟩) t
    exact ⟨y,(lock x hx W w).2 y (us m) a,mem_union_right _ m⟩
  obtain ⟨y,m,t⟩ := not_disjoint_iff.mp d
  exact ⟨y,m,mem_union_left _ t⟩

/-- A walk of prescribed parity, with every vertex inside U. -/
inductive ParWalk (A : V → V → Prop) (U : Finset V) : V → V → Bool → Prop where
  | nil {x} : x ∈ U → ParWalk A U x x false
  | cons {x y z b} : x ∈ U → A x y → ParWalk A U y z b → ParWalk A U x z (!b)

def OddReturn (A : V → V → Prop) (U : Finset V) := ∃ x, ParWalk A U x x true

theorem walkSub {x y : V} {b : Bool} (w : ParWalk A U x y b) (s : U ⊆ K) :
    ParWalk A K x y b := by
  induction w with
  | nil h => exact .nil (s h)
  | cons h a _ ih => exact .cons (s h) a ih

theorem joinParity {x y z : V} {a b : Bool} (w : ParWalk A U x y a)
    (v : ParWalk A U y z b) : ParWalk A U x z (a ^^ b) := by
  induction w with
  | nil => simpa using v
  | @cons x y t d h e _ ih =>
    have eq : ((!d) ^^ b) = !(d ^^ b) := by cases d <;> cases b <;> rfl
    rw [eq]
    exact .cons h e (ih v)

theorem extendKernel (s : U ⊆ K) (closed : ∀ x ∈ U, ∀ y ∈ K, A x y → y ∈ U)
    (ker : Kernel A U C) (rest : ∀ D ⊂ K, ∃ B, Kernel A D B)
    (ne : U.Nonempty) : ∃ B, Kernel A K B := by
  let D := K.filter fun y => y ∉ U ∧ ∀ c ∈ C, ¬ A y c
  obtain ⟨x,hx⟩ := ne
  have lt : D ⊂ K := ⟨filter_subset _ _,fun h => (mem_filter.mp (h (s hx))).2.1 hx⟩
  obtain ⟨B,m,stable,absorb⟩ := rest D lt
  refine ⟨C ∪ B,union_subset (ker.1.trans s) (m.trans lt.1),?_,?_⟩
  · intro i hi j hj e
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · exact ker.2.1 i a j b e
    · exact (mem_filter.mp (m b)).2.1 (closed _ (ker.1 a) _ (lt.1 (m b)) e)
    · exact (mem_filter.mp (m a)).2.2 j b e
    exact stable i a j b e
  intro i hi n
  by_cases has : ∃ c ∈ C, A i c
  · obtain ⟨c,h,e⟩ := has
    exact ⟨c,mem_union_left _ h,e⟩
  have out : i ∉ U := fun u => has (ker.2.2 i u (fun h => n (mem_union_left _ h)))
  obtain ⟨j,t,e⟩ := absorb i (mem_filter.mpr ⟨hi,out,fun c hc a => has ⟨c,hc,a⟩⟩)
    (fun h => n (mem_union_right _ h))
  exact ⟨j,mem_union_right _ t,e⟩

/-- Richardson via a terminal component of minimum forward reach. -/
theorem richardson (no : ¬ OddReturn A K) : ∃ D, Kernel A K D := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    have smaller (D : Finset V) (lt : D ⊂ K) : ∃ B, Kernel A D B :=
      ih D lt (by rintro ⟨x,w⟩;exact no ⟨x,walkSub w lt.1⟩)
    by_cases ne : K.Nonempty
    · let R (x : V) := K.filter fun y => ∃ b, ParWalk A K x y b
      have self (x : V) (hx : x ∈ K) : x ∈ R x :=
        mem_filter.mpr ⟨hx,false,.nil hx⟩
      have sub (x y : V) (h : y ∈ R x) : R y ⊆ R x := by
        obtain ⟨_,b,w⟩ := mem_filter.mp h
        intro z hz
        obtain ⟨m,c,t⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨m,_,joinParity w t⟩
      obtain ⟨x,hx,minimal⟩ := exists_min_image K (fun z => (R z).card) ne
      have s : R x ⊆ K := filter_subset _ _
      have back (y : V) (hy : y ∈ R x) : ∃ b, ParWalk A K y x b := by
        have e := eq_of_subset_of_card_le (sub x y hy) (minimal y (s hy))
        exact (mem_filter.mp (show x ∈ R y by rw [e];exact self _ hx)).2
      have cl (y : V) (hy : y ∈ R x) (z : V) (hz : z ∈ K) (e : A y z) : z ∈ R x :=
        sub x y hy (mem_filter.mpr ⟨hz,true,.cons (s hy) e (.nil hz)⟩)
      let C := (R x).filter fun y => ParWalk A K y x false
      refine extendKernel s cl (C := C) ⟨filter_subset _ _,?_,?_⟩ smaller ⟨x,self x hx⟩
      · intro y hy z hz e
        obtain ⟨m,w⟩ := mem_filter.mp hy
        obtain ⟨_,b,v⟩ := mem_filter.mp m
        have t := (mem_filter.mp hz).2
        cases b
        · exact no ⟨x,joinParity v (show ParWalk A K y x true from .cons (s m) e t)⟩
        exact no ⟨x,joinParity v w⟩
      intro y hy n
      obtain ⟨b,w⟩ := back y hy
      cases b
      · exact (n (mem_filter.mpr ⟨hy,w⟩)).elim
      generalize hb : true = a at w
      cases w with
      | nil => contradiction
      | @cons _ z _ c _ e t =>
        cases c <;> try contradiction
        have hz : z ∈ K := by generalize ht : false = a at t;cases t <;> assumption
        exact ⟨z,mem_filter.mpr ⟨cl y hy z hz e,t⟩,e⟩
    exact ⟨∅,empty_subset _,by simp [Stable],fun x h => (ne ⟨x,h⟩).elim⟩

theorem oddAvoid (lock : Locked A R K) (fail : ¬ Block A R K) (sub : P ⊆ K)
    (ind : Stable A P) : OddReturn A (avoiding R K P) :=
  Classical.byContradiction fun h => noKernel lock fail sub ind (richardson h)

theorem privateSplit {x : V} (hit : Hit R (K.erase x) (P ∪ U)) {y : V}
    (hy : y ∈ K) (ne : y ≠ x) (w : R y W) (avoid : Disjoint W P) : ∃ z ∈ W, z ∈ U := by
  obtain ⟨z,h,t⟩ := hit y (mem_erase.mpr ⟨ne,hy⟩) W w
  exact ⟨z,h,(mem_union.mp t).resolve_left (disjoint_left.mp avoid h)⟩

/-- In a closed active set, the preimage is descendant-closed in the pruning. -/
def TerminalSet (A : V → V → Prop) (S K : Finset V) :=
  ∀ x ∈ K, ∀ y ∈ S, A x y → y ∈ K

theorem boundary (fit : Fits A T F S f) (hp : p ∈ F)
    (term : TerminalSet A S (active (Copies A T F S p) S)) :
    f p ∈ active (Copies A T F S p) S ∧
    ∀ i ∈ F, ∀ j ∈ F, T.Adj i j →
      f i ∈ active (Copies A T F S p) S → f j ∈ active (Copies A T F S p) S := by
  exact ⟨activeMem (fit.1 hp) ⟨f,fit,rfl,rfl⟩,
    fun i hi j hj e m => term _ m _ (fit.1 hj) (fit.2.2 i hi j hj e)⟩

def MinUse (A : V → V → Prop) (T : Digraph (Fin k)) (F : Finset (Fin k))
    (S B : Finset V) (f : Fin k → V) :=
  Fits A T F S f ∧ ∀ g, Fits A T F S g → (F.image f ∩ B).card ≤ (F.image g ∩ B).card

theorem chooseMin [Fintype V] (fit : Fits A T F S f) (B : Finset V) :
    ∃ g, MinUse A T F S B g := by
  let H := univ.filter (Fits A T F S)
  obtain ⟨g,h,m⟩ := exists_min_image H (fun a => (F.image a ∩ B).card)
    ⟨f,mem_filter.mpr ⟨mem_univ _,fit⟩⟩
  exact ⟨g,(mem_filter.mp h).2,fun a ha => m _ (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩

/-- For any independent block, every occupied B-site is trapped even allowing
    arbitrary permutations through sites of either cost. -/
theorem costCut {B : Finset V} (best : MinUse A T F S B f) (sub : D ⊆ F)
    (ind : Stable T.Adj D) (u : ↥D) (mark : f u ∈ B) :
    let L := fun i => (options A T S F D f i).filter fun y => y ∈ B → y ∈ F.image f
    ∃ Q : Finset ↥D, u ∈ Q ∧ Q.biUnion L = Q.image (fun i => f i.val) ∧
      (Q.biUnion fun i => (L i).erase (f u)).card + 1 = Q.card := by
  intro L
  obtain ⟨inj,h⟩ := initialList best.1 sub
  have own (i : ↥D) : f i ∈ L i :=
    mem_filter.mpr ⟨h i,fun _ => mem_image_of_mem _ (sub i.2)⟩
  apply (cutAt (u := u) inj own).mp
  intro room
  obtain ⟨g,fit,m,v⟩ := relocate best.1 ind
    (fun _ => (erase_subset _ _).trans (filter_subset _ _)) room
  have le : F.image g ∩ B ⊆ (F.image f ∩ B).erase (f u) := by
    intro y hy
    obtain ⟨a,b⟩ := mem_inter.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    by_cases q : i ∈ D
    · obtain ⟨ne,z⟩ := mem_erase.mp (m ⟨i,q⟩)
      exact mem_erase.mpr ⟨ne,mem_inter.mpr ⟨(mem_filter.mp z).2 b,b⟩⟩
    rw [v _ q] at b ⊢
    exact mem_erase.mpr ⟨fun e => q ((best.1.2.1 hi (sub u.2) e).symm ▸ u.2),
      mem_inter.mpr ⟨mem_image_of_mem _ hi,b⟩⟩
  exact (card_erase_lt_of_mem (mem_inter.mpr ⟨mem_image_of_mem _ (sub u.2),mark⟩)).not_ge
    ((best.2 g fit).trans (card_le_card le))

/-- Surviving labels must support a copy avoiding P and have no exit into P. -/
noncomputable def survivors (A : V → V → Prop) (R : V → Finset V → Prop)
    (S P : Finset V) := (avoiding R S P).filter fun x => ∀ y ∈ P, ¬ A x y

theorem oddSurvivors (lock : Locked A R S) (fail : ¬ Block A R S) (sub : P ⊆ S)
    (ind : Stable A P) : OddReturn A (survivors A R S P) := by
  obtain ⟨x,w⟩ := oddAvoid lock fail sub ind
  exact ⟨x,walkSub w (fun _ m => mem_filter.mpr ⟨m,(skipColor lock sub).2 _ m⟩)⟩

theorem stableOne (ind : Stable A P) : Paint A P 1 :=
  ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,fun _ i _ j e => (ind _ i _ j e).elim⟩

theorem mandatoryTwo (lock : Locked A R S) (fail : ¬ Block A R S)
    (sub : P ⊆ S) (c : Paint A P 2) : (survivors A R S P).Nonempty := by
  by_contra n
  apply fail
  refine ⟨P,sub,c,?_⟩
  intro x hx W w
  by_contra! d
  have a : x ∈ avoiding R S P := mem_filter.mpr ⟨hx,W,w,disjoint_left.mpr d⟩
  exact n ⟨x,mem_filter.mpr ⟨a,(skipColor lock sub).2 x a⟩⟩

theorem offArcCut (lock : Locked A (Copies A T F S p) S)
    (fit : Fits A T F S f) (hp : p ∈ F) (sub : D ⊆ F) (ind : Stable T.Adj D)
    (fixp : p ∉ D) (u : ↥D) (arc : A (f p) (f u)) :
    ∃ Q : Finset ↥D, u ∈ Q ∧ Q.biUnion (options A T S F D f) =
      Q.image (fun i => f i.val) ∧
      (Q.biUnion fun i => (options A T S F D f i).erase (f u)).card + 1 = Q.card := by
  obtain ⟨inj,start⟩ := initialList fit sub
  apply (cutAt (u := u) inj start).mp
  intro room
  obtain ⟨g,ok,new,old⟩ := relocate fit ind (fun _ => erase_subset _ _) room
  have m := (lock (f p) (fit.1 hp) _ ⟨g,ok,old _ fixp,rfl⟩).2 _ (fit.1 (sub u.2)) arc
  obtain ⟨j,hj,e⟩ := mem_image.mp m
  by_cases a : j ∈ D
  · exact (mem_erase.mp (new ⟨j,a⟩)).1 e
  rw [old _ a] at e
  exact a ((fit.2.1 hj (sub u.2) e).symm ▸ u.2)

theorem oddColor (w : OddReturn A K) : ¬ Paint A K 2 := by
  rintro ⟨f,b,e⟩
  have alt (i j : V) (a : Bool) (h : ParWalk A K i j a) :
      i ∈ K ∧ j ∈ K ∧ (f i = f j ↔ a = false) := by
    induction h with
    | nil m => exact ⟨m,m,by simp⟩
    | @cons i j z c m t h ih =>
      have ne := e i m j ih.1 t
      have bi := b i m
      have bj := b j ih.1
      have bz := b z ih.2.1
      have eq := ih.2.2
      refine ⟨m,ih.2.1,?_⟩
      cases c <;> simp at eq ⊢ <;> omega
  obtain ⟨i,h⟩ := w
  have bad := (alt i i true h).2.2.mp rfl
  contradiction

def Rings (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k)
    (J : Finset (Fin k)) (S : Finset V) :=
  Wide A T r J S ∧ ∀ l p, Bud T J l p →
    (∀ P ⊆ S, Stable A P → OddReturn A (survivors A (Copies A T (J.erase l) S p) S P)) ∧
    (∀ P ⊆ S, Paint A P 2 → (survivors A (Copies A T (J.erase l) S p) S P).Nonempty)

theorem ringsOfFailure (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (w : Wide A T r J S) (no : ¬ ∃ f, Fits A T J S f) : Rings A T r J S := by
  refine ⟨w,?_⟩
  intro a q b
  have lock := pin tree root b no
  have fail := avoidTwo tree root w.1.1 b w.1.2.1 w.1.2.2.1.1 w.1.2.2.2.1
  exact ⟨fun _ sub ind => oddSurvivors lock fail sub ind,
    fun _ sub c => mandatoryTwo lock fail sub c⟩

variable {a q b t : Fin k}

def ApartBuds (T : Digraph (Fin k)) (J : Finset (Fin k)) (l p t q : Fin k) :=
  Bud T J l p ∧ Bud T J t q ∧ p ≠ q ∧
  (∃ a ∈ J, a ≠ q ∧ T.Adj a p) ∧ ∃ b ∈ J, b ≠ p ∧ T.Adj b q

theorem sourceInPrune (h : Bud T J l p) {i j : Fin k}
    (hi : i ∈ J) (hj : j ∈ J) (e : T.Adj i j) : i ∈ J.erase l :=
  mem_erase.mpr ⟨fun eq => h.2.2.2 j hj (eq ▸ e),hi⟩

/-- Equality in the pressure bound determines every arc except the predecessor. -/
theorem ceilingAll (ori : ∀ x y, A x y → ¬ A y x) {x v : V}
    (w : W.card + 1 = J.card) (hx : x ∈ W) (hv : v ∈ W) (e : A v x)
    (lock : ∀ y ∈ S, A x y → y ∈ W)
    (top : J.card ≤ (S.filter (A x)).card + 3) :
    ∀ z ∈ W, z ≠ x → z ≠ v → A x z := by
  have sub : S.filter (A x) ⊆ (W.erase x).erase v := by
    intro y hy
    obtain ⟨m,h⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun d => ori _ _ e (d ▸ h),mem_erase.mpr
      ⟨by rintro rfl;exact ori _ _ h h,lock _ m h⟩⟩
  have ne : v ≠ x := by rintro rfl;exact ori _ _ e e
  have := card_erase_add_one (mem_erase.mpr ⟨ne,hv⟩)
  have := card_erase_add_one hx
  have eq := eq_of_subset_of_card_le sub (by omega)
  intro z hz nx nv
  exact (mem_filter.mp (eq.symm ▸ mem_erase.mpr ⟨nv,mem_erase.mpr ⟨nx,hz⟩⟩ :
    z ∈ S.filter (A x))).2

theorem passLeaf (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (h : Bud T J l p) (j : Bud T J t q) (ne : t ≠ l)
    (fit : Fits A T (J.erase l) S f) (edge : A (f p) (f t)) :
    Copies A T (J.erase t) S q (f q) ((J.erase l).image f) := by
  let g (i : Fin k) := if i = l then t else i
  have m (i : Fin k) (hi : i ∈ J.erase t) : g i ∈ J.erase l := by
    unfold g
    split
    · exact mem_erase.mpr ⟨ne,j.1⟩
    next a => exact mem_erase.mpr ⟨a,(mem_erase.mp hi).2⟩
  have qm := sourceInPrune h j.2.1 j.1 j.2.2.1
  refine ⟨fun i => f (g i),⟨fun i hi => fit.1 (m i hi),?_,?_⟩,?_,?_⟩
  · intro i hi z hz d
    have e := fit.2.1 (m i hi) (m z hz) d
    unfold g at e
    have ni := (mem_erase.mp hi).1
    have nz := (mem_erase.mp hz).1
    split_ifs at e <;> grind
  · intro i hi z hz e
    have ni := (mem_erase.mp (sourceInPrune h (mem_erase.mp hi).2 (mem_erase.mp hz).2 e)).1
    by_cases d : z = l
    · subst z
      have ip := (OutwardChain.parents tree root).2 _ _ _ e h.2.2.1
      simpa only [g,if_neg ni,if_true,ip,(mem_erase.mp
        (sourceInPrune h h.2.1 h.1 h.2.2.1)).1,↓reduceIte] using edge
    exact fit.2.2 _ (m i hi) _ (m z hz) (by simpa only [g,if_neg ni,if_neg d] using e)
  · exact congrArg f (if_neg (mem_erase.mp qm).1)
  apply Subset.antisymm
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    by_cases d : i = t
    · subst i
      exact mem_image.mpr ⟨l,mem_erase.mpr ⟨ne.symm,h.1⟩,by simp [g]⟩
    exact mem_image.mpr ⟨i,mem_erase.mpr ⟨d,(mem_erase.mp hi).2⟩,
      congrArg f (if_neg (mem_erase.mp hi).1)⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem _ (m i hi)

noncomputable def lowPair (A : V → V → Prop) (T : Digraph (Fin k))
    (J : Finset (Fin k)) (S : Finset V) (l p t q : Fin k) :=
  let B := active (Copies A T (J.erase l) S p) S
  let D := active (Copies A T (J.erase t) S q) S
  S.filter fun y => (S.filter (A y)).card + 4 ≤ J.card ∧
    (y ∈ B ∨ (y ∈ D ∧ ∃ x ∈ B, A x y ∧ J.card ≤ (S.filter (A x)).card + 3))

def Pinned (A : V → V → Prop) (S L : Finset V) (y : V) (W : Finset V) :=
  y ∈ L ∧ y ∈ W ∧ ∀ v ∈ S, A y v → v ∈ W

set_option maxHeartbeats 900000 in
theorem pushLow (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (pair : ApartBuds T J l p t q) (no : ¬ ∃ g, Fits A T J S g)
    {x : V} (w : Copies A T (J.erase l) S p x W) :
    ∃ y, Pinned A S (lowPair A T J S l p t q) y W ∧
      (Copies A T (J.erase l) S p y W ∨ Copies A T (J.erase t) S q y W) := by
  obtain ⟨h,j,ne,⟨a,ma,aq,ap⟩,b,mb,bp,bq⟩ := pair
  obtain ⟨f,fit,rfl,rfl⟩ := w
  have mp := sourceInPrune h h.2.1 h.1 h.2.2.1
  have mq := sourceInPrune h j.2.1 j.1 j.2.2.1
  have ia := sourceInPrune h ma h.2.1 ap
  have ib := sourceInPrune h mb j.2.1 bq
  have tl : t ≠ l := fun d => ne ((OutwardChain.parents tree root).2 _ _ _ h.2.2.1
    (d ▸ j.2.2.1))
  have mt := mem_erase.mpr ⟨tl,j.1⟩
  have c : Copies A T (J.erase l) S p (f p) ((J.erase l).image f) :=
    ⟨f,fit,rfl,rfl⟩
  have lock := pin tree root h no (f p) (fit.1 mp) _ c
  have act := activeMem (fit.1 mp) c
  by_cases low : (S.filter (A (f p))).card + 4 ≤ J.card
  · exact ⟨f p,⟨mem_filter.mpr ⟨fit.1 mp,low,Or.inl act⟩,lock⟩,Or.inl c⟩
  have top : J.card ≤ (S.filter (A (f p))).card + 3 := by omega
  have sz : ((J.erase l).image f).card + 1 = J.card := by
    rw [card_image_of_injOn fit.2.1,card_erase_add_one h.1]
  have full := ceilingAll ori sz lock.1 (mem_image_of_mem f ia)
    (fit.2.2 _ ia _ mp ap) lock.2 top
  have pq := full _ (mem_image_of_mem f mq) (fun e => ne (fit.2.1 mq mp e).symm)
    (fun e => aq (fit.2.1 mq ia e).symm)
  have pt := full _ (mem_image_of_mem f mt)
    (fun e => j.2.2.2 l h.1 ((fit.2.1 mt mp e).symm ▸ h.2.2.1))
    (fun e => j.2.2.2 p h.2.1 ((fit.2.1 mt ia e).symm ▸ ap))
  have w' := passLeaf tree root h j tl fit pt
  have lock' := pin tree root j no (f q) (fit.1 mq) _ w'
  refine ⟨f q,⟨mem_filter.mpr ⟨fit.1 mq,?_,Or.inr ⟨activeMem (fit.1 mq) w',f p,act,pq,top⟩⟩,lock'⟩,Or.inr w'⟩
  by_contra! high
  have rev := ceilingAll ori sz lock'.1 (mem_image_of_mem f ib)
    (fit.2.2 _ ib _ mq bq) lock'.2 (by omega)
  exact ori _ _ pq (rev _ lock.1 (fun e => ne (fit.2.1 mp mq e)) (fun e => bp (fit.2.1 mp ib e).symm))

theorem noBlockPinned {G : V → Finset V → Prop} {L : Finset V} (sl : L ⊆ S) (bad : ¬ Block A R S)
    (force : ∀ x ∈ S, ∀ W, R x W → ∃ y, Pinned A S L y W ∧ G y W) :
    ¬ Block A (fun y W => Pinned A S L y W ∧ G y W) L := by
  rintro ⟨C,s,c,h⟩
  apply bad
  refine ⟨C,s.trans sl,c,?_⟩
  intro x hx W w
  obtain ⟨y,r'⟩ := force _ hx W w
  exact h _ r'.1.1 W r'

theorem pinnedCore (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (w : Wide A T r J S) (pair : ApartBuds T J l p t q)
    (no : ¬ ∃ g, Fits A T J S g) :
    ∃ U, Obstruction A (fun y W => Pinned A S (lowPair A T J S l p t q) y W ∧
        (Copies A T (J.erase l) S p y W ∨ Copies A T (J.erase t) S q y W)) (lowPair A T J S l p t q) U := by
  have s : lowPair A T J S l p t q ⊆ S := filter_subset _ _
  have bad := avoidTwo tree root w.1.1 pair.1 w.1.2.1 w.1.2.2.1.1 w.1.2.2.2.1
  exact witnesses ori (noBlockPinned s bad (fun _ _ _ => pushLow ori tree root pair no))
    (fun _ _ _ m => ⟨m.1.2.1,fun _ h => m.1.2.2 _ (s h)⟩)

section Partial
variable {E : Type} [Fintype E] {a : E → V}

set_option maxHeartbeats 1200000 in
theorem partialHall (ori : ∀ x y, A x y → ¬ A y x)
    (inside : ∀ i, a i ∈ W) (sub : P ⊆ univ.image a)
    (pred : ∀ x ∈ P, ∃ v ∈ W, v ∉ P ∧ A v x)
    (special : P.Nonempty)
    (missing : Finset E) (g : E → V) (fixed : W ⊆ U)
    (part : ∀ i, i ∉ missing → g i ∈ (S \ W).filter (A (a i)) ∧ g i ∈ U)
    (inj : ∀ i j, i ∉ missing → j ∉ missing → g i = g j → i = j)
    (deg : ∀ i, W.card + Fintype.card E ≤ (S.filter (A (a i))).card + 2 + P.card/2 ∨
      missing.card ≤ ((S \ U).filter (A (a i))).card) :
    ∀ Y : Finset E, Y.card ≤ (Y.biUnion fun i => (S \ W).filter (A (a i))).card := by
  intro Y
  let N := Y.biUnion fun i => (S \ W).filter (A (a i))
  let Q := P ∩ Y.image a
  have many : P.card + Y.card ≤ Q.card + Fintype.card E := by
    have small : P \ Q ⊆ (univ \ Y).image a := by
      intro x hx
      obtain ⟨m,n⟩ := mem_sdiff.mp hx
      obtain ⟨i,h,rfl⟩ := mem_image.mp (sub m)
      exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨h,fun t => n
        (mem_inter.mpr ⟨m,mem_image_of_mem _ t⟩)⟩,rfl⟩
    have a₁ := (card_le_card small).trans card_image_le
    have a₂ := card_sdiff_add_card_eq_card (show Q ⊆ P from inter_subset_left)
    have a₃ := card_sdiff_add_card_eq_card (subset_univ Y)
    rw [card_univ] at a₃
    omega
  by_cases fast : ∃ i ∈ Y, missing.card ≤ ((S \ U).filter (A (a i))).card
  · obtain ⟨i,h,large⟩ := fast
    let Z := (S \ U).filter (A (a i))
    have mem : Z ⊆ N := by
      intro y hy
      obtain ⟨m,b⟩ := mem_filter.mp hy
      obtain ⟨v,u⟩ := mem_sdiff.mp m
      exact mem_biUnion.mpr ⟨i,h,mem_filter.mpr ⟨mem_sdiff.mpr ⟨v,fun t => u (fixed t)⟩,b⟩⟩
    have ss : (Y \ missing).image g ⊆ N \ Z := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨z,n⟩ := mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,z,(part j n).1⟩,fun e =>
        (mem_sdiff.mp (mem_filter.mp e).1).2 (part j n).2⟩
    have u := card_le_card ss
    rw [card_image_of_injOn (fun i hi j hj => inj i j (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)] at u
    change Y.card ≤ N.card
    change missing.card ≤ Z.card at large
    have a₁ := card_sdiff_add_card_eq_card mem
    have a₂ := card_sdiff_add_card_inter Y missing
    have a₃ := card_le_card (show Y ∩ missing ⊆ missing from inter_subset_right)
    omega
  have pay (i) (hi : i ∈ Y) :
      W.card + Fintype.card E ≤ (W.filter (A (a i))).card + N.card + 2 + P.card/2 := by
    have s : S.filter (A (a i)) ⊆ W.filter (A (a i)) ∪ N := by
      intro y hy
      obtain ⟨m,e⟩ := mem_filter.mp hy
      by_cases z : y ∈ W
      · exact mem_union_left _ (mem_filter.mpr ⟨z,e⟩)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i,hi,mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,z⟩,e⟩⟩)
    have := (card_le_card s).trans (card_union_le _ _)
    have := (deg i).resolve_right (fun e => fast ⟨i,hi,e⟩)
    omega
  change Y.card ≤ N.card
  by_cases q : Q.Nonempty
  · have v : Q ⊆ P := inter_subset_left
    have p : Q ⊆ W := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
      exact inside i
    have b (x) (hx : x ∈ Q) : ∃ y ∈ W, y ∉ Q ∧ A y x := by
      obtain ⟨y,h,n,e⟩ := pred x (v hx)
      exact ⟨y,h,fun g => n (v g),e⟩
    obtain ⟨x,hx,c⟩ := savedPair ori p q b
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    have := pay i hi
    have m := card_le_univ Y
    omega
  have pq : Q.card = 0 := Nat.eq_zero_of_not_pos (fun h => q (card_pos.mp h))
  have pp := card_pos.mpr special
  by_cases z : Y.Nonempty
  · obtain ⟨i,hi⟩ := z
    have h : (W.filter (A (a i))).card < W.card :=
      card_lt_card ⟨filter_subset _ _,fun t =>
        have e := (mem_filter.mp (t (inside i))).2
        ori _ _ e e⟩
    have := pay i hi
    omega
  exact (Nat.eq_zero_of_not_pos (fun h => z (card_pos.mp h))).le.trans (Nat.zero_le _)

end Partial
variable {I M : Finset (Fin k)}
set_option maxHeartbeats 1800000 in
theorem pinMany (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (ci : Closed T r I) (mark : Marks T J I M)
    (om : l ∈ J \ I) (fit : Fits A T (J.erase l) S f)
    (no : ¬ ∃ g, Fits A T J S g) :
    ∃ x ∈ I.image f, (∃ m ∈ I, ∃ j ∈ J \ I, T.Adj m j ∧ f m = x) ∧
      (S.filter (A x)).card + 3 + M.card/2 ≤ J.card ∧
      ∀ y ∈ S, A x y → y ∈ (J.erase l).image f := by
  by_contra noPin
  apply no
  have small : I ⊆ J.erase l := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp om).2 (e ▸ hi),mark.1.1 hi⟩
  have reduced : Fits A T I S f := ⟨fun _ h => fit.1 (small h),
    fun _ h _ m => fit.2.1 (small h) (small m),fun _ h _ m => fit.2.2 _ (small h) _ (small m)⟩
  obtain ⟨incl,live,mn,ms,role⟩ := mark
  obtain ⟨toS,inj,arc⟩ := reduced
  let L := J \ I
  let U := ↥L
  have parent (i : U) : ∃ p ∈ I, T.Adj p i.val := by
    have v := mem_sdiff.mp i.property
    have ne : i.val ≠ r := by
      intro eq
      exact v.2 (eq.symm ▸ ci.1)
    obtain ⟨p,_,e⟩ := (root i.val).cases_tail.resolve_left ne
    exact ⟨p,live _ _ (cl.2 _ _ e v.1) v.1 e,e⟩
  choose p pi pe using parent
  let a (i : U) := f (p i)
  let W := I.image f
  let P := M.image f
  have inside (i) : a i ∈ W := mem_image_of_mem _ (pi i)
  have sub : P ⊆ univ.image a := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := (role m hm).1
    let i : U := ⟨j,hj⟩
    have eq := (OutwardChain.parents tree root).2 _ _ _ (pe i) e
    exact mem_image.mpr ⟨i,mem_univ _,congrArg f eq⟩
  have pred (x) (hx : x ∈ P) : ∃ v ∈ W, v ∉ P ∧ A v x := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,n,e⟩ := (role m hm).2
    refine ⟨f q,mem_image_of_mem _ hq,?_,arc _ hq _ (ms hm) e⟩
    intro h
    obtain ⟨u,hu,eq⟩ := mem_image.mp h
    exact n ((inj (ms hu) hq eq) ▸ hu)
  have sizeW : W.card = I.card := card_image_iff.mpr inj
  have sizeP : P.card = M.card := card_image_iff.mpr (fun _ h _ g => inj (ms h) (ms g))
  have sizeL : Fintype.card U = (J \ I).card := Fintype.card_coe L
  have total : W.card + Fintype.card U = J.card := by
    rw [sizeW,sizeL,add_comm]
    exact card_sdiff_add_card_eq_card incl.1
  let B := (J.erase l).image f
  have fixed : W ⊆ B := image_mono f small
  have price (i : U) : W.card + Fintype.card U ≤ (S.filter (A (a i))).card + 2 + P.card/2 ∨
      ∃ v ∈ S, v ∉ B ∧ A (a i) v := by
    rw [total,sizeP]
    by_cases h : J.card ≤ (S.filter (A (a i))).card + 2 + M.card/2
    · exact .inl h
    right
    by_contra! none
    exact noPin ⟨a i,inside _,⟨p i,pi _,i.val,i.property,pe _,rfl⟩,by omega,
      fun y hy e => by by_contra m;exact none _ hy m e⟩
  let miss : U := ⟨l,om⟩
  have outside (i : U) (n : i ≠ miss) : i.val ∈ J.erase l :=
    mem_erase.mpr ⟨fun e => n (Subtype.ext e),(mem_sdiff.mp i.2).1⟩
  have part (i : U) (n : i ≠ miss) : f i.val ∈ (S \ W).filter (A (a i)) ∧ f i.val ∈ B := by
    have t := outside i n
    refine ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨fit.1 t,?_⟩,fit.2.2 _ (small (pi i)) _ t (pe i)⟩,
      mem_image_of_mem _ t⟩
    intro z
    obtain ⟨j,hj,eq⟩ := mem_image.mp z
    exact (mem_sdiff.mp i.2).2 (fit.2.1 (small hj) t eq ▸ hj)
  obtain ⟨g,gi,ga⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp
    (partialHall ori inside sub pred (mn.image _) {miss} (fun i => f i.val) fixed
      (fun i h => part i (by simpa using h))
      (fun i j hi hj e => Subtype.ext (fit.2.1 (outside i (by simpa using hi))
        (outside j (by simpa using hj)) e))
      (fun i => (price i).imp_right fun ⟨v,m,n,e⟩ => by
        rw [card_singleton];exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,n⟩,e⟩⟩))
  have apart (i : U) (j) (hj : j ∈ I) : g i ≠ f j := by
    intro eq
    exact (mem_sdiff.mp (mem_filter.mp (ga i)).1).2 (mem_image.mpr ⟨j,hj,eq.symm⟩)
  let h (i : Fin k) := if hi : i ∈ L then g ⟨i,hi⟩ else f i
  have alt (i) (hi : i ∈ J) (n : i ∉ L) : i ∈ I := by
    by_contra a'
    exact n (mem_sdiff.mpr ⟨hi,a'⟩)
  refine ⟨h,?_,?_,?_⟩
  · intro i hi
    unfold h
    split
    next m => exact (mem_sdiff.mp (mem_filter.mp (ga ⟨i,m⟩)).1).1
    next n => exact toS (alt i hi n)
  · intro i hi j hj eq
    unfold h at eq
    split_ifs at eq with t u u
    · exact congrArg Subtype.val (gi eq)
    · exact (apart _ j (alt _ hj u) eq).elim
    · exact (apart _ i (alt _ hi t) eq.symm).elim
    exact inj (alt _ hi t) (alt _ hj u) eq
  intro i hi j hj e
  have mi := live _ _ hi hj e
  have ni : i ∉ L := fun z => (mem_sdiff.mp z).2 mi
  unfold h
  rw [dif_neg ni]
  split
  next m =>
    let u : U := ⟨j,m⟩
    have eq := (OutwardChain.parents tree root).2 _ _ _ e (pe u)
    rw [eq]
    exact (mem_filter.mp (ga u)).2
  next n => exact arc _ mi _ (alt _ hj n) e


set_option maxHeartbeats 1800000 in
theorem stagedFill (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (ci : Closed T r I) (mark : Marks T J I M)
    (om : D ⊆ J \ I) (fit : Fits A T (J \ D) (S \ C) f)
    (save : Reserve A S C J.card M.card D.card) : ∃ g, Fits A T J S g := by
  have small : I ⊆ J \ D := fun x hx => mem_sdiff.mpr
    ⟨mark.1.1 hx,fun m => (mem_sdiff.mp (om m)).2 hx⟩
  have reduced : Fits A T I S f := ⟨fun _ h => (mem_sdiff.mp (fit.1 (small h))).1,
    fun _ h _ m => fit.2.1 (small h) (small m),fun _ h _ m => fit.2.2 _ (small h) _ (small m)⟩
  obtain ⟨incl,live,mn,ms,role⟩ := mark
  obtain ⟨toS,inj,arc⟩ := reduced
  let L := J \ I
  let U := ↥L
  have parent (i : U) : ∃ p ∈ I, T.Adj p i.val := by
    have v := mem_sdiff.mp i.property
    have ne : i.val ≠ r := by
      intro eq
      exact v.2 (eq.symm ▸ ci.1)
    obtain ⟨p,_,e⟩ := (root i.val).cases_tail.resolve_left ne
    exact ⟨p,live _ _ (cl.2 _ _ e v.1) v.1 e,e⟩
  choose p pi pe using parent
  let a (i : U) := f (p i)
  let W := I.image f
  let P := M.image f
  have inside (i) : a i ∈ W := mem_image_of_mem _ (pi i)
  have sub : P ⊆ univ.image a := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := (role m hm).1
    let i : U := ⟨j,hj⟩
    have eq := (OutwardChain.parents tree root).2 _ _ _ (pe i) e
    exact mem_image.mpr ⟨i,mem_univ _,congrArg f eq⟩
  have pred (x) (hx : x ∈ P) : ∃ v ∈ W, v ∉ P ∧ A v x := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,n,e⟩ := (role m hm).2
    refine ⟨f q,mem_image_of_mem _ hq,?_,arc _ hq _ (ms hm) e⟩
    intro h
    obtain ⟨u,hu,eq⟩ := mem_image.mp h
    exact n ((inj (ms hu) hq eq) ▸ hu)
  have sizeW : W.card = I.card := card_image_iff.mpr inj
  have sizeP : P.card = M.card := card_image_iff.mpr (fun _ h _ g => inj (ms h) (ms g))
  have sizeL : Fintype.card U = (J \ I).card := Fintype.card_coe L
  have total : W.card + Fintype.card U = J.card := by
    rw [sizeW,sizeL,add_comm]
    exact card_sdiff_add_card_eq_card incl.1
  let B := (J \ D).image f
  have fixed : W ⊆ B := image_mono f small
  let miss := (univ : Finset U).filter fun i => i.val ∈ D
  have count : miss.card ≤ D.card := card_le_card_of_injOn Subtype.val
    (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ _ => Subtype.ext)
  have price (i : U) : W.card + Fintype.card U ≤ (S.filter (A (a i))).card + 2 + P.card/2 ∨
      miss.card ≤ ((S \ B).filter (A (a i))).card := by
    rw [total,sizeP]
    rcases save.2 _ (fit.1 (small (pi i))) with h|h
    · exact .inl h
    right
    apply (count.trans h).trans
    apply card_le_card (filter_subset_filter _ _)
    intro y hy
    obtain ⟨sy,cy⟩ := mem_inter.mp hy
    refine mem_sdiff.mpr ⟨sy,?_⟩
    intro z
    obtain ⟨u,hu,rfl⟩ := mem_image.mp z
    exact (mem_sdiff.mp (fit.1 hu)).2 cy
  have outside (i : U) (n : i ∉ miss) : i.val ∈ J \ D :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp i.2).1,fun e => n (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
  have part (i : U) (n : i ∉ miss) : f i.val ∈ (S \ W).filter (A (a i)) ∧ f i.val ∈ B := by
    have t := outside i n
    refine ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (fit.1 t)).1,?_⟩,fit.2.2 _ (small (pi i)) _ t (pe i)⟩,
      mem_image_of_mem _ t⟩
    intro z
    obtain ⟨j,hj,eq⟩ := mem_image.mp z
    exact (mem_sdiff.mp i.2).2 (fit.2.1 (small hj) t eq ▸ hj)
  obtain ⟨g,gi,ga⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp
    (partialHall ori inside sub pred (mn.image _) miss (fun i => f i.val) fixed part
      (fun i j hi hj e => Subtype.ext (fit.2.1 (outside i hi) (outside j hj) e)) price)
  have apart (i : U) (j) (hj : j ∈ I) : g i ≠ f j := by
    intro eq
    exact (mem_sdiff.mp (mem_filter.mp (ga i)).1).2 (mem_image.mpr ⟨j,hj,eq.symm⟩)
  let h (i : Fin k) := if hi : i ∈ L then g ⟨i,hi⟩ else f i
  have alt (i) (hi : i ∈ J) (n : i ∉ L) : i ∈ I := by
    by_contra a'
    exact n (mem_sdiff.mpr ⟨hi,a'⟩)
  refine ⟨h,?_,?_,?_⟩
  · intro i hi
    unfold h
    split
    next m => exact (mem_sdiff.mp (mem_filter.mp (ga ⟨i,m⟩)).1).1
    next n => exact toS (alt i hi n)
  · intro i hi j hj eq
    unfold h at eq
    split_ifs at eq with t u u
    · exact congrArg Subtype.val (gi eq)
    · exact (apart _ j (alt _ hj u) eq).elim
    · exact (apart _ i (alt _ hi t) eq.symm).elim
    exact inj (alt _ hi t) (alt _ hj u) eq
  intro i hi j hj e
  have mi := live _ _ hi hj e
  have ni : i ∉ L := fun z => (mem_sdiff.mp z).2 mi
  unfold h
  rw [dif_neg ni]
  split
  next m =>
    let u : U := ⟨j,m⟩
    have eq := (OutwardChain.parents tree root).2 _ _ _ e (pe u)
    rw [eq]
    exact (mem_filter.mp (ga u)).2
  next n => exact arc _ mi _ (alt _ hj n) e



def AllStages (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k)
    (J : Finset (Fin k)) (S : Finset V) :=
  ∀ I M, Closed T r I → Marks T J I M → ∀ D ⊆ J \ I, D.Nonempty → ∀ C ⊆ S,
    ¬ Reserve A S C J.card M.card D.card

theorem noStage (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (w : Wide A T r J S) (no : ¬ ∃ g, Fits A T J S g) : AllStages A T r J S := by
  intro I M ci mark D om ne C cs save
  have sub : I ⊆ J \ D := fun x hx => mem_sdiff.mpr
    ⟨mark.1.1 hx,fun m => (mem_sdiff.mp (om m)).2 hx⟩
  have cl : Closed T r (J \ D) := by
    refine ⟨sub ci.1,?_⟩
    intro i j e m
    have h := (mem_sdiff.mp m).1
    exact sub (mark.2.1 i j (w.1.1.2 i j e h) h e)
  obtain ⟨x,hx⟩ := ne
  have lt : J \ D ⊂ J :=
    ⟨sdiff_subset,fun g => (mem_sdiff.mp (g (mem_sdiff.mp (om hx)).1)).2 hx⟩
  have two : 2 ≤ I.card := by
    obtain ⟨m,hm⟩ := mark.2.2.1
    obtain ⟨q,hq,n,_⟩ := (mark.2.2.2.2 m hm).2
    exact one_lt_card.mpr ⟨q,hq,m,mark.2.2.2.1 hm,fun e => n (e.symm ▸ hm)⟩
  have big : ¬ Paint A (S \ C) (2*(J \ D).card-3) := by
    intro h
    have small := card_le_card sub
    have count := card_sdiff_add_card_eq_card (show D ⊆ J from om.trans sdiff_subset)
    have eq : 2*D.card+(2*(J \ D).card-3) = 2*J.card-3 := by omega
    exact w.1.2.2.1.1 (eq ▸ splitColors save.1 h)
  obtain ⟨g,hg⟩ := w.1.2.2.2.1 _ lt cl _ sdiff_subset big
  exact no (stagedFill ori tree root w.1.1 ci mark om hg save)

section Partial
variable {E : Type} [Fintype E] {a : E → V}

set_option maxHeartbeats 1200000 in
theorem insideHall (ori : ∀ x y, A x y → ¬ A y x)
    (inside : ∀ i, a i ∈ W) (sub : P ⊆ univ.image a)
    (pred : ∀ x ∈ P, ∃ v ∈ W, v ∉ P ∧ A v x)
    (closed : ∀ x ∈ P ∩ C, ∀ y ∈ P, A x y → y ∈ C)
    (missing : Finset E) (g : E → V) (fixed : W ⊆ U)
    (part : ∀ i, i ∉ missing → g i ∈ (S \ W).filter (A (a i)) ∧ g i ∈ U)
    (inj : ∀ i j, i ∉ missing → j ∉ missing → g i = g j → i = j)
    (start : ∀ i ∈ missing, a i ∈ P ∩ C)
    (deg : ∀ i, a i ∈ P ∩ C → W.card + Fintype.card E ≤ (S.filter (A (a i))).card + 2 + P.card/2 ∨
      missing.card ≤ ((S \ U).filter (A (a i))).card) :
    ∀ Y : Finset E, Y.card ≤ (Y.biUnion fun i => (S \ W).filter (A (a i))).card := by
  intro Y
  let N := Y.biUnion fun i => (S \ W).filter (A (a i))
  let Q := P ∩ Y.image a
  have many : P.card + Y.card ≤ Q.card + Fintype.card E := by
    have small : P \ Q ⊆ (univ \ Y).image a := by
      intro x hx
      obtain ⟨m,n⟩ := mem_sdiff.mp hx
      obtain ⟨i,h,rfl⟩ := mem_image.mp (sub m)
      exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨h,fun t => n
        (mem_inter.mpr ⟨m,mem_image_of_mem _ t⟩)⟩,rfl⟩
    have a₁ := (card_le_card small).trans card_image_le
    have a₂ := card_sdiff_add_card_eq_card (show Q ⊆ P from inter_subset_left)
    have a₃ := card_sdiff_add_card_eq_card (subset_univ Y)
    rw [card_univ] at a₃
    omega
  by_cases fast : ∃ i ∈ Y, missing.card ≤ ((S \ U).filter (A (a i))).card
  · obtain ⟨i,h,large⟩ := fast
    let Z := (S \ U).filter (A (a i))
    have mem : Z ⊆ N := by
      intro y hy
      obtain ⟨m,b⟩ := mem_filter.mp hy
      obtain ⟨v,u⟩ := mem_sdiff.mp m
      exact mem_biUnion.mpr ⟨i,h,mem_filter.mpr ⟨mem_sdiff.mpr ⟨v,fun t => u (fixed t)⟩,b⟩⟩
    have ss : (Y \ missing).image g ⊆ N \ Z := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨z,n⟩ := mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,z,(part j n).1⟩,fun e =>
        (mem_sdiff.mp (mem_filter.mp e).1).2 (part j n).2⟩
    have u := card_le_card ss
    rw [card_image_of_injOn (fun i hi j hj => inj i j (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)] at u
    change Y.card ≤ N.card
    change missing.card ≤ Z.card at large
    have a₁ := card_sdiff_add_card_eq_card mem
    have a₂ := card_sdiff_add_card_inter Y missing
    have a₃ := card_le_card (show Y ∩ missing ⊆ missing from inter_subset_right)
    omega
  have pay (i) (hi : i ∈ Y) (loc : a i ∈ P ∩ C) :
      W.card + Fintype.card E ≤ (W.filter (A (a i))).card + N.card + 2 + P.card/2 := by
    have s : S.filter (A (a i)) ⊆ W.filter (A (a i)) ∪ N := by
      intro y hy
      obtain ⟨m,e⟩ := mem_filter.mp hy
      by_cases z : y ∈ W
      · exact mem_union_left _ (mem_filter.mpr ⟨z,e⟩)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i,hi,mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,z⟩,e⟩⟩)
    have := (card_le_card s).trans (card_union_le _ _)
    have := (deg i loc).resolve_right (fun e => fast ⟨i,hi,e⟩)
    omega
  change Y.card ≤ N.card
  by_cases hit : ∃ i ∈ Y, i ∈ missing
  · obtain ⟨j,hj,z⟩ := hit
    let X := Q ∩ C
    let O := Q \ C
    have ne : X.Nonempty := ⟨a j,mem_inter.mpr ⟨mem_inter.mpr
      ⟨(mem_inter.mp (start j z)).1,mem_image_of_mem _ hj⟩,(mem_inter.mp (start j z)).2⟩⟩
    have qw : Q ⊆ W := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp hv).2
      exact inside _
    have subX : X ⊆ W \ O := by
      intro x hx
      obtain ⟨t,b⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨qw t,fun h => (mem_sdiff.mp h).2 b⟩
    have b (x) (hx : x ∈ X) : ∃ y ∈ W \ O, y ∉ X ∧ A y x := by
      obtain ⟨y,h,n,e⟩ := pred x (mem_inter.mp (mem_inter.mp hx).1).1
      exact ⟨y,mem_sdiff.mpr ⟨h,fun u => n (mem_inter.mp (mem_sdiff.mp u).1).1⟩,
        fun g => n (mem_inter.mp (mem_inter.mp g).1).1,e⟩
    obtain ⟨x,hx,c⟩ := savedPair ori subX ne b
    obtain ⟨hQ,hC⟩ := mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hQ).2
    have pc := mem_inter.mpr ⟨(mem_inter.mp hQ).1,hC⟩
    have le : W.filter (A (a i)) ⊆ (W \ O).filter (A (a i)) := by
      intro v hv
      obtain ⟨mw,e⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mw,fun h => (mem_sdiff.mp h).2
        (closed _ pc _ (mem_inter.mp (mem_sdiff.mp h).1).1 e)⟩,e⟩
    have pay' := pay i hi pc
    have small := card_le_card le
    have tot : O.card + X.card = Q.card := card_sdiff_add_card_inter Q C
    have budget := card_sdiff_add_card_eq_card (show O ⊆ W from sdiff_subset.trans qw)
    have := card_le_univ Y
    omega
  have bound : Y.image g ⊆ N := by
    intro v hv
    obtain ⟨i,h,rfl⟩ := mem_image.mp hv
    exact mem_biUnion.mpr ⟨i,h,(part i (fun t => hit ⟨i,h,t⟩)).1⟩
  have b := card_le_card bound
  rwa [card_image_of_injOn (fun i hi j hj => inj i j (fun h => hit ⟨i,hi,h⟩)
    (fun h => hit ⟨j,hj,h⟩))] at b

end Partial

set_option maxHeartbeats 1800000 in
theorem pinLocal (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (ci : Closed T r I) (mark : Marks T J I M)
    (om : l ∈ J \ I) (fit : Fits A T (J.erase l) S f)
    (bud : Bud T J l p) (marked : p ∈ M) (activeP : f p ∈ C)
    (closed : ∀ x ∈ M.image f ∩ C, ∀ y ∈ M.image f, A x y → y ∈ C)
    (no : ¬ ∃ g, Fits A T J S g) :
    ∃ x ∈ M.image f ∩ C, (∃ m ∈ I, ∃ j ∈ J \ I, T.Adj m j ∧ f m = x) ∧
      (S.filter (A x)).card + 3 + M.card/2 ≤ J.card ∧
      ∀ y ∈ S, A x y → y ∈ (J.erase l).image f := by
  by_contra noPin
  apply no
  have small : I ⊆ J.erase l := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp om).2 (e ▸ hi),mark.1.1 hi⟩
  have reduced : Fits A T I S f := ⟨fun _ h => fit.1 (small h),
    fun _ h _ m => fit.2.1 (small h) (small m),fun _ h _ m => fit.2.2 _ (small h) _ (small m)⟩
  obtain ⟨incl,live,mn,ms,role⟩ := mark
  obtain ⟨toS,inj,arc⟩ := reduced
  let L := J \ I
  let U := ↥L
  have parent (i : U) : ∃ p ∈ I, T.Adj p i.val := by
    have v := mem_sdiff.mp i.property
    have ne : i.val ≠ r := by
      intro eq
      exact v.2 (eq.symm ▸ ci.1)
    obtain ⟨p,_,e⟩ := (root i.val).cases_tail.resolve_left ne
    exact ⟨p,live _ _ (cl.2 _ _ e v.1) v.1 e,e⟩
  choose p_1 pi pe using parent
  let a (i : U) := f (p_1 i)
  let W := I.image f
  let P := M.image f
  have inside (i) : a i ∈ W := mem_image_of_mem _ (pi i)
  have sub : P ⊆ univ.image a := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := (role m hm).1
    let i : U := ⟨j,hj⟩
    have eq := (OutwardChain.parents tree root).2 _ _ _ (pe i) e
    exact mem_image.mpr ⟨i,mem_univ _,congrArg f eq⟩
  have pred (x) (hx : x ∈ P) : ∃ v ∈ W, v ∉ P ∧ A v x := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,n,e⟩ := (role m hm).2
    refine ⟨f q,mem_image_of_mem _ hq,?_,arc _ hq _ (ms hm) e⟩
    intro h
    obtain ⟨u,hu,eq⟩ := mem_image.mp h
    exact n ((inj (ms hu) hq eq) ▸ hu)
  have sizeW : W.card = I.card := card_image_iff.mpr inj
  have sizeP : P.card = M.card := card_image_iff.mpr (fun _ h _ g => inj (ms h) (ms g))
  have sizeL : Fintype.card U = (J \ I).card := Fintype.card_coe L
  have total : W.card + Fintype.card U = J.card := by
    rw [sizeW,sizeL,add_comm]
    exact card_sdiff_add_card_eq_card incl.1
  let B := (J.erase l).image f
  have fixed : W ⊆ B := image_mono f small
  have price (i : U) (mc : a i ∈ P ∩ C) : W.card + Fintype.card U ≤ (S.filter (A (a i))).card + 2 + P.card/2 ∨
      ∃ v ∈ S, v ∉ B ∧ A (a i) v := by
    rw [total,sizeP]
    by_cases h : J.card ≤ (S.filter (A (a i))).card + 2 + M.card/2
    · exact .inl h
    right
    by_contra! none
    exact noPin ⟨a i,mc,⟨p_1 i,pi _,i.val,i.property,pe _,rfl⟩,by omega,
      fun y hy e => by by_contra m;exact none _ hy m e⟩
  let miss : U := ⟨l,om⟩
  have outside (i : U) (n : i ≠ miss) : i.val ∈ J.erase l :=
    mem_erase.mpr ⟨fun e => n (Subtype.ext e),(mem_sdiff.mp i.2).1⟩
  have part (i : U) (n : i ≠ miss) : f i.val ∈ (S \ W).filter (A (a i)) ∧ f i.val ∈ B := by
    have t := outside i n
    refine ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨fit.1 t,?_⟩,fit.2.2 _ (small (pi i)) _ t (pe i)⟩,
      mem_image_of_mem _ t⟩
    intro z
    obtain ⟨j,hj,eq⟩ := mem_image.mp z
    exact (mem_sdiff.mp i.2).2 (fit.2.1 (small hj) t eq ▸ hj)
  obtain ⟨g,gi,ga⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp
    (insideHall ori inside sub pred closed {miss} (fun i => f i.val) fixed
      (fun i h => part i (by simpa using h))
      (fun i j hi hj e => Subtype.ext (fit.2.1 (outside i (by simpa using hi))
        (outside j (by simpa using hj)) e))
      (by
        intro i hi
        have eq := mem_singleton.mp hi
        subst i
        have v : p_1 miss = p := (OutwardChain.parents tree root).2 _ _ _ (pe miss) bud.2.2.1
        exact mem_inter.mpr ⟨mem_image.mpr ⟨p,marked,(congrArg f v).symm⟩,by
          change f (p_1 miss) ∈ C
          rwa [v]⟩)
      (fun i h => (price i h).imp_right fun ⟨v,m,n,e⟩ => by
        rw [card_singleton];exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,n⟩,e⟩⟩))
  have apart (i : U) (j) (hj : j ∈ I) : g i ≠ f j := by
    intro eq
    exact (mem_sdiff.mp (mem_filter.mp (ga i)).1).2 (mem_image.mpr ⟨j,hj,eq.symm⟩)
  let h (i : Fin k) := if hi : i ∈ L then g ⟨i,hi⟩ else f i
  have alt (i) (hi : i ∈ J) (n : i ∉ L) : i ∈ I := by
    by_contra a'
    exact n (mem_sdiff.mpr ⟨hi,a'⟩)
  refine ⟨h,?_,?_,?_⟩
  · intro i hi
    unfold h
    split
    next m => exact (mem_sdiff.mp (mem_filter.mp (ga ⟨i,m⟩)).1).1
    next n => exact toS (alt i hi n)
  · intro i hi j hj eq
    unfold h at eq
    split_ifs at eq with t u u
    · exact congrArg Subtype.val (gi eq)
    · exact (apart _ j (alt _ hj u) eq).elim
    · exact (apart _ i (alt _ hi t) eq.symm).elim
    exact inj (alt _ hi t) (alt _ hj u) eq
  intro i hi j hj e
  have mi := live _ _ hi hj e
  have ni : i ∉ L := fun z => (mem_sdiff.mp z).2 mi
  unfold h
  rw [dif_neg ni]
  split
  next m =>
    let u : U := ⟨j,m⟩
    have eq := (OutwardChain.parents tree root).2 _ _ _ e (pe u)
    rw [eq]
    exact (mem_filter.mp (ga u)).2
  next n => exact arc _ mi _ (alt _ hj n) e


def MarkedWitness (A : V → V → Prop) (T : Digraph (Fin k)) (J I : Finset (Fin k))
    (S : Finset V) (l : Fin k) (x : V) (W : Finset V) :=
  ∃ f, Fits A T (J.erase l) S f ∧ W = (J.erase l).image f ∧
    ∃ m ∈ I, ∃ j ∈ J \ I, T.Adj m j ∧ f m = x

theorem markForces (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (w : Wide A T r J S) (ci : Closed T r I) (mark : Marks T J I M)
    (om : l ∈ J \ I) (no : ¬ ∃ g, Fits A T J S g)
    {z : V} (c : Copies A T (J.erase l) S p z W) :
    ∃ y, Pinned A S (lowSet A S J.card M.card) y W ∧ MarkedWitness A T J I S l y W := by
  obtain ⟨g,fit,_,rfl⟩ := c
  obtain ⟨y,m,h,d,e⟩ := pinMany ori tree root w.1.1 ci mark om fit no
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  have a : i ∈ J.erase l := mem_erase.mpr
    ⟨fun t => (mem_sdiff.mp om).2 (t ▸ hi),mark.1.1 hi⟩
  exact ⟨g i,⟨mem_filter.mpr ⟨fit.1 a,by omega⟩,mem_image_of_mem _ a,e⟩,g,fit,rfl,h⟩

theorem markCore (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (w : Wide A T r J S) (ci : Closed T r I) (mark : Marks T J I M)
    (om : l ∈ J \ I) (bud : Bud T J l p) (no : ¬ ∃ g, Fits A T J S g) :
    ∃ U, Obstruction A (fun y Z => Pinned A S (lowSet A S J.card M.card) y Z ∧
      MarkedWitness A T J I S l y Z) (lowSet A S J.card M.card) U := by
  have s : lowSet A S J.card M.card ⊆ S := filter_subset _ _
  have bad := avoidTwo tree root w.1.1 bud w.1.2.1 w.1.2.2.1.1 w.1.2.2.2.1
  exact witnesses ori (noBlockPinned s bad (fun _ _ _ => markForces ori tree root w ci mark om no))
    (fun _ _ _ m => ⟨m.1.2.1,fun _ h => m.1.2.2 _ (s h)⟩)

theorem closedLow (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (w : Wide A T r J S) (pair : ApartBuds T J l p t q) (no : ¬ ∃ g, Fits A T J S g)
    (term : TerminalSet A S (active (Copies A T (J.erase l) S p) S)) :
    ¬ Paint A (active (Copies A T (J.erase l) S p) S ∩ lowSet A S J.card 2) 3 := by
  obtain ⟨U,o⟩ := pinnedCore ori tree root w pair no
  have sub : U ⊆ active (Copies A T (J.erase l) S p) S ∩ lowSet A S J.card 2 := by
    intro y hy
    obtain ⟨s,low,h⟩ := mem_filter.mp (o.1 hy)
    refine mem_inter.mpr ⟨?_,mem_filter.mpr ⟨s,by omega⟩⟩
    rcases h with a|⟨_,x,b,e,_⟩
    · exact a
    exact term _ b _ s e
  rintro ⟨g,b,h⟩
  exact fourSupport o ⟨g,fun _ m => b _ (sub m),fun _ m _ n => h _ (sub m) _ (sub n)⟩

def LocalCores (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k)
    (J : Finset (Fin k)) (S : Finset V) :=
  ∀ I M, Closed T r I → Marks T J I M → ∀ l ∈ J \ I, ∀ p ∈ M, Bud T J l p →
    ∀ C, active (Copies A T (J.erase l) S p) S ⊆ C → TerminalSet A S C →
    ∃ U, Obstruction A (fun y Z => Pinned A S (C ∩ lowSet A S J.card M.card) y Z ∧
      MarkedWitness A T J I S l y Z) (C ∩ lowSet A S J.card M.card) U

theorem localCores (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (w : Wide A T r J S) (no : ¬ ∃ g, Fits A T J S g) : LocalCores A T r J S := by
  intro I M ci mark l om p marked bud C sub term
  have s : C ∩ lowSet A S J.card M.card ⊆ S := inter_subset_right.trans (filter_subset _ _)
  have bad := avoidTwo tree root w.1.1 bud w.1.2.1 w.1.2.2.1.1 w.1.2.2.2.1
  refine witnesses ori (noBlockPinned s bad ?_)
    (fun _ _ _ m => ⟨m.1.2.1,fun _ h => m.1.2.2 _ (s h)⟩)
  rintro x hx Z c
  have ac := sub (activeMem hx c)
  obtain ⟨g,fit,rfl,rfl⟩ := c
  have small : M ⊆ J.erase l := by
    intro i hi
    have t := mark.2.2.2.1 hi
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp om).2 (e ▸ t),mark.1.1 t⟩
  have incl : M.image g ⊆ S := by
    intro z hz
    obtain ⟨i,m,rfl⟩ := mem_image.mp hz
    exact fit.1 (small m)
  obtain ⟨y,m,h,d,e⟩ := pinLocal ori tree root w.1.1 ci mark om fit bud marked ac
    (fun i mi j mj => term i (mem_inter.mp mi).2 j (incl mj)) no
  have mc := mem_inter.mp m
  exact ⟨y,⟨mem_inter.mpr ⟨mc.2,mem_filter.mpr ⟨incl mc.1,by omega⟩⟩,
    image_mono g small mc.1,e⟩,g,fit,rfl,h⟩

theorem localFour (lc : LocalCores A T r J S)
    (ci : Closed T r I) (mark : Marks T J I M)
    (om : l ∈ J \ I) (m : p ∈ M) (bud : Bud T J l p)
    (term : TerminalSet A S (active (Copies A T (J.erase l) S p) S)) :
    ¬ Paint A (active (Copies A T (J.erase l) S p) S ∩ lowSet A S J.card M.card) 3 := by
  obtain ⟨U,o⟩ := lc _ _ ci mark _ om _ m bud _ (Subset.refl _) term
  rintro ⟨g,b,h⟩
  exact fourSupport o ⟨g,fun _ i => b _ (o.1 i),fun _ i _ j => h _ (o.1 i) _ (o.1 j)⟩

/-- Additional necessary conditions on the host. No failed extension in this definition. -/
def Narrow (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k)
    (J : Finset (Fin k)) (S : Finset V) :=
  Rings A T r J S ∧ AllStages A T r J S ∧ LocalCores A T r J S ∧
  (∀ I M, Closed T r I → Marks T J I M → ∀ l ∈ J \ I, ∀ p, Bud T J l p →
    ∃ U, Obstruction A (fun y Z => Pinned A S (lowSet A S J.card M.card) y Z ∧
      MarkedWitness A T J I S l y Z) (lowSet A S J.card M.card) U) ∧
  (∀ l p t q, ApartBuds T J l p t q →
    ∃ U, Obstruction A (fun y Z => Pinned A S (lowPair A T J S l p t q) y Z ∧
      (Copies A T (J.erase l) S p y Z ∨ Copies A T (J.erase t) S q y Z)) (lowPair A T J S l p t q) U)

theorem outsideNarrow (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (goal : ∀ J S, Narrow A T r J S → ∃ l p, Bud T J l p ∧
      External A (Copies A T (J.erase l) S p) S) : OutsideStep A T r := by
  apply outsideOfWide ori tree root
  intro J S w
  by_cases yes : ∃ g, Fits A T J S g
  · obtain ⟨b,i,h⟩ := getBud tree root w.1.1 (by have := w.1.2.1;omega)
    exact ⟨b,i,h,(outsideIff tree root w.1 h).mp yes⟩
  exact goal _ _ ⟨ringsOfFailure tree root w yes,noStage ori tree root w yes,localCores ori tree root w yes,
    fun _ _ ci m _ om _ b => markCore ori tree root w ci m om b yes,
    fun _ _ _ _ h => pinnedCore ori tree root w h yes⟩

open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
theorem colorNarrow [Fintype V] (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (step : (∀ J S, Narrow A T r J S → ∃ l p, Bud T J l p ∧ External A (Copies A T (J.erase l) S p) S))
    (fail : ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) :
    (fromRel A).chromaticNumber ≤ ((2*k-3 : ℕ) : ℕ∞) := by
  exact colorOutside ori tree root (outsideNarrow ori tree root step) fail

theorem h2Narrow (step : ∀ (n : ℕ), 2 ≤ n → ∀ (W : Type) [Fintype W] (D : W → W → Prop),
    (∀ x y, D x y → ¬ D y x) → ((2*n-2 : ℕ) : ℕ∞) ≤ (fromRel D).chromaticNumber →
    ∀ F : Digraph (Fin n), IsOrientedTree F → ∀ r, (∀ v, Relation.ReflTransGen F.Adj r v) →
    ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.ThreeSpine F → ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared D F → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch F → (∀ J S, Narrow D F r J S → ∃ l p, Bud F J l p ∧ External D (Copies D F (J.erase l) S p) S)) : H2 := by
  apply h2Outside
  intro n hn W i D ori chi F tree r root s p b
  exact outsideNarrow ori tree root (step n hn W D ori chi F tree r root s p b)

end HallColor

/- HC03. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   L818–820 from Loebl LKS-59 Hall59.lean, only the import and opening changed. -/
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace LKS.Spider
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]

def Defect59 (F : I → Finset V) (J : Finset I) : Prop :=
  (J.biUnion F).card+1=J.card ∧
  (∀ K : Finset I, K ⊂ J → K.card ≤ (K.biUnion F).card) ∧
  (∀ i ∈ J, (J.erase i).biUnion F = J.biUnion F)

theorem defect59 (F : I → Finset V) :
    (¬∃ g : I → V, Function.Injective g ∧ ∀ i, g i ∈ F i) ↔
    ∃ J : Finset I, Defect59 F J := by
  classical
  rw [←all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · intro no
    push Not at no
    let D := univ.filter fun J : Finset I => (J.biUnion F).card < J.card
    obtain ⟨B,b⟩ := no
    obtain ⟨J,jh,lo⟩ := exists_min_image D Finset.card
      ⟨B,mem_filter.mpr ⟨mem_univ _,b⟩⟩
    have lt := (mem_filter.mp jh).2
    have good (K) (ss : K ⊂ J) : K.card ≤ (K.biUnion F).card :=
      le_of_not_gt fun bad => (card_lt_card ss).not_ge (lo K (mem_filter.mpr ⟨mem_univ _,bad⟩))
    have all (i) (ij : i ∈ J) :
        (J.biUnion F).card+1=J.card ∧ (J.erase i).biUnion F = J.biUnion F := by
      have sub : (J.erase i).biUnion F ⊆ J.biUnion F := by
        intro v hv
        obtain ⟨w,wm,f⟩ := mem_biUnion.mp hv
        exact mem_biUnion.mpr ⟨w,(mem_erase.mp wm).2,f⟩
      have := card_le_card sub
      have := good _ (erase_ssubset ij)
      have := card_erase_add_one ij
      exact ⟨by omega,eq_of_subset_of_card_le sub (by omega)⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<J.card by omega)
    exact ⟨J,(all _ hi).1,good,fun i h => (all i h).2⟩
  rintro ⟨J,h,_,_⟩ hall
  have := hall J
  omega

omit [Fintype I] in
theorem double59 {F : I → Finset V} {J : Finset I} (defi : Defect59 F J)
    {v : V} (mem : v ∈ J.biUnion F) : ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ v ∈ F i ∧ v ∈ F j := by
  obtain ⟨i,im,vi⟩ := mem_biUnion.mp mem
  rw [←defi.2.2 i im] at mem
  obtain ⟨j,jm,vj⟩ := mem_biUnion.mp mem
  exact ⟨i,im,j,(mem_erase.mp jm).2,(mem_erase.mp jm).1.symm,vi,vj⟩

/-- Reroute a full matching of all but one demand through the deficient set.
Every outside demand must be served outside the entire tight union. -/
theorem locked59 {F : I → Finset V} {J : Finset I} (defi : Defect59 F J)
    {i : I} (im : i ∈ J) {g : I → V}
    (inj : Set.InjOn g ↑(univ.erase i)) (ok : ∀ j, j ≠ i → g j ∈ F j) :
    (J.erase i).image g = J.biUnion F ∧ ∀ j ∉ J, g j ∉ J.biUnion F := by
  have sub : J.erase i ⊆ univ.erase i := erase_subset_erase i (subset_univ _)
  have eq : (J.erase i).image g = J.biUnion F := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨j,jm,rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨j,(mem_erase.mp jm).2,ok j (mem_erase.mp jm).1⟩
    rw [card_image_iff.mpr (inj.mono (show (↑(J.erase i) : Set I) ⊆ ↑(univ.erase i) from sub))]
    have := card_erase_add_one im
    have := defi.1
    omega
  refine ⟨eq,fun j out m => ?_⟩
  rw [←eq] at m
  obtain ⟨l,lm,e⟩ := mem_image.mp m
  have le : l=j := inj (sub lm) (mem_erase.mpr ⟨fun h => out (h.symm ▸ im),mem_univ _⟩) e
  exact out (le ▸ (mem_erase.mp lm).2)
end LKS.Spider
namespace HallColor
open scoped Classical
open LKS.Spider
variable {V E : Type} {A : V → V → Prop} {k : ℕ} {S C K W U P Z B : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D I M J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V} {L : E → Finset V} {Q Y : Finset E}
  {a g : E → V} {u : E}
def Assign (L : E → Finset V) (Y : Finset E) (g : E → V) : Prop :=
  Set.InjOn g Y ∧ ∀ i ∈ Y, g i ∈ L i

theorem matchOn [Nonempty V] :
    (∀ R ⊆ Y, R.card ≤ (R.biUnion L).card) ↔ ∃ g, Assign L Y g := by
  constructor
  · intro h
    have room (R : Finset ↥Y) : R.card ≤ (R.biUnion fun i => L i.val).card := by
      have b := h (R.image Subtype.val) (by
        intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact i.2)
      rwa [card_image_of_injective _ Subtype.val_injective, image_biUnion] at b
    obtain ⟨m,inj,t⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp room
    let z := Classical.arbitrary V
    refine ⟨fun i => if hi : i ∈ Y then m ⟨i,hi⟩ else z,?_,?_⟩
    · intro i hi j hj e
      dsimp only at e
      change i ∈ Y at hi
      change j ∈ Y at hj
      rw [dif_pos hi,dif_pos hj] at e
      exact congrArg Subtype.val (inj e)
    intro i hi
    dsimp only
    rw [dif_pos hi]
    exact t _
  rintro ⟨m,inj,t⟩ R s
  exact card_le_card_of_injOn m (fun i hi => mem_biUnion.mpr ⟨i,hi,t i (s hi)⟩)
    (fun _ h _ j => inj (s h) (s j))

section Vacancy
variable [Fintype E]

def Vacant (L : E → Finset V) (u : E) (g : E → V) :=
  Set.InjOn g ↑(univ.erase u) ∧ ∀ i, i ≠ u → g i ∈ L i

theorem deficitOne (vac : Vacant L u g) (Y : Finset E) :
    Y.card ≤ (Y.biUnion L).card + 1 ∧ ((Y.biUnion L).card < Y.card → u ∈ Y) := by
  have s := erase_subset_erase u (subset_univ Y)
  have h : (Y.erase u).card ≤ (Y.biUnion L).card := by
    refine card_le_card_of_injOn g ?_ (fun _ i _ j => vac.1 (s i) (s j))
    intro i hi
    exact mem_biUnion.mpr ⟨i,(mem_erase.mp hi).2,vac.2 _ (mem_erase.mp hi).1⟩
  by_cases m : u ∈ Y
  · have := card_erase_add_one m
    exact ⟨by omega,fun _ => m⟩
  rw [erase_eq_of_notMem m] at h
  exact ⟨by omega,fun b => (b.not_ge h).elim⟩

theorem rotateVacancy (cut : Defect59 L Q) (vac : Vacant L u g) (v : E) :
    v ∈ Q ↔ ∃ g', Vacant L v g' ∧ (∀ j ∉ Q, g' j = g j) ∧
      (Q.erase v).image g' = (Q.erase u).image g := by
  have n := (deficitOne vac Q).2 (by have := cut.1;omega)
  constructor
  · intro hv
    have : Nonempty V := ⟨g u⟩
    obtain ⟨h,inj,ok⟩ := (matchOn (Y := Q.erase v) (L := L)).mp
      (fun _ s => cut.2.1 _ (Finset.ssubset_of_subset_of_ssubset s (erase_ssubset hv)))
    obtain ⟨eq,out⟩ := locked59 cut n vac.1 vac.2
    let b (i : E) := if i ∈ Q then h i else g i
    have incl (i : E) (m : i ∈ Q) (ne : i ≠ v) : h i ∈ Q.biUnion L :=
      mem_biUnion.mpr ⟨i,m,ok _ (mem_erase.mpr ⟨ne,m⟩)⟩
    have other (i : E) (m : i ∉ Q) : i ≠ u := fun e => m (e ▸ n)
    have alt : Vacant L v b := by
      constructor
      · intro i hi j hj e
        have ni := (mem_erase.mp hi).1
        have nj := (mem_erase.mp hj).1
        unfold b at e
        split_ifs at e with a c c
        · exact inj (mem_erase.mpr ⟨ni,a⟩) (mem_erase.mpr ⟨nj,c⟩) e
        · exact (out j c (e ▸ incl i a ni)).elim
        · exact (out i a (e.symm ▸ incl j c nj)).elim
        exact vac.1 (mem_erase.mpr ⟨other i a,mem_univ _⟩)
          (mem_erase.mpr ⟨other j c,mem_univ _⟩) e
      intro i ne
      unfold b
      split
      next m => exact ok _ (mem_erase.mpr ⟨ne,m⟩)
      next m => exact vac.2 i (other _ m)
    exact ⟨b,alt,fun _ o => if_neg o, (locked59 cut hv alt.1 alt.2).1.trans eq.symm⟩
  rintro ⟨b,h,_⟩
  exact (deficitOne h Q).2 (by have := cut.1;omega)

theorem leastDefect (cut : Defect59 L Q) (vac : Vacant L u g)
    (bad : (Y.biUnion L).card < Y.card) : Q ⊆ Y := by
  intro v hv
  obtain ⟨b,t,_⟩ := (rotateVacancy cut vac v).mp hv
  exact (deficitOne t Y).2 bad

theorem siblingsIn (cut : Defect59 L Q) (vac : Vacant L u g)
    {i j : E} (hi : i ∈ Q) (eq : L j ⊆ L i) : j ∈ Q := by
  have n := (deficitOne vac Q).2 (by have := cut.1;omega)
  by_contra o
  exact (locked59 cut n vac.1 vac.2).2 j o
    (mem_biUnion.mpr ⟨i,hi,eq (vac.2 _ (fun e => o (e ▸ n)))⟩)
end Vacancy
end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
open LKS.Spider
variable {V E : Type} {A : V → V → Prop} {k : ℕ} {S C K W U P Z B : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D I M J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V} {L : E → Finset V} {Q Y : Finset E}
  {a g : E → V} {u : E}

noncomputable def rows (A : V → V → Prop) (S Z : Finset V) (a : E → V) (i : E) :=
  (S \ Z).filter (A (a i))

theorem unionRows : Y.biUnion (rows A S Z a) =
    (Y.biUnion fun i => S.filter (A (a i))) \ Z := by
  ext x
  simp only [mem_biUnion,rows,mem_filter,mem_sdiff]
  grind

theorem costBalance (Y : Finset E) (A : V → V → Prop) (S Z W : Finset V) (a : E → V) :
    (Y.biUnion (rows A S W a)).card + (Y.biUnion (rows A S Z a) ∩ W).card =
    (Y.biUnion (rows A S Z a)).card +
    ((Y.biUnion fun i => S.filter (A (a i))) ∩ (Z \ W)).card := by
  rw [unionRows,unionRows]
  let H := Y.biUnion fun i => S.filter (A (a i))
  have e : H \ W = ((H \ Z) \ W) ∪ (H ∩ (Z \ W)) := by
    ext; simp only [mem_sdiff,mem_union,mem_inter];tauto
  have d : Disjoint ((H \ Z) \ W) (H ∩ (Z \ W)) :=
    disjoint_left.mpr fun _ i j => (mem_sdiff.mp (mem_sdiff.mp i).1).2
      (mem_sdiff.mp (mem_inter.mp j).2).1
  change (H \ W).card + _ = _
  rw [e,card_union_of_disjoint d]
  have eq := card_sdiff_add_card_inter (H \ Z) W
  unfold H at *
  omega

theorem seatChange (cut : Defect59 (rows A S Z a) Q)
    (avoid : Disjoint (Q.biUnion (rows A S Z a)) W)
    (hit : ∃ i ∈ Q, ∃ y ∈ S, A (a i) y ∧ y ∈ Z ∧ y ∉ W) :
    ∃ b, Assign (rows A S W a) Q b := by
  obtain ⟨i,hi,y,m,e,t,n⟩ := hit
  have : Nonempty V := ⟨y⟩
  apply matchOn.mp
  intro Y s
  have d : Y.biUnion (rows A S Z a) ∩ W = ∅ :=
    disjoint_iff_inter_eq_empty.mp (avoid.mono_left (biUnion_subset_biUnion_of_subset_left _ s))
  have c := costBalance Y A S Z W a
  rw [d,card_empty] at c
  by_cases eq : Q ⊆ Y
  · have p := card_pos.mpr (show ((Y.biUnion fun j => S.filter (A (a j))) ∩
        (Z \ W)).Nonempty from
      ⟨y,mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,eq hi,mem_filter.mpr ⟨m,e⟩⟩,mem_sdiff.mpr ⟨t,n⟩⟩⟩)
    have h := cut.1
    rw [Subset.antisymm eq s] at h
    omega
  have := cut.2.1 _ ⟨s,eq⟩
  omega

theorem lockedRows (A : V → V → Prop) (S Z : Finset V) {x : V} (hx : x ∈ Q.image a) :
    ∀ y ∈ S, A x y → y ∈ Z ∪ Q.biUnion (rows A S Z a) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  intro y hy e
  by_cases t : y ∈ Z
  · exact mem_union_left _ t
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,t⟩,e⟩⟩)

theorem paletteGain {n : ℕ} {x : V} {c : V → ℕ}
    (ori : ∀ x y, A x y → ¬ A y x)
    (crit : Critical A S (2*n-3)) (hx : x ∈ S) (xw : x ∈ W)
    (lock : ∀ y ∈ S, A x y → y ∈ W)
    (bd : ∀ v ∈ S.erase x, c v < 2*n-3)
    (col : ∀ i ∈ S.erase x, ∀ j ∈ S.erase x, A i j → c i ≠ c j) :
    2*n-2 ≤ W.card + (((S \ W).filter fun y => A y x).image c).card := by
  have no : ¬ Paint A (insert x (S.erase x)) (2*n-3) := by rw [insert_erase hx];exact crit.1
  have sub : range (2*n-3) ⊆ (W.erase x).image c ∪
      ((S \ W).filter fun y => A y x).image c := by
    intro a ha
    by_contra z
    apply no
    apply addColor ori bd col (mem_range.mp ha)
    intro y hy e eq
    obtain ⟨ne,sy⟩ := mem_erase.mp hy
    apply z
    by_cases m : y ∈ W
    · exact mem_union_left _ (mem_image.mpr ⟨y,mem_erase.mpr ⟨ne,m⟩,eq⟩)
    exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨sy,m⟩,e.resolve_left (fun i => m (lock _ sy i))⟩,eq⟩)
  have u := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at u
  have b : ((W.erase x).image c).card ≤ (W.erase x).card := card_image_le
  have := card_erase_add_one xw
  omega
end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
open LKS.Spider
variable {V E : Type} {A : V → V → Prop} {k : ℕ} {S C K W U P Z B : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D I M J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V} {L : E → Finset V} {Q Y : Finset E}
  {a g : E → V} {u : E}
/-- F is a set of positions releasable separately. No common move is required. -/
theorem exposedCost {F : Finset V}
    (cut : Defect59 (rows A S Z a) Q)
    (ps : P ⊆ Z) (pred : ∀ y ∈ P, ∃ v ∈ Z, v ∉ P ∧ A v y)
    (cl : ∀ x ∈ P ∩ C, ∀ y ∈ P, A x y → y ∈ C)
    (fs : F ⊆ Z \ P)
    (free : ∀ x ∈ Q.image a, ∀ y ∈ F, ¬ A x y)
    {x : V} (hx : x ∈ (P ∩ Q.image a) ∩ C)
    (ori : ∀ x y, A x y → ¬ A y x) :
    (S.filter (A x)).card + (P ∩ Q.image a).card + 1 + max 1 F.card ≤
      Z.card + Q.card + (((P ∩ Q.image a) ∩ C).filter (A x)).card := by
  let X := P ∩ Q.image a
  let B := X ∩ C
  obtain ⟨⟨px,ax⟩,cx⟩ := (show (x ∈ P ∧ x ∈ Q.image a) ∧ x ∈ C from by
    simpa only [mem_inter] using hx)
  obtain ⟨v,vz,vp,e⟩ := pred x px
  let F' := insert v F
  have big : max 1 F.card ≤ F'.card :=
    max_le (card_pos.mpr ⟨v,mem_insert_self _ _⟩) (card_le_card (subset_insert _ _))
  have ss : F' ⊆ Z \ X := by
    intro y hy
    rcases mem_insert.mp hy with rfl|m
    · exact mem_sdiff.mpr ⟨vz,fun h => vp (mem_inter.mp h).1⟩
    have t := mem_sdiff.mp (fs m)
    exact mem_sdiff.mpr ⟨t.1,fun h => t.2 (mem_inter.mp h).1⟩
  have incl : S.filter (A x) ⊆ ((Z \ X) \ F') ∪ (B.filter (A x)) ∪
      Q.biUnion (rows A S Z a) := by
    intro y hy
    obtain ⟨m,edge⟩ := mem_filter.mp hy
    rcases mem_union.mp (lockedRows A S Z ax y m edge) with s|s
    · apply mem_union_left
      by_cases b : y ∈ X
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_inter.mpr ⟨b,cl x (mem_inter.mpr ⟨px,cx⟩) _ (mem_inter.mp b).1 edge⟩,edge⟩)
      refine mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨s,b⟩,?_⟩)
      intro h
      rcases mem_insert.mp h with rfl|f
      · exact ori _ _ e edge
      exact free x ax y f edge
    exact mem_union_right _ s
  change _ + X.card + 1 + _ ≤ _ + _ + (B.filter _).card
  have h := (card_le_card incl).trans (card_union_le _ _)
  have h' := card_union_le ((Z \ X) \ F') (B.filter (A x))
  have eq := card_sdiff_add_card_eq_card ss
  have sz := card_sdiff_add_card_eq_card (show X ⊆ Z from inter_subset_left.trans ps)
  have := cut.1
  omega

/-- Count only arcs leaving the high set, using its sparsest vertex. -/
theorem strongCount (ori : ∀ x y, A x y → ¬ A y x) {c : ℕ} (s : K ⊆ B)
    (big : ∀ x ∈ K, c ≤ (B.filter (A x)).card) :
    K = ∅ ∨ K.card + 2*c < 2*B.card := by
  by_cases ne : K.Nonempty
  · obtain ⟨x,h,t⟩ := sparsePoint ori ne
    have incl : B.filter (A x) ⊆ (K.filter (A x)) ∪ (B \ K) := by
      intro y hy
      obtain ⟨b,e⟩ := mem_filter.mp hy
      by_cases m : y ∈ K
      · exact mem_union_left _ (mem_filter.mpr ⟨m,e⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨b,m⟩)
    have lo := (big x h).trans ((card_le_card incl).trans (card_union_le _ _))
    have := card_sdiff_add_card_eq_card s
    right
    omega
  exact .inl (not_nonempty_iff_eq_empty.mp ne)

theorem exposedCount [Fintype E] {F : Finset V}
    (cut : Defect59 (rows A S Z a) Q)
    (ps : P ⊆ Z) (sub : P ⊆ univ.image a)
    (pred : ∀ y ∈ P, ∃ v ∈ Z, v ∉ P ∧ A v y)
    (cl : ∀ x ∈ P ∩ C, ∀ y ∈ P, A x y → y ∈ C)
    (fs : F ⊆ Z \ P) (free : ∀ x ∈ Q.image a, ∀ y ∈ F, ¬ A x y)
    (ori : ∀ x y, A x y → ¬ A y x) (zs : Z ⊆ S) :
    let B := (P ∩ Q.image a) ∩ C
    let low := lowSet A S (Z.card + Fintype.card E) P.card
    B ⊆ low ∨ B.card + (B ∩ low).card >
      2*((P.card+1)/2 + (F.card-1) +
        (Fintype.card E - Q.card + (P ∩ Q.image a).card - P.card)) := by
  intro B low
  have small : P \ (P ∩ Q.image a) ⊆ (univ \ Q).image a := by
    intro x hx
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp (sub m)
    exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨h,fun t => n
      (mem_inter.mpr ⟨m,mem_image_of_mem _ t⟩)⟩,rfl⟩
  have h := (card_le_card small).trans card_image_le
  have eq := card_sdiff_add_card_eq_card (show P ∩ Q.image a ⊆ P from inter_subset_left)
  have e := card_sdiff_add_card_eq_card (subset_univ Q)
  rw [card_univ] at e
  let c := (P.card+1)/2 + (F.card-1) +
        (Fintype.card E - Q.card + (P ∩ Q.image a).card - P.card)
  have big (x : V) (hx : x ∈ B \ low) : c ≤ (B.filter (A x)).card := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    have d := exposedCost cut ps pred cl fs free m ori
    have nx : ¬ (S.filter (A x)).card + 2 + P.card/2 < Z.card + Fintype.card E :=
      fun t => n (mem_filter.mpr ⟨zs (ps (mem_inter.mp (mem_inter.mp m).1).1),t⟩)
    unfold c B
    omega
  rcases strongCount ori sdiff_subset big with k|k
  · exact .inl (sdiff_eq_empty_iff_subset.mp k)
  have := card_sdiff_add_card_inter B low
  right
  unfold c at k
  omega

end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
open LKS.Spider
variable {V E : Type} {A : V → V → Prop} {k : ℕ} {S C K W U P Z B : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D I M J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V} {L : E → Finset V} {Q Y : Finset E}
  {a g : E → V} {u : E}

noncomputable def weight (A : V → V → Prop) (S : Finset V) (n t : ℕ) (x : V) :=
  n - ((S.filter (A x)).card + 2 + t/2)

theorem arcBudget (ori : ∀ x y, A x y → ¬ A y x) (B : Finset V) :
    2 * (∑ x ∈ B, (B.filter (A x)).card) + B.card ≤ B.card * B.card := by
  have h (x) (hx : x ∈ B) : (B.filter ((fromRel A).Adj x)).card + 1 ≤ B.card := by
    exact card_lt_card ⟨filter_subset _ _,fun t => (mem_filter.mp (t hx)).2.ne rfl⟩
  have b := sum_le_sum h
  have a := OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees A ori B
  change (∑ x ∈ B, (B.filter ((fromRel A).Adj x)).card) =
    2 * ∑ x ∈ B, (B.filter (A x)).card at a
  simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,a] using b

theorem massBound (ori : ∀ x y, A x y → ¬ A y x) {c : ℕ} {w : V → ℕ}
    (ne : B.Nonempty) (size : B.card ≤ 2*c)
    (big : ∀ x ∈ B, c ≤ w x + (B.filter (A x)).card) :
    c ≤ ∑ x ∈ B, w x := by
  have a := arcBudget ori B
  have h := sum_le_sum big
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h
  have d := Nat.mul_le_mul_right (B.card - 1) size
  rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one] at d
  have := card_pos.mpr ne
  rw [mul_assoc,mul_comm c] at d
  have u := Nat.mul_le_mul_left c (show 1 ≤ B.card from card_pos.mpr ne)
  rw [mul_one,mul_comm c] at u
  omega

theorem markShort [Fintype E] (sub : P ⊆ univ.image a) (Q : Finset E) :
    P.card + Q.card ≤ (P ∩ Q.image a).card + Fintype.card E := by
  have small : P \ (P ∩ Q.image a) ⊆ (univ \ Q).image a := by
    intro x hx
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp (sub m)
    exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨h,fun t => n
      (mem_inter.mpr ⟨m,mem_image_of_mem _ t⟩)⟩,rfl⟩
  have h := (card_le_card small).trans card_image_le
  have eq := card_sdiff_add_card_eq_card (show P ∩ Q.image a ⊆ P from inter_subset_left)
  have e := card_sdiff_add_card_eq_card (subset_univ Q)
  rw [card_univ] at e
  omega

theorem massMarks [Fintype E] {F : Finset V}
    (cut : Defect59 (rows A S Z a) Q)
    (ps : P ⊆ Z) (sub : P ⊆ univ.image a)
    (pred : ∀ y ∈ P, ∃ v ∈ Z, v ∉ P ∧ A v y)
    (cl : ∀ x ∈ P ∩ C, ∀ y ∈ P, A x y → y ∈ C)
    (fs : F ⊆ Z \ P) (free : ∀ x ∈ Q.image a, ∀ y ∈ F, ¬ A x y)
    (ori : ∀ x y, A x y → ¬ A y x) (ne : ((P ∩ Q.image a) ∩ C).Nonempty) :
    (P.card+1)/2 + (F.card-1) +
        (Fintype.card E - Q.card + (P ∩ Q.image a).card - P.card) ≤
      ∑ x ∈ (P ∩ Q.image a) ∩ C, weight A S (Z.card + Fintype.card E) P.card x := by
  apply massBound ori ne
  · have := card_le_card (show (P ∩ Q.image a) ∩ C ⊆ P from
      inter_subset_left.trans inter_subset_left)
    omega
  intro x hx
  have := exposedCost cut ps pred cl fs free hx ori
  have := markShort sub Q
  have := card_le_univ Q
  unfold weight
  omega

theorem massRows [Fintype E] (ori : ∀ x y, A x y → ¬ A y x)
    (cut : Defect59 (rows A S Z a) Q) (inside : ∀ i, a i ∈ Z)
    (sub : P ⊆ univ.image a) (pred : ∀ y ∈ P, ∃ v ∈ Z, v ∉ P ∧ A v y) :
    (P.card+1)/2 ≤ ∑ x ∈ Q.image a, weight A S (Z.card + Fintype.card E) P.card x := by
  by_cases ne : (P ∩ Q.image a).Nonempty
  · have ps : P ⊆ Z := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hy)
      exact inside i
    have b := massMarks cut ps sub pred (C := P) (fun _ _ _ h _ => h)
      (empty_subset _) (fun _ _ _ h => (notMem_empty _ h).elim) ori
      (show ((P ∩ Q.image a) ∩ P).Nonempty from
        ne.mono (fun _ m => mem_inter.mpr ⟨m,(mem_inter.mp m).1⟩))
    exact (show (P.card+1)/2 ≤ _ from le_trans (by omega) b).trans
      (sum_le_sum_of_subset (inter_subset_left.trans inter_subset_right))
  have ma := markShort sub Q
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty] at ma
  have c := cut.1
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Q.card by omega)
  have h : S.filter (A (a i)) ⊆ Z.erase (a i) ∪ Q.biUnion (rows A S Z a) := by
    intro y hy
    obtain ⟨s,e⟩ := mem_filter.mp hy
    rcases mem_union.mp (lockedRows A S Z (mem_image_of_mem a hi) _ s e) with h|h
    · exact mem_union_left _ (mem_erase.mpr ⟨fun t => by subst y;exact ori _ _ e e,h⟩)
    exact mem_union_right _ h
  have := (card_le_card h).trans (card_union_le _ _)
  have := card_erase_add_one (inside i)
  apply le_trans _ (single_le_sum (f := weight A S (Z.card + Fintype.card E) P.card)
    (fun _ _ => Nat.zero_le _) (mem_image_of_mem a hi))
  unfold weight
  omega
end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
open LKS.Spider
variable {V E : Type} {A : V → V → Prop} {k : ℕ} {S C K W U P Z B : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D I M J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V} {L : E → Finset V} {Q Y : Finset E}
  {a g : E → V} {u : E}

def Heads (T : Digraph (Fin k)) (J I : Finset (Fin k)) (p : ↥(J \ I) → Fin k) :=
  ∀ i, p i ∈ I ∧ T.Adj (p i) i

theorem makeHeads (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (ci : Closed T r I) (mark : Marks T J I M) :
    ∃ p, Heads T J I p := by
  have parent (i : ↥(J \ I)) : ∃ p ∈ I, T.Adj p i.val := by
    have v := mem_sdiff.mp i.property
    have ne : i.val ≠ r := by
      intro eq
      exact v.2 (eq.symm ▸ ci.1)
    obtain ⟨p,_,e⟩ := (root i.val).cases_tail.resolve_left ne
    exact ⟨p,mark.2.1 _ _ (cl.2 _ _ e v.1) v.1 e,e⟩
  choose p pi pe using parent
  exact ⟨p,fun i => ⟨pi i,pe i⟩⟩

theorem markers (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (mark : Marks T J I M) (reduced : Fits A T I S f)
    {p : ↥(J \ I) → Fin k} (hd : Heads T J I p) :
    let a := f ∘ p
    let W := I.image f
    let P := M.image f
    (∀ i, a i ∈ W) ∧ P ⊆ univ.image a ∧
    (∀ x ∈ P, ∃ v ∈ W, v ∉ P ∧ A v x) ∧ P.card = M.card ∧
    W.card + Fintype.card ↥(J \ I) = J.card := by
  obtain ⟨incl,_,_,ms,role⟩ := mark
  obtain ⟨_,inj,arc⟩ := reduced
  let L := J \ I
  let U := ↥L
  have pi := fun i => (hd i).1
  have pe := fun i => (hd i).2
  let a (i : U) := f (p i)
  let W := I.image f
  let P := M.image f
  have inside (i) : a i ∈ W := mem_image_of_mem _ (pi i)
  have sub : P ⊆ univ.image a := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := (role m hm).1
    let i : U := ⟨j,hj⟩
    have eq := (OutwardChain.parents tree root).2 _ _ _ (pe i) e
    exact mem_image.mpr ⟨i,mem_univ _,congrArg f eq⟩
  have pred (x) (hx : x ∈ P) : ∃ v ∈ W, v ∉ P ∧ A v x := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,n,e⟩ := (role m hm).2
    refine ⟨f q,mem_image_of_mem _ hq,?_,arc _ hq _ (ms hm) e⟩
    intro h
    obtain ⟨u,hu,eq⟩ := mem_image.mp h
    exact n ((inj (ms hu) hq eq) ▸ hu)
  have sizeW : W.card = I.card := card_image_iff.mpr inj
  have sizeP : P.card = M.card := card_image_iff.mpr (fun _ h _ g => inj (ms h) (ms g))
  have sizeL : Fintype.card U = (J \ I).card := Fintype.card_coe L
  have total : W.card + Fintype.card U = J.card := by
    rw [sizeW,sizeL,add_comm]
    exact card_sdiff_add_card_eq_card incl.1
  exact ⟨inside,sub,pred,sizeP,total⟩

theorem vacantCut (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (mark : Marks T J I M) (reduced : Fits A T I S f)
    {p : ↥(J \ I) → Fin k} (hd : Heads T J I p)
    (no : ¬ ∃ g, Fits A T J S g) :
    ∃ Q, @Defect59 ↥(J \ I) V (fun i j => Classical.propDecidable (i = j)) _ (rows A S (I.image f) (f ∘ p)) Q := by
  apply (@defect59 ↥(J \ I) V _ (fun i j => Classical.propDecidable (i = j)) _ _).mp
  rintro ⟨g,gi,ga⟩
  apply no
  obtain ⟨_,live,_⟩ := mark
  obtain ⟨toS,inj,arc⟩ := reduced
  let L := J \ I
  let U := ↥L
  have pe := fun i => (hd i).2
  have apart (i : U) (j) (hj : j ∈ I) : g i ≠ f j := by
    intro eq
    exact (mem_sdiff.mp (mem_filter.mp (ga i)).1).2 (mem_image.mpr ⟨j,hj,eq.symm⟩)
  let h (i : Fin k) := if hi : i ∈ L then g ⟨i,hi⟩ else f i
  have alt (i) (hi : i ∈ J) (n : i ∉ L) : i ∈ I := by
    by_contra a'
    exact n (mem_sdiff.mpr ⟨hi,a'⟩)
  refine ⟨h,?_,?_,?_⟩
  · intro i hi
    unfold h
    split
    next m => exact (mem_sdiff.mp (mem_filter.mp (ga ⟨i,m⟩)).1).1
    next n => exact toS (alt i hi n)
  · intro i hi j hj eq
    unfold h at eq
    split_ifs at eq with t u u
    · exact congrArg Subtype.val (gi eq)
    · exact (apart _ j (alt _ hj u) eq).elim
    · exact (apart _ i (alt _ hi t) eq.symm).elim
    exact inj (alt _ hi t) (alt _ hj u) eq
  intro i hi j hj e
  have mi := live _ _ hi hj e
  have ni : i ∉ L := fun z => (mem_sdiff.mp z).2 mi
  unfold h
  rw [dif_neg ni]
  split
  next m =>
    let u : U := ⟨j,m⟩
    have eq := (OutwardChain.parents tree root).2 _ _ _ e (pe u)
    rw [eq]
    exact (mem_filter.mp (ga u)).2
  next n => exact arc _ mi _ (alt _ hj n) e



theorem scarcity {H : Finset E} (g : E → V) (fixed : Z ⊆ U)
    (part : ∀ i, i ∉ H → g i ∈ rows A S Z a i ∧ g i ∈ U)
    (inj : ∀ i j, i ∉ H → j ∉ H → g i = g j → i = j)
    (cut : Defect59 (rows A S Z a) Q) :
    ∀ x ∈ Q.image a, ((S \ U).filter (A x)).card < H.card := by
  intro x hx
  obtain ⟨i,h,rfl⟩ := mem_image.mp hx
  let N := Q.biUnion (rows A S Z a)
  let W := Z
  let Y := Q
  let missing := H
  let B := (S \ U).filter (A (a i))
  have mem : B ⊆ N := by
    intro y hy
    obtain ⟨m,b⟩ := mem_filter.mp hy
    obtain ⟨v,u⟩ := mem_sdiff.mp m
    exact mem_biUnion.mpr ⟨i,h,mem_filter.mpr ⟨mem_sdiff.mpr ⟨v,fun t => u (fixed t)⟩,b⟩⟩
  have ss : (Y \ missing).image g ⊆ N \ B := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨z,n⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,z,(part j n).1⟩,fun e =>
      (mem_sdiff.mp (mem_filter.mp e).1).2 (part j n).2⟩
  have u := card_le_card ss
  rw [card_image_of_injOn (fun i hi j hj => inj i j (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)] at u
  have a₁ := card_sdiff_add_card_eq_card mem
  have c : N.card + 1 = Y.card := cut.1
  have e := card_le_card (show Y ∩ missing ⊆ missing from inter_subset_right)
  change B.card < missing.card
  have := card_sdiff_add_card_inter Y missing
  unfold missing at *
  omega
end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
open LKS.Spider
variable {V E : Type} {A : V → V → Prop} {k : ℕ} {S C K W U P Z B : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D I M J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V} {L : E → Finset V} {Q Y : Finset E}
  {a g : E → V} {u : E}

noncomputable def remaining (A : V → V → Prop) (S C : Finset V) (d : ℕ) :=
  (S \ C).filter fun x => ((S ∩ C).filter (A x)).card < d

def WeightedStages (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k)
    (J : Finset (Fin k)) (S : Finset V) :=
  ∀ I M, Closed T r I → Marks T J I M → ∀ D ⊆ J \ I, D.Nonempty → ∀ C ⊆ S,
    Paint A C (2*D.card) →
    (M.card + 1)/2 ≤ ∑ x ∈ remaining A S C D.card, weight A S J.card M.card x

set_option maxHeartbeats 1200000 in
theorem weightedPartial (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (ci : Closed T r I) (mark : Marks T J I M)
    (om : D ⊆ J \ I) (fit : Fits A T (J \ D) (S \ C) f)
    (no : ¬ ∃ g, Fits A T J S g) :
    (M.card + 1)/2 ≤ ∑ x ∈ remaining A S C D.card, weight A S J.card M.card x := by
  have small : I ⊆ J \ D := fun x hx => mem_sdiff.mpr
    ⟨mark.1.1 hx,fun m => (mem_sdiff.mp (om m)).2 hx⟩
  have reduced : Fits A T I S f := ⟨fun _ h => (mem_sdiff.mp (fit.1 (small h))).1,
    fun _ h _ m => fit.2.1 (small h) (small m),fun _ h _ m => fit.2.2 _ (small h) _ (small m)⟩
  let U := ↥(J \ I)
  obtain ⟨p,hp⟩ := makeHeads root cl ci mark
  obtain ⟨inside,sub,pred,sp,sz⟩ := markers tree root mark reduced hp
  obtain ⟨Q,cut⟩ := vacantCut tree root mark reduced hp no
  have mass := massRows ori cut inside sub pred
  rw [sz,sp] at mass
  let W := I.image f
  let a := f ∘ p
  have pi := fun i => (hp i).1
  have pe := fun i => (hp i).2
  let B := (J \ D).image f
  have fixed : W ⊆ B := image_mono f small
  let miss := (univ : Finset U).filter fun i => i.val ∈ D
  have count : miss.card ≤ D.card := card_le_card_of_injOn Subtype.val
    (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ _ => Subtype.ext)
  have outside (i : U) (n : i ∉ miss) : i.val ∈ J \ D :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp i.2).1,fun e => n (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
  have part (i : U) (n : i ∉ miss) : f i.val ∈ (S \ W).filter (A (a i)) ∧ f i.val ∈ B := by
    have t := outside i n
    refine ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (fit.1 t)).1,?_⟩,fit.2.2 _ (small (pi i)) _ t (pe i)⟩,
      mem_image_of_mem _ t⟩
    intro z
    obtain ⟨j,hj,eq⟩ := mem_image.mp z
    exact (mem_sdiff.mp i.2).2 (fit.2.1 (small hj) t eq ▸ hj)
  have shortage := scarcity (H := miss) (fun i => f i.val) fixed part
    (fun i j hi hj e => Subtype.ext (fit.2.1 (outside i hi) (outside j hj) e)) cut
  apply mass.trans (sum_le_sum_of_subset ?_)
  intro x hx
  have a₁ := shortage x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have sb : S ∩ C ⊆ S \ B := by
    intro y hy
    obtain ⟨sy,cy⟩ := mem_inter.mp hy
    refine mem_sdiff.mpr ⟨sy,?_⟩
    intro z
    obtain ⟨u,hu,rfl⟩ := mem_image.mp z
    exact (mem_sdiff.mp (fit.1 hu)).2 cy
  exact mem_filter.mpr ⟨fit.1 (small (pi i)),lt_of_le_of_lt
    (card_le_card (filter_subset_filter _ sb)) (lt_of_lt_of_le a₁ count)⟩

theorem weightedStages (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (w : Wide A T r J S) (no : ¬ ∃ g, Fits A T J S g) : WeightedStages A T r J S := by
  intro I M ci mark D om ne C _cs paint
  have sub : I ⊆ J \ D := fun x hx => mem_sdiff.mpr
    ⟨mark.1.1 hx,fun m => (mem_sdiff.mp (om m)).2 hx⟩
  have cl : Closed T r (J \ D) := by
    refine ⟨sub ci.1,?_⟩
    intro i j e m
    have h := (mem_sdiff.mp m).1
    exact sub (mark.2.1 i j (w.1.1.2 i j e h) h e)
  obtain ⟨x,hx⟩ := ne
  have lt : J \ D ⊂ J :=
    ⟨sdiff_subset,fun g => (mem_sdiff.mp (g (mem_sdiff.mp (om hx)).1)).2 hx⟩
  have two : 2 ≤ I.card := by
    obtain ⟨m,hm⟩ := mark.2.2.1
    obtain ⟨q,hq,n,_⟩ := (mark.2.2.2.2 m hm).2
    exact one_lt_card.mpr ⟨q,hq,m,mark.2.2.2.1 hm,fun e => n (e.symm ▸ hm)⟩
  have big : ¬ Paint A (S \ C) (2*(J \ D).card-3) := by
    intro h
    have small := card_le_card sub
    have count := card_sdiff_add_card_eq_card (show D ⊆ J from om.trans sdiff_subset)
    have eq : 2*D.card+(2*(J \ D).card-3) = 2*J.card-3 := by omega
    exact w.1.2.2.1.1 (eq ▸ splitColors paint h)
  obtain ⟨g,hg⟩ := w.1.2.2.2.1 _ lt cl _ sdiff_subset big
  exact weightedPartial ori tree root w.1.1 ci mark om hg no

theorem trimmedLow (w : WeightedStages A T r J S)
    (ci : Closed T r I) (mark : Marks T J I M)
    (lite : (∑ x ∈ K, weight A S J.card M.card x) < (M.card+1)/2) :
    ¬ Paint A (lowSet A S J.card M.card \ K) (2*(J \ I).card) := by
  intro paint
  let C := lowSet A S J.card M.card \ K
  have s : C ⊆ S := sdiff_subset.trans (filter_subset _ _)
  have a := w I M ci mark _ (Subset.refl _) (sdiff_nonempty.mpr mark.1.2) C s paint
  apply (not_lt_of_ge a)
  apply lt_of_le_of_lt _ lite
  let H := remaining A S C (J \ I).card
  have eq : ∑ x ∈ H, weight A S J.card M.card x =
      ∑ x ∈ H ∩ K, weight A S J.card M.card x := by
    symm
    apply sum_subset inter_subset_left
    intro x hx h
    have t := mem_sdiff.mp (mem_filter.mp hx).1
    apply Nat.sub_eq_zero_of_le
    exact le_of_not_gt (fun z => t.2 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨t.1,z⟩,
      fun u => h (mem_inter.mpr ⟨hx,u⟩)⟩))
  exact eq.le.trans (sum_le_sum_of_subset inter_subset_right)
end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
open LKS.Spider
variable {V E : Type} {A : V → V → Prop} {k : ℕ} {S C K W U P Z B : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D I M J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V} {L : E → Finset V} {Q Y : Finset E}
  {a g : E → V} {u : E}
theorem vacOf [Fintype E] (inj : ∀ i, i ≠ u → ∀ j, j ≠ u → g i = g j → i = j)
    (ok : ∀ i, i ≠ u → g i ∈ L i) : Vacant L u g :=
  ⟨fun i hi j hj => inj i (mem_erase.mp hi).1 j (mem_erase.mp hj).1,ok⟩

def Circuit (L : E → Finset V) (Q : Finset E) := Defect59 L Q

theorem markedVacancy [Fintype E] {F : Finset V} (ori : ∀ x y, A x y → ¬ A y x)
    (cut : Circuit (rows A S Z a) Q) (vac : Vacant (rows A S Z a) u g)
    (ps : P ⊆ Z) (sub : P ⊆ univ.image a)
    (pred : ∀ y ∈ P, ∃ v ∈ Z, v ∉ P ∧ A v y)
    (cl : ∀ x ∈ P ∩ C, ∀ y ∈ P, A x y → y ∈ C)
    (start : a u ∈ P ∩ C) (zs : Z ⊆ S) (zw : Z ⊆ W)
    (gw : ∀ i, i ≠ u → g i ∈ W)
    (lite : (∑ x ∈ F, weight A S (Z.card + Fintype.card E) P.card x) < (P.card+1)/2) :
    ∃ y, Pinned A S ((C ∩ lowSet A S (Z.card + Fintype.card E) P.card) \ F) y W ∧
      y ∈ P ∩ Q.image a := by
  unfold Circuit at cut
  have q := (deficitOne vac Q).2 (by have := cut.1;omega)
  let H := (P ∩ Q.image a) ∩ C
  let w := weight A S (Z.card + Fintype.card E) P.card
  have ne : H.Nonempty := ⟨a u,mem_inter.mpr
    ⟨mem_inter.mpr ⟨(mem_inter.mp start).1,mem_image_of_mem _ q⟩,(mem_inter.mp start).2⟩⟩
  have b := massMarks cut ps sub pred cl (empty_subset _)
    (fun _ _ _ h => (notMem_empty _ h).elim) ori ne
  have more : ∑ x ∈ F, w x < ∑ x ∈ H, w x := by
    unfold w H
    omega
  have choose : ∃ x ∈ H, x ∉ F ∧ 0 < w x := by
    by_contra! h
    apply more.not_ge
    apply le_trans _ (sum_le_sum_of_subset (show H ∩ F ⊆ F from inter_subset_right))
    exact (sum_subset inter_subset_left (fun x hx n => Nat.eq_zero_of_le_zero
      (h x hx (fun m => n (mem_inter.mpr ⟨hx,m⟩))))).symm.le
  obtain ⟨x,hx,n,t⟩ := choose
  obtain ⟨i,c⟩ := mem_inter.mp hx
  obtain ⟨j,v⟩ := mem_inter.mp i
  refine ⟨x,⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨c,mem_filter.mpr ⟨zs (ps j),
    by unfold w weight at t;omega⟩⟩,n⟩,zw (ps j),?_⟩,i⟩
  intro y hy e
  rcases mem_union.mp (lockedRows A S Z v y hy e) with m|m
  · exact zw m
  rw [← (locked59 cut q vac.1 vac.2).1] at m
  obtain ⟨i,h,rfl⟩ := mem_image.mp m
  exact gw _ (mem_erase.mp h).1

def Exposed (A : V → V → Prop) (T : Digraph (Fin k)) (J I M : Finset (Fin k))
    (S : Finset V) (l : Fin k) (y : V) (W : Finset V) :=
  ∃ (f : Fin k → V) (b : ↥(J \ I) → Fin k), ∃ Q, Fits A T (J.erase l) S f ∧
    W = (J.erase l).image f ∧ Heads T J I b ∧
    Circuit (rows A S (I.image f) (f ∘ b)) Q ∧ y ∈ M.image f ∩ Q.image (f ∘ b)

def RobustCores (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k)
    (J : Finset (Fin k)) (S : Finset V) :=
  ∀ I M, Closed T r I → Marks T J I M → ∀ l ∈ J \ I, ∀ p ∈ M, Bud T J l p →
    ∀ C, active (Copies A T (J.erase l) S p) S ⊆ C → TerminalSet A S C →
    ∀ F, (∑ x ∈ F, weight A S J.card M.card x) < (M.card+1)/2 →
    let L := (C ∩ lowSet A S J.card M.card) \ F
    ∃ U, Obstruction A (fun y Z => Pinned A S L y Z ∧ Exposed A T J I M S l y Z) L U

set_option maxHeartbeats 1300000 in
theorem robustCores (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (w : Wide A T r J S) (no : ¬ ∃ g, Fits A T J S g) : RobustCores A T r J S := by
  intro I M ci mark l om p marked bud C sub term F lite L
  have s : L ⊆ S := sdiff_subset.trans (inter_subset_right.trans (filter_subset _ _))
  have bad := avoidTwo tree root w.1.1 bud w.1.2.1 w.1.2.2.1.1 w.1.2.2.2.1
  refine witnesses ori (noBlockPinned s bad ?_)
    (fun _ _ _ m => ⟨m.1.2.1,fun _ h => m.1.2.2 _ (s h)⟩)
  rintro x hx W c
  have ac := sub (activeMem hx c)
  obtain ⟨f,fit,rfl,rfl⟩ := c
  have small : I ⊆ J.erase l := fun i hi => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp om).2 (e ▸ hi),mark.1.1 hi⟩
  have reduced : Fits A T I S f := ⟨fun _ h => fit.1 (small h),
    fun _ h _ m => fit.2.1 (small h) (small m),fun _ h _ m => fit.2.2 _ (small h) _ (small m)⟩
  obtain ⟨b,hb⟩ := makeHeads root w.1.1 ci mark
  obtain ⟨_,su,pred,sp,sz⟩ := markers tree root mark reduced hb
  obtain ⟨Q,cut⟩ := vacantCut tree root mark reduced hb no
  let u : ↥(J \ I) := ⟨l,om⟩
  have eq : b u = p := (OutwardChain.parents tree root).2 _ _ _ (hb u).2 bud.2.2.1
  have vs (i : ↥(J \ I)) (n : i ≠ u) : i.val ∈ J.erase l :=
    mem_erase.mpr ⟨fun e => n (Subtype.ext e),(mem_sdiff.mp i.2).1⟩
  have vac : Vacant (rows A S (I.image f) (f ∘ b)) u (fun i => f i.val) := by
    refine vacOf (fun i hi j hj e => Subtype.ext (fit.2.1 (vs i hi) (vs j hj) e)) ?_
    intro i n
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨fit.1 (vs i n),?_⟩,
      fit.2.2 _ (small (hb i).1) _ (vs i n) (hb i).2⟩
    intro t
    obtain ⟨j,hj,e⟩ := mem_image.mp t
    exact (mem_sdiff.mp i.2).2 (fit.2.1 (small hj) (vs i n) e ▸ hj)
  have zs : I.image f ⊆ S := by
    intro y hy
    obtain ⟨i,h,rfl⟩ := mem_image.mp hy
    exact reduced.1 h
  have ps := image_mono f mark.2.2.2.1
  have start : (f ∘ b) u ∈ M.image f ∩ C := by
    rw [Function.comp_apply,eq]
    exact mem_inter.mpr ⟨mem_image_of_mem _ marked,ac⟩
  have m := markedVacancy (F := F) ori cut vac ps su pred
    (fun i mi j mj => term i (mem_inter.mp mi).2 j (zs (ps mj))) start zs
    (image_mono f small) (fun i n => mem_image_of_mem _ (vs i n)) (by rw [sp,sz];exact lite)
  rw [sp,sz] at m
  obtain ⟨y,hy,t⟩ := m
  exact ⟨y,hy,f,b,Q,fit,rfl,hb,cut,t⟩

theorem robustFour (w : RobustCores A T r J S) (ci : Closed T r I)
    (mark : Marks T J I M) (om : l ∈ J \ I) (mp : p ∈ M) (bud : Bud T J l p)
    (sub : active (Copies A T (J.erase l) S p) S ⊆ C) (term : TerminalSet A S C)
    (lite : (∑ x ∈ W, weight A S J.card M.card x) < (M.card+1)/2) :
    ¬ Paint A ((C ∩ lowSet A S J.card M.card) \ W) 3 := by
  obtain ⟨U,o⟩ := w _ _ ci mark _ om _ mp bud _ sub term _ lite
  rintro ⟨g,b,h⟩
  exact fourSupport o ⟨g,fun _ i => b _ (o.1 i),fun _ i _ j => h _ (o.1 i) _ (o.1 j)⟩
end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
/- VA · Rafael J. de Lima e Silva (@rafajero) with Codex, 17 Dec 2026.
   Standalone adaptations. Provenance and testing in Varredura_VA01.
   The statements do not assume any of the four open conjectures. -/
namespace VA
open Finset

section Two
variable {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]

/-- Freeze two potentially incompatible choices. An inconsistent pin yields an empty list. -/
def pin (P : I → Finset E) (i j : I) (x y : E) (k : I) : Finset E :=
  (P k).filter fun z => (k = i → z = x) ∧ (k = j → z = y)

/-- Every injection with these lists respects the pair constraints iff each forbidden
pair kills Hall after pinning. This works even for overlapping leaf pools (Desk #126406)
and for relocating adjacent internal roles (B778). -/
theorem allSafeIff (P : I → Finset E) (good : I → I → E → E → Prop) :
    (∀ f : I → E, Function.Injective f → (∀ i, f i ∈ P i) →
      ∀ i j, good i j (f i) (f j)) ↔
    ∀ i j x y, ¬ good i j x y →
      ∃ s : Finset I, (s.biUnion (pin P i j x y)).card < s.card := by
  classical
  constructor
  · intro safe i j x y bad
    by_contra! h
    obtain ⟨f, fi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp h
    have mem := fun k => mem_filter.mp (hf k)
    have ok := safe f fi (fun k => (mem k).1) i j
    rw [(mem i).2.1 rfl, (mem j).2.2 rfl] at ok
    exact bad ok
  · intro guard f inj mem i j
    by_contra bad
    obtain ⟨s,hs⟩ := guard i j _ _ bad
    apply (Nat.not_le_of_lt hs)
    apply (all_card_le_biUnion_card_iff_existsInjective' _).mpr
    refine ⟨f,inj,fun k => mem_filter.mpr ⟨mem k, ?_, ?_⟩⟩
    · exact fun h => congrArg f h
    · exact fun h => congrArg f h

theorem safeReallocation (P : I → Finset E) (good : I → I → E → E → Prop)
    (hall : ∀ s : Finset I, s.card ≤ (s.biUnion P).card)
    (cuts : ∀ i j x y, ¬ good i j x y →
      ∃ s : Finset I, (s.biUnion (pin P i j x y)).card < s.card) :
    ∃ f : I → E, Function.Injective f ∧ (∀ i, f i ∈ P i) ∧
      ∀ i j, good i j (f i) (f j) := by
  obtain ⟨f,fi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp hall
  exact ⟨f,fi,hf,(allSafeIff P good).mpr cuts f fi hf⟩

/-- Safe transversals for arbitrary pair constraints on an injection. -/
def feasible (P : I → Finset E) (good : I → I → E → E → Prop) : Prop :=
  ∃ f : I → E, Function.Injective f ∧ (∀ i, f i ∈ P i) ∧ ∀ i j, good i j (f i) (f j)

def dropOption (P : I → Finset E) (i : I) (x : E) (k : I) : Finset E :=
  if k = i then (P k).erase x else P k

omit [Fintype I] in
/-- An exact branch for a forbidden pair. Either deletion can preserve a solution.
    No claim that Hall alone detects all incompatible choices. -/
theorem branch (P : I → Finset E) (good : I → I → E → E → Prop)
    (i j : I) (x y : E) (bad : ¬ good i j x y) :
    feasible P good ↔ feasible (dropOption P i x) good ∨ feasible (dropOption P j y) good := by
  have keep (k : I) (z : E) (f : I → E) (m : ∀ l, f l ∈ P l) (h : f k ≠ z) :
      ∀ l, f l ∈ dropOption P k z l := by
    intro l
    by_cases e : l = k
    · subst l
      simp [dropOption,h,m k]
    · simpa [dropOption,e] using m l
  have restore (k : I) (z : E) : feasible (dropOption P k z) good → feasible P good := by
    rintro ⟨f,a,m,b⟩
    refine ⟨f,a,?_,b⟩
    intro l
    have t := m l
    unfold dropOption at t
    split at t
    · exact mem_of_mem_erase t
    · exact t
  constructor
  · rintro ⟨f,a,m,b⟩
    by_cases h : f i = x
    · have ne : f j ≠ y := fun eq => bad (by rw [← h,← eq]; exact b i j)
      exact .inr ⟨f,a,keep j y f m ne,b⟩
    · exact .inl ⟨f,a,keep i x f m h,b⟩
  · exact fun t => t.elim (restore i x) (restore j y)
end Two
end VA

/- VA16 · Rafael J. de Lima e Silva (@rafajero) with Codex.
   B785 extended to blocks with internal arcs by the pinned Hall test VA11.
   Source on Hall for simultaneous attachments: @PanPapag, Desk #126406.
   Outward reduction by @zxcipo753, statement by @LAPRAI. -/
namespace HallColor
open scoped Classical
variable {V : Type} {A : V → V → Prop} {k : ℕ} {S : Finset V}
  {T : Digraph (Fin k)} {D F : Finset (Fin k)} {p : Fin k} {f : Fin k → V}

/-- Each incompatible pair is absent from every full injection.
    The property concerns these lists, with the boundary held fixed. -/
def InternalCuts (A : V → V → Prop) (T : Digraph (Fin k)) {D : Finset (Fin k)}
    (M : ↥D → Finset V) : Prop :=
  ∀ (i j : ↥D) (x y : V), ¬ (T.Adj i j → A x y) →
    ∃ Q : Finset ↥D, (Q.biUnion (VA.pin M i j x y)).card < Q.card

theorem relocatePairs (fit : Fits A T F S f)
    {M : ↥D → Finset V} (legal : ∀ i, M i ⊆ options A T S F D f i) (hall : Room M) (cuts : InternalCuts A T M) :
    ∃ g, Fits A T F S g ∧ (∀ i : ↥D, g i ∈ M i) ∧ ∀ j, j ∉ D → g j = f j := by
  obtain ⟨h,inj,mem,arcs⟩ := VA.safeReallocation M
    (fun i j x y => T.Adj i j → A x y) hall cuts
  let g (j : Fin k) := if m : j ∈ D then h ⟨j,m⟩ else f j
  have eq (j : Fin k) (m : j ∈ D) : g j = h ⟨j,m⟩ := dif_pos m
  have old (j : Fin k) (m : j ∉ D) : g j = f j := dif_neg m
  have stay (i : Fin k) (m : i ∈ D) := mem_filter.mp (legal ⟨i,m⟩ (mem _))
  refine ⟨g,⟨?_,?_,?_⟩,fun i => (eq i i.2).symm ▸ mem i,old⟩
  · intro j hj
    by_cases m : j ∈ D
    · rw [eq j m]
      exact (stay _ m).1
    rw [old j m]
    exact fit.1 hj
  · intro i hi j hj e
    by_cases a : i ∈ D <;> by_cases b : j ∈ D
    · rw [eq i a,eq j b] at e
      exact congrArg Subtype.val (inj e)
    · rw [eq i a,old j b] at e
      exact ((stay i a).2 j hj b).1 e |>.elim
    · rw [old i a,eq j b] at e
      exact ((stay j b).2 i hi a).1 e.symm |>.elim
    rw [old i a,old j b] at e
    exact fit.2.1 hi hj e
  · intro i hi j hj e
    by_cases a : i ∈ D <;> by_cases b : j ∈ D
    · rw [eq i a,eq j b]
      exact arcs ⟨i,a⟩ ⟨j,b⟩ e
    · rw [eq i a,old j b]
      exact ((stay i a).2 j hj b).2.1 e
    · rw [old i a,eq j b]
      exact ((stay j b).2 i hi a).2.2 e
    rw [old i a,old j b]
    exact fit.2.2 _ hi _ hj e

theorem freeDestinationPairs (fit : Fits A T F S f) (sub : D ⊆ F)
    (hp : p ∈ F) (fixp : p ∉ D) (u : ↥D)
    (dest : f u ∈ S \ active (Copies A T F S p) S) (arc : A (f p) (f u))
    (hall : Room (fun i => (options A T S F D f i).erase (f u)))
    (cuts : InternalCuts A T (fun i => (options A T S F D f i).erase (f u))) :
    External A (Copies A T F S p) S := by
  obtain ⟨g,ok,new,old⟩ := relocatePairs fit (fun _ => erase_subset _ _) hall cuts
  refine ⟨f p,fit.1 hp,F.image g,⟨g,ok,old _ fixp,rfl⟩,f u,dest,?_,arc⟩
  intro h
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  by_cases m : j ∈ D
  · exact (mem_erase.mp (new ⟨j,m⟩)).1 e
  rw [old _ m] at e
  exact m ((fit.2.1 hj (sub u.2) e).symm ▸ u.2)

end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
open LKS.Spider
variable {V E : Type} {A : V → V → Prop} {k : ℕ} {S C K W U P Z B : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D I M J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V} {L : E → Finset V} {Q Y : Finset E}
  {a g : E → V} {u : E}

def Released (A : V → V → Prop) (T : Digraph (Fin k)) (I : Finset (Fin k)) (S Z : Finset V)
    (Q : Finset E) (a : E → V) (b : E → Fin k) (z : V) :=
  ∃ f, Fits A T I S f ∧ (∀ i ∈ Q, f (b i) = a i) ∧
    Disjoint (Q.biUnion (rows A S Z a)) (I.image f) ∧ z ∉ I.image f

def LeafIndex (T : Digraph (Fin k)) (J I : Finset (Fin k)) (Q : Finset E)
    (b : E → Fin k) (j : Fin k → E) :=
  I ⊆ J ∧ (∀ x y, x ∈ J → y ∈ J → T.Adj x y → x ∈ I) ∧ Set.InjOn j (J \ I : Finset _) ∧
  ∀ i ∈ J \ I, j i ∈ Q ∧ T.Adj (b (j i)) i

theorem glueRows (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {b : E → Fin k} {j : Fin k → E} (leaves : LeafIndex T J I Q b j)
    (fit : Fits A T I S f) (keep : ∀ i ∈ Q, f (b i) = a i)
    (pay : Assign (rows A S (I.image f) a) Q g) : ∃ h, Fits A T J S h := by
  let h (x : Fin k) := if x ∈ I then f x else g (j x)
  obtain ⟨_,live,inj,heads⟩ := leaves
  have ok (x : Fin k) (hx : x ∈ J) (nx : x ∉ I) :=
    mem_filter.mp (pay.2 _ (heads x (mem_sdiff.mpr ⟨hx,nx⟩)).1)
  refine ⟨h,?_,?_,?_⟩
  · intro x hx
    unfold h
    split
    next m => exact fit.1 m
    next n => exact (mem_sdiff.mp (ok _ hx n).1).1
  · intro x hx y hy e
    unfold h at e
    split_ifs at e with m n n
    · exact fit.2.1 m n e
    · exact ((mem_sdiff.mp (ok _ hy n).1).2 (mem_image.mpr ⟨x,m,e⟩)).elim
    · exact ((mem_sdiff.mp (ok _ hx m).1).2 (mem_image.mpr ⟨y,n,e.symm⟩)).elim
    have mx := mem_sdiff.mpr ⟨hx,m⟩
    have my := mem_sdiff.mpr ⟨hy,n⟩
    exact inj mx my (pay.1 (heads x mx).1 (heads y my).1 e)
  intro x hx y hy e
  have m := live x y hx hy e
  unfold h
  rw [if_pos m]
  split
  next n => exact fit.2.2 _ m _ n e
  next n =>
    have a' := heads y (mem_sdiff.mpr ⟨hy,n⟩)
    rw [(OutwardChain.parents tree root).2 _ _ _ e a'.2,keep _ a'.1]
    exact (ok _ hy n).2

theorem releaseTree (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {b : E → Fin k} {j : Fin k → E} (leaves : LeafIndex T J I Q b j)
    (cut : Circuit (rows A S Z a) Q)
    {z : V} (rel : Released A T I S Z Q a b z)
    (sz : z ∈ S) (zz : z ∈ Z) {x : V} (m : x ∈ Q.image a) (e : A x z) :
    ∃ h, Fits A T J S h := by
  obtain ⟨f,fit,keep,avoid,free⟩ := rel
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  obtain ⟨_,pay⟩ := seatChange cut avoid ⟨i,hi,z,sz,e,zz,free⟩
  exact glueRows tree root leaves fit keep pay

theorem releasesByPairs (fit : Fits A T I S f)
    {b : E → Fin k} (keep : ∀ i ∈ Q, f (b i) = a i ∧ b i ∉ D)
    {z : V} (fixed : ∀ i ∈ I, i ∉ D → f i ∉ insert z (Q.biUnion (rows A S Z a)))
    {M : ↥D → Finset V} (legal : ∀ i, M i ⊆ options A T S I D f i)
    (skip : ∀ i, Disjoint (M i) (insert z (Q.biUnion (rows A S Z a))))
    (hall : Room M) (cuts : InternalCuts A T M) :
    Released A T I S Z Q a b z := by
  obtain ⟨h,hf,ok,old⟩ := relocatePairs fit legal hall cuts
  have no (x) (hx : x ∈ I.image h) : x ∉ insert z (Q.biUnion (rows A S Z a)) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases m : i ∈ D
    · exact disjoint_left.mp (skip ⟨i,m⟩) (ok ⟨i,m⟩)
    rw [old i m]
    exact fixed i hi m
  exact ⟨h,hf,fun i hi => (old _ (keep i hi).2).trans (keep i hi).1,
    disjoint_left.mpr (fun _ m n => no _ n (mem_insert_of_mem m)),
    fun n => no _ n (mem_insert_self _ _)⟩

theorem movableSavings [Fintype E] (tree : IsOrientedTree T)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {b : E → Fin k} {j : Fin k → E} (leaves : LeafIndex T J I Q b j)
    (cut : Circuit (rows A S Z a) Q) (no : ¬ ∃ g, Fits A T J S g)
    (ps : P ⊆ Z) (sub : P ⊆ univ.image a)
    (pred : ∀ y ∈ P, ∃ v ∈ Z, v ∉ P ∧ A v y)
    (cl : ∀ x ∈ P ∩ C, ∀ y ∈ P, A x y → y ∈ C)
    (ori : ∀ x y, A x y → ¬ A y x) (zs : Z ⊆ S) (ne : ((P ∩ Q.image a) ∩ C).Nonempty) :
    let F := (Z \ P).filter (Released A T I S Z Q a b)
    (P.card+1)/2 + (F.card-1) +
        (Fintype.card E - Q.card + (P ∩ Q.image a).card - P.card) ≤
      ∑ x ∈ (P ∩ Q.image a) ∩ C, weight A S (Z.card + Fintype.card E) P.card x := by
  intro F
  apply massMarks cut ps sub pred cl (filter_subset _ _) _ ori ne
  intro x hx y hy e
  obtain ⟨m,h⟩ := mem_filter.mp hy
  exact no (releaseTree tree root leaves cut h (zs (mem_sdiff.mp m).1) (mem_sdiff.mp m).1 hx e)
end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
open LKS.Spider
variable {V E : Type} {A : V → V → Prop} {k : ℕ} {S C K W U P Z B : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D I M J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V} {L : E → Finset V} {Q Y : Finset E}
  {a g : E → V} {u : E}

theorem privateUnique {x y : V} (h : Hit R (K.erase x) C) (avoid : ∀ z ∈ W, z ∉ C)
    (hy : y ∈ K) (yw : R y W) : y = x := by
  by_contra n
  obtain ⟨z,m,b⟩ := h y (mem_erase.mpr ⟨n,hy⟩) W yw
  exact avoid z m b

theorem newWitness {x : V} (tight : Tight A R K) (lock : Locked A R K)
    (hx : x ∈ K) (sub : C ⊆ K.erase x) (h : Hit R (K.erase x) C)
    (prior : ∀ z ∈ P, A z x) (col : Paint A (insert x (C \ P)) 2) :
    ∃ y ∈ K, y ≠ x ∧ y ∉ C ∧ ¬ A y x ∧ ∃ W, R y W ∧ x ∉ W ∧
      (∀ z ∈ W ∩ C, z ∈ P) ∧ (W ∩ C).Nonempty := by
  have avoid : ∃ y ∈ K, ∃ W, R y W ∧ ∀ z ∈ W, z ∉ insert x (C \ P) := by
    by_contra! no
    exact tight.1 ⟨insert x (C \ P),insert_subset hx
      (sdiff_subset.trans (sub.trans (erase_subset _ _))),col,no⟩
  obtain ⟨y,hy,W,w,e⟩ := avoid
  obtain ⟨m,d⟩ := lock y hy W w
  have n : x ∉ W := fun t => e _ t (mem_insert_self _ _)
  have ne : y ≠ x := fun t => n (t ▸ m)
  have dis : ¬ A y x := fun a => n (d x hx a)
  have toP (z) (hz : z ∈ W ∩ C) : z ∈ P := by
    by_contra nu
    obtain ⟨mw,mc⟩ := mem_inter.mp hz
    exact e z mw (mem_insert_of_mem (mem_sdiff.mpr ⟨mc,nu⟩))
  obtain ⟨z,mw,mc⟩ := h y (mem_erase.mpr ⟨ne,hy⟩) W w
  exact ⟨y,hy,ne,fun t => dis (prior _ (toP _ (mem_inter.mpr ⟨m,t⟩))),
    dis,W,w,n,toP,z,mem_inter.mpr ⟨mw,mc⟩⟩

theorem privateSides (ori : ∀ x y, A x y → ¬ A y x)
    {x : V} (tight : Tight A R K) (lock : Locked A R K)
    (hx : x ∈ K) (sub : C ⊆ K.erase x) (h : Hit R (K.erase x) C)
    (rw : R x W) (avoid : ∀ z ∈ W, z ∉ C)
    {f : V → ℕ} (bd : ∀ z ∈ C, f z < 2)
    (paint : ∀ u ∈ C, ∀ v ∈ C, A u v → f u ≠ f v) (i : ℕ) (hi : i < 2) :
    ∃ y ∈ K, y ≠ x ∧ y ∉ C ∧ ¬ A y x ∧ ∃ U, R y U ∧ x ∉ U ∧
      (∀ z ∈ U ∩ C, A z x ∧ f z = i) ∧ (U ∩ C).Nonempty := by
  let P := C.filter fun z => A z x ∧ f z = i
  have col : Paint A (insert x (C \ P)) 2 := by
    apply addColor ori (f := f) (fun _ m => bd _ (mem_sdiff.mp m).1)
      (fun _ m _ n => paint _ (mem_sdiff.mp m).1 _ (mem_sdiff.mp n).1) hi
    intro z hz arc eq
    obtain ⟨c,d⟩ := mem_sdiff.mp hz
    apply d
    have no : ¬ A x z := fun t =>
      avoid _ ((lock _ hx _ rw).2 z (mem_erase.mp (sub c)).2 t) c
    exact mem_filter.mpr ⟨c,arc.resolve_left no,eq⟩
  obtain ⟨y,m,n,e,d,U,w,t,b,u⟩ := newWitness tight lock hx sub h
    (fun _ j => (mem_filter.mp j).2.1) col
  exact ⟨y,m,n,e,d,U,w,t,fun _ j => (mem_filter.mp (b _ j)).2,u⟩

theorem notExposed {x : V} (zs : Z ⊆ W)
    (ns : Q.biUnion (rows A S Z a) ⊆ W) (sx : x ∈ S) (n : x ∉ W)
    {v : V} (e : A v x) : v ∉ Q.image a := by
  intro m
  exact n (union_subset zs ns (lockedRows A S Z m x sx e))

/-- Without a common mark in different copies, this step makes no claim about alignment. -/
theorem lowerPrune (w : Wide A T r J S)
    (lt : I ⊂ J) (cl : Closed T r I) (size : 2 ≤ I.card)
    (col : Paint A C (2*(J \ I).card)) :
    ∃ g, Fits A T I (S \ C) g := by
  apply w.1.2.2.2.1 I lt cl _ sdiff_subset
  intro h
  have count := card_sdiff_add_card_eq_card lt.1
  have eq : 2*(J \ I).card+(2*I.card-3) = 2*J.card-3 := by omega
  exact w.1.2.2.1.1 (eq ▸ splitColors col h)
end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
open LKS.Spider
variable {V E : Type} {A : V → V → Prop} {k : ℕ} {S C K W U P Z B : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D I M J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V} {L : E → Finset V} {Q Y : Finset E}
  {a g : E → V} {u : E}

theorem highAtRoot (ori : ∀ x y, A x y → ¬ A y x) {n : ℕ} (many : 3 ≤ n)
    (crit : Critical A S (2*n-3)) : ∃ x ∈ S, n ≤ (S.filter (A x)).card + 1 := by
  have ne : S.Nonempty := by
    by_contra h
    exact crit.1 ⟨fun _ => 0,fun _ hx => (h ⟨_,hx⟩).elim,fun _ hx => (h ⟨_,hx⟩).elim⟩
  by_contra! h
  have strict (x) (hx : x ∈ S) :
      2*(S.filter (A x)).card < (S.filter ((fromRel A).Adj x)).card := by
    have no : ¬ Paint A (insert x (S.erase x)) (2*n-3) := by rw [insert_erase hx];exact crit.1
    have q := palette (P := (fromRel A).Adj x) ori (crit.2 x hx) no
      (fun _ hy e => (fromRel_adj _ _ _).mpr ⟨(mem_erase.mp hy).1.symm,e⟩)
    have := q.trans (card_le_card (filter_subset_filter _ (erase_subset x S)))
    have := h _ hx
    omega
  have b := sum_lt_sum_of_nonempty ne strict
  rw [← mul_sum] at b
  exact b.ne (OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.sum_degrees A ori S).symm

theorem starFit (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (w : Wide A T r J S) (star : ∀ v ∈ J, v ≠ r → T.Adj r v) :
    ∃ f, Fits A T J S f := by
  obtain ⟨x,hx,deg⟩ := highAtRoot ori w.1.2.1 w.1.2.2.1
  have : Nonempty V := ⟨x⟩
  have hr := w.1.1.1
  have live (u v) (_ : u ∈ J) (hv : v ∈ J) (e : T.Adj u v) : u ∈ ({r} : Finset _) := by
    have n : v ≠ r := fun t => (OutwardChain.parents tree root).1 u (t ▸ e)
    exact mem_singleton.mpr ((OutwardChain.parents tree root).2 _ _ _ e (star _ hv n))
  let Q := J \ {r}
  have index : LeafIndex T J {r} Q (fun _ => r) id :=
    ⟨singleton_subset_iff.mpr hr,live,Set.injOn_id _,fun i hi =>
      ⟨hi,star _ (mem_sdiff.mp hi).1 (fun t => (mem_sdiff.mp hi).2 (mem_singleton.mpr t))⟩⟩
  have ft : Fits A T {r} S (fun _ => x) := by
    refine ⟨fun _ _ => hx,fun _ i _ j _ => (mem_singleton.mp i).trans (mem_singleton.mp j).symm,?_⟩
    intro i _ j m e
    exact ((OutwardChain.parents tree root).1 i (mem_singleton.mp m ▸ e)).elim
  suffices h : ∃ g, Assign (rows A S (({r} : Finset _).image (fun _ => x)) (fun _ => x)) Q g by
    obtain ⟨_,pay⟩ := h
    exact glueRows tree root index ft (fun _ _ => rfl) pay
  apply matchOn.mp
  intro Y s
  by_cases ne : Y.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have b := card_le_card s
    have size : Q.card + 1 = J.card := by
      simpa only [card_singleton] using card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hr)
    apply le_trans (show Y.card ≤ (S.filter (A x)).card by omega)
    apply card_le_card
    intro y hy
    obtain ⟨m,e⟩ := mem_filter.mp hy
    refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,?_⟩,e⟩⟩
    intro t
    obtain ⟨_,_,eq⟩ := mem_image.mp t
    subst y
    exact ori _ _ e e
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

theorem deepBud (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (deep : ¬ ∀ v ∈ J, v ≠ r → T.Adj r v) :
    ∃ l p, Bud T J l p ∧ p ≠ r ∧ Marks T J (J.erase l) {p} := by
  let U := J.filter fun x => x ≠ r ∧ ¬ T.Adj r x
  have stay (u v) (hu : u ∈ U) (hv : v ∈ J) (e : T.Adj u v) : v ∈ U :=
    mem_filter.mpr ⟨hv,fun t => (OutwardChain.parents tree root).1 u (t ▸ e),
      fun h => (mem_filter.mp hu).2.1 ((OutwardChain.parents tree root).2 _ _ _ e h)⟩
  push Not at deep
  obtain ⟨v,hv,n,vn⟩ := deep
  have start (x) (path : Relation.ReflTransGen T.Adj r x) (hx : x ∈ U) :
      ∃ y ∈ U, ∃ z ∉ U, T.Adj z y := by
    induction path with
    | refl => exact ((mem_filter.mp hx).2.1 rfl).elim
    | @tail b c _ e ih =>
      by_cases m : b ∈ U
      · exact ih m
      exact ⟨c,hx,b,m,e⟩
  obtain ⟨y,hy,z,nz,zy⟩ := start v (root v) (mem_filter.mpr ⟨hv,n,vn⟩)
  have tip : ∃ l ∈ U, ∀ v ∈ J, ¬ T.Adj l v := by
    by_contra! h
    choose! f m e using h
    have c : U.card ≤ (U.erase y).card := by
      apply card_le_card_of_injOn f
      · intro i hi
        refine mem_erase.mpr ⟨?_,stay i _ hi (m i hi) (e i hi)⟩
        intro eq
        exact nz (((OutwardChain.parents tree root).2 _ _ _ (eq ▸ e i hi) zy) ▸ hi)
      intro i hi j hj eq
      exact (OutwardChain.parents tree root).2 _ _ _ (e i hi) (eq.symm ▸ e j hj)
    exact (card_erase_lt_of_mem hy).not_ge c
  obtain ⟨l,hl,t⟩ := tip
  obtain ⟨h,nl,nr⟩ := mem_filter.mp hl
  obtain ⟨p,_,e⟩ := (root l).cases_tail.resolve_left nl
  have pn : p ≠ r := fun g => nr (g ▸ e)
  obtain ⟨q,_,a⟩ := (root p).cases_tail.resolve_left pn
  have m := cl.2 _ _ e h
  have live (i j) (hi : i ∈ J) (hj : j ∈ J) (d : T.Adj i j) : i ∈ J.erase l :=
    mem_erase.mpr ⟨fun b => t _ hj (b ▸ d),hi⟩
  refine ⟨l,p,⟨h,m,e,t⟩,pn,erase_ssubset h,live,singleton_nonempty _,
    singleton_subset_iff.mpr (live _ _ m h e),?_⟩
  intro i hi
  rw [mem_singleton.mp hi]
  exact ⟨⟨l,mem_sdiff.mpr ⟨h,notMem_erase _ _⟩,e⟩,q,live _ _ (cl.2 _ _ a m) m a,
    fun b => by rw [mem_singleton.mp b] at a;exact tree.1 _ _ a a,a⟩
end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
open LKS.Spider
variable {V E : Type} {A : V → V → Prop} {k : ℕ} {S C K W U P Z B : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D I M J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V} {L : E → Finset V} {Q Y : Finset E}
  {a g : E → V} {u : E}
/-- All the exposed parents together use fewer reserve points than there are omissions
    in the circuit, even when the partial assignment is far from maximum. -/
theorem sharedScarcity {H : Finset E} (g : E → V)
    (part : ∀ i, i ∉ H → g i ∈ rows A S Z a i ∧ g i ∈ U)
    (inj : ∀ i j, i ∉ H → j ∉ H → g i = g j → i = j)
    (cut : Circuit (rows A S Z a) Q) :
    ((Q.biUnion (rows A S Z a)) \ U).card < (Q ∩ H).card ∧ ((Q.biUnion (rows A S Z a)) \ U).card < H.card := by
  have ss : (Q \ H).image g ⊆ Q.biUnion (rows A S Z a) ∩ U := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨z,n⟩ := mem_sdiff.mp hj
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨j,z,(part j n).1⟩,(part j n).2⟩
  have h := card_le_card ss
  rw [card_image_of_injOn (fun i hi j hj => inj i j (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)] at h
  have := card_sdiff_add_card_inter (Q.biUnion (rows A S Z a)) U
  have := card_sdiff_add_card_inter Q H
  have := cut.1
  have := card_le_card (show Q ∩ H ⊆ H from inter_subset_right)
  omega

noncomputable def pool (A : V → V → Prop) (S X : Finset V) :=
  X ∪ X.biUnion fun x => S.filter (A x)

def Cluster (A : V → V → Prop) (S C : Finset V) (n t d m : ℕ) :=
  ∃ X ⊆ S \ C, X.Nonempty ∧ X.card ≤ d ∧ (pool A S X).card < n ∧
    ((pool A S X) ∩ C).card < m ∧ (t+1)/2 ≤ ∑ x ∈ X, weight A S n t x

def JointStages (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k)
    (J : Finset (Fin k)) (S : Finset V) :=
  ∀ I M, Closed T r I → Marks T J I M → ∀ D ⊆ J \ I, D.Nonempty → ∀ C ⊆ S,
    Paint A C (2*D.card) → Cluster A S C J.card M.card (J \ I).card D.card

set_option maxHeartbeats 1200000 in
theorem jointPartial (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (cl : Closed T r J) (ci : Closed T r I) (mark : Marks T J I M)
    (om : D ⊆ J \ I) (fit : Fits A T (J \ D) (S \ C) f)
    (no : ¬ ∃ g, Fits A T J S g) :
    Cluster A S C J.card M.card (J \ I).card D.card := by
  have small : I ⊆ J \ D := fun x hx => mem_sdiff.mpr
    ⟨mark.1.1 hx,fun m => (mem_sdiff.mp (om m)).2 hx⟩
  have reduced : Fits A T I S f := ⟨fun _ h => (mem_sdiff.mp (fit.1 (small h))).1,
    fun _ h _ m => fit.2.1 (small h) (small m),fun _ h _ m => fit.2.2 _ (small h) _ (small m)⟩
  let U := ↥(J \ I)
  obtain ⟨p,hp⟩ := makeHeads root cl ci mark
  obtain ⟨inside,sub,pred,sp,sz⟩ := markers tree root mark reduced hp
  obtain ⟨Q,cut⟩ := vacantCut tree root mark reduced hp no
  have mass := massRows ori cut inside sub pred
  rw [sz,sp] at mass
  let W := I.image f
  let a := f ∘ p
  have pi := fun i => (hp i).1
  have pe := fun i => (hp i).2
  let B := (J \ D).image f
  have fixed : W ⊆ B := image_mono f small
  let miss := (univ : Finset U).filter fun i => i.val ∈ D
  have count : miss.card ≤ D.card := card_le_card_of_injOn Subtype.val
    (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ _ => Subtype.ext)
  have outside (i : U) (n : i ∉ miss) : i.val ∈ J \ D :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp i.2).1,fun e => n (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
  have part (i : U) (n : i ∉ miss) : f i.val ∈ (S \ W).filter (A (a i)) ∧ f i.val ∈ B := by
    have t := outside i n
    refine ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (fit.1 t)).1,?_⟩,fit.2.2 _ (small (pi i)) _ t (pe i)⟩,
      mem_image_of_mem _ t⟩
    intro z
    obtain ⟨j,hj,eq⟩ := mem_image.mp z
    exact (mem_sdiff.mp i.2).2 (fit.2.1 (small hj) t eq ▸ hj)
  have shortage := sharedScarcity (H := miss) (fun i => f i.val) part
    (fun i j hi hj e => Subtype.ext (fit.2.1 (outside i hi) (outside j hj) e)) cut
  let N := Q.biUnion (rows A S W a)
  have sb : B ⊆ S \ C := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact fit.1 hu
  have incl : pool A S (Q.image a) ⊆ W ∪ N := by
    intro y hy
    rcases mem_union.mp hy with m|m
    · obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact mem_union_left _ (inside i)
    obtain ⟨x,h,t⟩ := mem_biUnion.mp m
    exact lockedRows A S W h y (mem_filter.mp t).1 (mem_filter.mp t).2
  have c : N.card + 1 = Q.card := cut.1
  have q : Q.card ≤ Fintype.card ↥(J \ I) := card_le_univ _
  have e : Fintype.card ↥(J \ I) = (J \ I).card := Fintype.card_coe _
  refine ⟨Q.image a,?_,Nonempty.image (card_pos.mp (by omega)) _,card_image_le.trans
    (q.trans e.le),?_,?_,mass⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact sb (fixed (inside i))
  · have b := (card_le_card incl).trans (card_union_le _ _)
    change W.card + _ = _ at sz
    omega
  apply lt_of_le_of_lt _ (lt_of_lt_of_le shortage.2 count)
  apply card_le_card
  intro y hy
  obtain ⟨h,t⟩ := mem_inter.mp hy
  have n : y ∉ B := fun m => (mem_sdiff.mp (sb m)).2 t
  exact mem_sdiff.mpr ⟨(mem_union.mp (incl h)).resolve_left (fun m => n (fixed m)),n⟩
theorem jointStages (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (w : Wide A T r J S) (no : ¬ ∃ g, Fits A T J S g) : JointStages A T r J S := by
  intro I M ci mark D om ne C _cs paint
  have sub : I ⊆ J \ D := fun x hx => mem_sdiff.mpr
    ⟨mark.1.1 hx,fun m => (mem_sdiff.mp (om m)).2 hx⟩
  have cl : Closed T r (J \ D) := by
    refine ⟨sub ci.1,?_⟩
    intro i j e m
    have h := (mem_sdiff.mp m).1
    exact sub (mark.2.1 i j (w.1.1.2 i j e h) h e)
  obtain ⟨x,hx⟩ := ne
  have lt : J \ D ⊂ J :=
    ⟨sdiff_subset,fun g => (mem_sdiff.mp (g (mem_sdiff.mp (om hx)).1)).2 hx⟩
  have two : 2 ≤ I.card := by
    obtain ⟨m,hm⟩ := mark.2.2.1
    obtain ⟨q,hq,n,_⟩ := (mark.2.2.2.2 m hm).2
    exact one_lt_card.mpr ⟨q,hq,m,mark.2.2.2.1 hm,fun e => n (e.symm ▸ hm)⟩
  have big : ¬ Paint A (S \ C) (2*(J \ D).card-3) := by
    intro h
    have small := card_le_card sub
    have count := card_sdiff_add_card_eq_card (show D ⊆ J from om.trans sdiff_subset)
    have eq : 2*D.card+(2*(J \ D).card-3) = 2*J.card-3 := by omega
    exact w.1.2.2.1.1 (eq ▸ splitColors paint h)
  obtain ⟨g,hg⟩ := w.1.2.2.2.1 _ lt cl _ sdiff_subset big
  exact jointPartial ori tree root w.1.1 ci mark om hg no

theorem jointWeight (joint : JointStages A T r J S) : WeightedStages A T r J S := by
  intro I M ci mark D om ne C cs paint
  obtain ⟨X,sub,_,_,_,h,mass⟩ := joint I M ci mark D om ne C cs paint
  apply mass.trans (sum_le_sum_of_subset ?_)
  intro x hx
  refine mem_filter.mpr ⟨sub hx,lt_of_le_of_lt (card_le_card ?_) h⟩
  intro y hy
  obtain ⟨m,e⟩ := mem_filter.mp hy
  obtain ⟨s,c⟩ := mem_inter.mp m
  exact mem_inter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨s,e⟩⟩),c⟩
end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
open LKS.Spider
variable {V E : Type} {A : V → V → Prop} {k : ℕ} {S C K W U P Z B : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D I M J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V} {L : E → Finset V} {Q Y : Finset E}
  {a g : E → V} {u : E}
/-- The new hypotheses concern the host, its cuts, and pruned trees only. -/
def Fortified (A : V → V → Prop) (T : Digraph (Fin k)) (r : Fin k)
    (J : Finset (Fin k)) (S : Finset V) :=
  Narrow A T r J S ∧ JointStages A T r J S ∧ RobustCores A T r J S ∧
  ∃ l p, Bud T J l p ∧ p ≠ r ∧ Marks T J (J.erase l) {p}

theorem fortify (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (step : ∀ J S, Fortified A T r J S → ∃ l p, Bud T J l p ∧
      External A (Copies A T (J.erase l) S p) S)
    (n : Narrow A T r J S) :
    ∃ l p, Bud T J l p ∧ External A (Copies A T (J.erase l) S p) S := by
  have w := n.1.1
  by_cases yes : ∃ g, Fits A T J S g
  · obtain ⟨l,p,b⟩ := getBud tree root w.1.1 (by have := w.1.2.1;omega)
    exact ⟨l,p,b,(outsideIff tree root w.1 b).mp yes⟩
  exact step J S ⟨n,jointStages ori tree root w yes,robustCores ori tree root w yes,
    deepBud tree root w.1.1 (fun h => yes (starFit ori tree root w h))⟩

theorem outsideFortified (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (step : ∀ J S, Fortified A T r J S → ∃ l p, Bud T J l p ∧
      External A (Copies A T (J.erase l) S p) S) : OutsideStep A T r :=
  outsideNarrow ori tree root (fun _ _ => fortify ori tree root step)
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
theorem colorFortified [Fintype V] (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (step : (∀ J S, Fortified A T r J S → ∃ l p, Bud T J l p ∧ External A (Copies A T (J.erase l) S p) S))
    (fail : ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Expands A T) :
    (fromRel A).chromaticNumber ≤ ((2*k-3 : ℕ) : ℕ∞) := by
  exact colorNarrow ori tree root (fun _ _ => fortify ori tree root step) fail

theorem h2Fortified (step : ∀ (n : ℕ), 2 ≤ n → ∀ (W : Type) [Fintype W] (D : W → W → Prop),
    (∀ x y, D x y → ¬ D y x) → ((2*n-2 : ℕ) : ℕ∞) ≤ (fromRel D).chromaticNumber →
    ∀ F : Digraph (Fin n), IsOrientedTree F → ∀ r, (∀ v, Relation.ReflTransGen F.Adj r v) →
    ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.ThreeSpine F → ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared D F → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch F → (∀ J S, Fortified D F r J S → ∃ l p, Bud F J l p ∧ External D (Copies D F (J.erase l) S p) S)) : H2 := by
  apply h2Narrow
  intro n hn W i D ori chi F tree r root s p b
  exact fun _ _ => fortify ori tree root (step n hn W D ori chi F tree r root s p b)

end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
open LKS.Spider
variable {V E : Type} {A : V → V → Prop} {k : ℕ} {S C K W U P Z B : Finset V}
  {R : V → Finset V → Prop} {T : Digraph (Fin k)} {D I M J : Finset (Fin k)}
  {r l p : Fin k} {f : Fin k → V} {L : E → Finset V} {Q Y : Finset E}
  {a g : E → V} {u : E}

/- HC03 supplement. The point z may be the private label missing from the
    replacement witness. Promote a leaf into its parent's old role. -/
set_option maxHeartbeats 1100000 in
theorem promoteLeaf (ori : ∀ x y, A x y → ¬ A y x)
    (tree : IsOrientedTree T) (root : ∀ i, Relation.ReflTransGen T.Adj r i)
    (bud : Bud T J l p) (fit : Fits A T (J.erase l) S f)
    {v u : Fin k} (child : Bud T (J.erase l) v u) (see : A (f p) (f u))
    {z : V} (sz : z ∈ S) (out : z ∉ (J.erase l).image f) (edge : A (f v) z)
    (enter : ∀ j ∈ J.erase l, T.Adj j u → A (f j) (f v))
    (leave : ∀ j ∈ J.erase l, j ≠ v → T.Adj u j → A (f v) (f j)) :
    ∃ h, Fits A T J S h := by
  obtain ⟨hv,hu,e,tip⟩ := child
  have uv : u ≠ v := fun t => tip v hv (t ▸ e)
  have pu : p ≠ u := fun t => by subst p;exact ori _ _ see see
  have pv : p ≠ v := fun t => by subst p;exact ori _ _ see (fit.2.2 _ hu _ hv e)
  have fresh (i) (hi : i ∈ J.erase l) : f i ≠ z :=
    fun eq => out (mem_image.mpr ⟨i,hi,eq⟩)
  let g (i : Fin k) := if i = v then z else if i = u then f v else f i
  have ok : Fits A T (J.erase l) S g := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      unfold g
      split_ifs
      · exact sz
      · exact fit.1 hv
      exact fit.1 hi
    · intro i hi j hj eq
      unfold g at eq
      split_ifs at eq with a b c d b c b c
      · exact a.trans b.symm
      · exact (fresh v hv eq.symm).elim
      · exact (fresh j hj eq.symm).elim
      · exact (fresh v hv eq).elim
      · exact d.trans c.symm
      · exact (b (fit.2.1 hv hj eq).symm).elim
      · exact (fresh i hi eq).elim
      · exact (a (fit.2.1 hi hv eq)).elim
      exact fit.2.1 hi hj eq
    intro i hi j hj a
    have n : i ≠ v := fun t => tip j hj (t ▸ a)
    unfold g
    rw [if_neg n]
    by_cases t : j = v
    · subst j
      have b := (OutwardChain.parents tree root).2 _ _ _ a e
      rw [if_pos b,if_pos rfl]
      exact edge
    rw [if_neg t]
    by_cases b : i = u
    · subst i
      have m : j ≠ u := fun c => by subst j;exact tree.1 _ _ a a
      rw [if_pos rfl,if_neg m]
      exact leave j hj t a
    rw [if_neg b]
    split
    next q => exact enter _ hi (q ▸ a)
    next => exact fit.2.2 _ hi _ hj a
  by_contra no
  have hp : p ∈ J.erase l := mem_erase.mpr
    ⟨fun t => bud.2.2.2 _ bud.1 (t ▸ bud.2.2.1),bud.2.1⟩
  have co : Copies A T (J.erase l) S p (f p) ((J.erase l).image g) :=
    ⟨g,ok,by simp [g,pv,pu],rfl⟩
  obtain ⟨j,hj,eq⟩ := mem_image.mp ((pin tree root bud no _ (fit.1 hp) _ co).2 _ (fit.1 hu) see)
  unfold g at eq
  split_ifs at eq with a b
  · exact fresh _ hu eq.symm
  · exact uv (fit.2.1 hv hu eq).symm
  exact b (fit.2.1 hj hu eq)

/- Fix the new vacancy i and require j to occupy c. -/
theorem prescribe (cut : Circuit L Q) {i j : E} (hi : i ∈ Q) (hj : j ∈ Q)
    (ne : j ≠ i) {c : V} (ok : c ∈ L j) :
    (∃ h, Assign L (Q.erase i) h ∧ h j = c) ↔
      ∀ Y ⊆ (Q.erase i).erase j, (Y.biUnion L).card = Y.card → c ∉ Y.biUnion L := by
  have : Nonempty V := ⟨c⟩
  have mj := mem_erase.mpr ⟨ne,hj⟩
  constructor
  · rintro ⟨h,⟨inj,mem⟩,rfl⟩ Y sub size mc
    have s : Y ⊆ Q.erase i := sub.trans (erase_subset _ _)
    have t : Y.image h ⊆ (Y.biUnion L).erase (h j) := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      exact mem_erase.mpr ⟨fun eq => (mem_erase.mp (sub ha)).1 (inj (s ha) mj eq),
        mem_biUnion.mpr ⟨a,ha,mem _ (s ha)⟩⟩
    have bound := card_le_card t
    rw [card_image_of_injOn (fun _ a _ b => inj (s a) (s b))] at bound
    have := card_erase_lt_of_mem mc
    omega
  intro no
  have pay : ∀ Y ⊆ (Q.erase i).erase j, Y.card ≤ (Y.biUnion fun a => (L a).erase c).card := by
    intro Y sub
    have t := cut.2.1 Y (Finset.ssubset_of_subset_of_ssubset (sub.trans (erase_subset _ _))
      (erase_ssubset hi))
    have eq : (Y.biUnion fun a => (L a).erase c) = (Y.biUnion L).erase c := by
      ext
      simp only [mem_erase,mem_biUnion]
      grind
    rw [eq]
    by_cases b : c ∈ Y.biUnion L
    · have := card_erase_add_one b
      have : (Y.biUnion L).card ≠ Y.card := fun h => no Y sub h b
      omega
    rw [erase_eq_of_notMem b]
    exact t
  obtain ⟨h,inj,mem⟩ := matchOn.mp pay
  refine ⟨fun a => if a = j then c else h a,⟨?_,?_⟩,if_pos rfl⟩
  · intro a ha b hb e
    dsimp only at e
    split_ifs at e with x y y
    · exact x.trans y.symm
    · exact ((mem_erase.mp (mem _ (mem_erase.mpr ⟨y,hb⟩))).1 e.symm).elim
    · exact ((mem_erase.mp (mem _ (mem_erase.mpr ⟨x,ha⟩))).1 e).elim
    exact inj (mem_erase.mpr ⟨x,ha⟩) (mem_erase.mpr ⟨y,hb⟩) e
  intro a ha
  dsimp only
  split
  next t => exact t.symm ▸ ok
  next t => exact (mem_erase.mp (mem _ (mem_erase.mpr ⟨t,ha⟩))).2
end HallColor
/- Burr, HC03 reprise. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Two deleted rows and one forbidden point. Uses HallColor, LKS-59 and
   the outward step of @zxcipo753 (#290001). -/
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
variable {E V : Type} {L : E → Finset V} {Q : Finset E} {i j k : E} {c : V}

/-- With c removed, deletion of i,j fails. Diagonal pairs are included. -/
def Together (L : E → Finset V) (Q : Finset E) (c : V) (i j : E) : Prop :=
  i = j ∨ ∃ Y ⊆ Q, i ∉ Y ∧ j ∉ Y ∧ (Y.biUnion L).card = Y.card ∧ c ∈ Y.biUnion L

theorem togetherSymm (h : Together L Q c i j) : Together L Q c j i := by
  rcases h with e|⟨Y,s,a,b,t,m⟩
  · exact Or.inl e.symm
  exact Or.inr ⟨Y,s,b,a,t,m⟩

/-- Two tight subfamilies avoiding one row remain tight on intersection.
    Every shared point survives there, including a prescribed point. -/
theorem sharedTight (cut : Circuit L Q) {X Y : Finset E}
    (sx : X ⊆ Q) (sy : Y ⊆ Q) (hj : j ∈ Q) (x : j ∉ X) (y : j ∉ Y)
    (tx : (X.biUnion L).card = X.card) (ty : (Y.biUnion L).card = Y.card) :
    ((X ∩ Y).biUnion L).card = (X ∩ Y).card ∧
      (X ∩ Y).biUnion L = X.biUnion L ∩ Y.biUnion L := by
  have u := cut.2.1 (X ∪ Y) ⟨union_subset sx sy,fun h => (mem_union.mp (h hj)).elim x y⟩
  have t := cut.2.1 (X ∩ Y) ⟨inter_subset_left.trans sx,fun h => x (mem_inter.mp (h hj)).1⟩
  have incl : (X ∩ Y).biUnion L ⊆ X.biUnion L ∩ Y.biUnion L := by
    intro z hz
    obtain ⟨a,m,w⟩ := mem_biUnion.mp hz
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨a,(mem_inter.mp m).1,w⟩,
      mem_biUnion.mpr ⟨a,(mem_inter.mp m).2,w⟩⟩
  rw [union_biUnion] at u
  have := card_le_card incl
  have := card_union_add_card_inter X Y
  have := card_union_add_card_inter (X.biUnion L) (Y.biUnion L)
  exact ⟨by omega,eq_of_subset_of_card_le incl (by omega)⟩

theorem togetherTrans (cut : Circuit L Q) (hj : j ∈ Q)
    (a : Together L Q c i j) (b : Together L Q c j k) : Together L Q c i k := by
  rcases a with rfl|⟨X,sx,ni,nj,tx,cx⟩
  · exact b
  rcases b with rfl|⟨Y,sy,mj,mk,ty,cy⟩
  · exact Or.inr ⟨X,sx,ni,nj,tx,cx⟩
  obtain ⟨t,e⟩ := sharedTight cut sx sy hj nj mj tx ty
  exact Or.inr ⟨X ∩ Y,inter_subset_left.trans sx,fun h => ni (mem_inter.mp h).1,
    fun h => mk (mem_inter.mp h).2,t,e.symm ▸ mem_inter.mpr ⟨cx,cy⟩⟩

/-- No assumption that c occurs in either deleted row. -/
theorem twoVacancies (cut : Circuit L Q) (hi : i ∈ Q) (_hj : j ∈ Q) :
    ¬ Together L Q c i j ↔ i ≠ j ∧
      ∃ g, Assign (fun a => (L a).erase c) ((Q.erase i).erase j) g := by
  have : Nonempty V := ⟨c⟩
  have eq (Y : Finset E) :
      (Y.biUnion fun a => (L a).erase c) = (Y.biUnion L).erase c := by
    ext
    simp only [mem_erase,mem_biUnion]
    grind
  constructor
  · intro h
    refine ⟨fun t => h (.inl t),matchOn.mp ?_⟩
    intro Y sub
    have s := sub.trans (erase_subset _ _)
    have u := cut.2.1 Y (Finset.ssubset_of_subset_of_ssubset s (erase_ssubset hi))
    rw [eq]
    by_cases m : c ∈ Y.biUnion L
    · have := card_erase_add_one m
      have ne : (Y.biUnion L).card ≠ Y.card := fun t => h (.inr
        ⟨Y,s.trans (erase_subset _ _),fun y => (mem_erase.mp (s y)).1 rfl,
          fun y => (mem_erase.mp (sub y)).1 rfl,t,m⟩)
      omega
    rwa [erase_eq_of_notMem m]
  rintro ⟨ne,g,h⟩ (e|⟨Y,s,n,m,t,u⟩)
  · exact ne e
  have l : Y ⊆ (Q.erase i).erase j := by
    intro a ha
    exact mem_erase.mpr ⟨fun e => m (e ▸ ha),mem_erase.mpr ⟨fun e => n (e ▸ ha),s ha⟩⟩
  have r := matchOn.mpr ⟨g,h⟩ Y l
  rw [eq] at r
  have := card_erase_add_one u
  omega

theorem otherClass (cut : Circuit L Q) (hi : i ∈ Q) (hc : c ∈ Q.biUnion L) :
    ∃ j ∈ Q, c ∈ L j ∧ ¬ Together L Q c i j := by
  have : Nonempty V := ⟨c⟩
  obtain ⟨g,h⟩ := (matchOn (Y := Q.erase i) (L := L)).mp
    (fun _ s => cut.2.1 _ (Finset.ssubset_of_subset_of_ssubset s (erase_ssubset hi)))
  have eq : (Q.erase i).image g = Q.biUnion L := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨a,(mem_erase.mp ha).2,h.2 _ ha⟩
    rw [card_image_of_injOn h.1]
    have := cut.1
    have := card_erase_add_one hi
    omega
  obtain ⟨j,m,e⟩ := mem_image.mp (eq.symm ▸ hc : c ∈ (Q.erase i).image g)
  have hj := (mem_erase.mp m).2
  refine ⟨j,hj,e ▸ h.2 _ m,(twoVacancies cut hi hj).mpr
    ⟨(mem_erase.mp m).1.symm,g,fun _ a _ b => h.1 (mem_erase.mp a).2 (mem_erase.mp b).2,?_⟩⟩
  intro a ha
  obtain ⟨n,b⟩ := mem_erase.mp ha
  exact mem_erase.mpr ⟨fun t => n (h.1 b m (t.trans e.symm)),h.2 _ b⟩
end HallColor

namespace HallColor
open scoped Classical
variable {E V : Type} {A : V → V → Prop} {n : ℕ} {T : Digraph (Fin n)}
  {r : Fin n} {I J : Finset (Fin n)} {S : Finset V} {Q : Finset E}
  {c x : V} {i j : E} {f : Fin n → V} {b : E → Fin n} {idx : Fin n → E}

/-- Local tests on the base, plus protection of any other request from
    the same parent. There is no condition A (f (b j)) c. -/
def CanTake (A : V → V → Prop) (T : Digraph (Fin n)) (I : Finset (Fin n))
    (S : Finset V) (f : Fin n → V) (Q : Finset E) (b : E → Fin n) (c : V) (j : E) :=
  (∀ v ∈ I, T.Adj v (b j) → A (f v) c) ∧
  (∀ v ∈ I, T.Adj (b j) v → A c (f v)) ∧
  (∀ t ∈ Q, t ≠ j → b t = b j →
    ∀ z ∈ rows A S (I.image f) (f ∘ b) t, z ≠ c → A c z)

theorem takeBase (tree : IsOrientedTree T) (fit : Fits A T I S f)
    (sc : c ∈ S) (nc : c ∉ I.image f) (ready : CanTake A T I S f Q b c j) :
    Fits A T I S (fun v => if v = b j then c else f v) := by
  have ne (v) (m : v ∈ I) : f v ≠ c := fun e => nc (mem_image.mpr ⟨v,m,e⟩)
  refine ⟨?_,?_,?_⟩
  · intro v m
    dsimp only
    split
    · exact sc
    exact fit.1 m
  · intro u m v l e
    dsimp only at e
    split_ifs at e with a t t
    · exact a.trans t.symm
    · exact (ne v l e.symm).elim
    · exact (ne u m e).elim
    exact fit.2.1 m l e
  intro u m v l e
  dsimp only
  split_ifs with a t t
  · have eq := a.trans t.symm
    exact (tree.1 _ _ (show T.Adj u u from eq.symm ▸ e) (show T.Adj u u from eq.symm ▸ e)).elim
  · exact ready.2.1 v l (a ▸ e)
  · exact ready.1 u m (t ▸ e)
  exact fit.2.2 _ m _ l e

/- Put the released parent in row i, x in row j, and c in the base.
    This works even if j could never receive c as an ordinary leaf. -/
set_option maxHeartbeats 1200000 in
theorem crossPromote (ori : ∀ v w, A v w → ¬ A w v) (tree : IsOrientedTree T)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (leaves : LeafIndex T J I Q b idx) (fit : Fits A T I S f)
    (base : ∀ t ∈ Q, b t ∈ I)
    (cut : Circuit (rows A S (I.image f) (f ∘ b)) Q)
    (hc : c ∈ Q.biUnion (rows A S (I.image f) (f ∘ b)))
    (sx : x ∈ S) (out : x ∉ I.image f) (free : x ∉ Q.biUnion (rows A S (I.image f) (f ∘ b)))
    (cx : A c x) (hi : i ∈ Q) (hj : j ∈ Q)
    (sep : ¬ Together (rows A S (I.image f) (f ∘ b)) Q c i j)
    (arc : A (f (b i)) (f (b j))) (ready : CanTake A T I S f Q b c j) :
    ∃ h, Fits A T J S h := by
  let L := rows A S (I.image f) (f ∘ b)
  have sc : c ∈ S \ I.image f := by
    obtain ⟨t,_,m⟩ := mem_biUnion.mp hc
    exact (mem_filter.mp m).1
  obtain ⟨cs,cn⟩ := mem_sdiff.mp sc
  have xc : x ≠ c := fun e => free (e.symm ▸ hc)
  have ji : b i ≠ b j := fun e => by rw [e] at arc; exact ori _ _ arc arc
  let h (v : Fin n) := if v = b j then c else f v
  have fh : Fits A T I S h := takeBase tree fit cs cn ready
  have miss (z) (a : z ≠ c) (u : z ∉ I.image f) : z ∉ I.image h := by
    intro m
    obtain ⟨v,l,e⟩ := mem_image.mp m
    unfold h at e
    split at e
    · exact a e.symm
    exact u (mem_image.mpr ⟨v,l,e⟩)
  have bj := base _ hj
  have old := mem_image_of_mem f bj
  have gone : f (b j) ∉ I.image h := by
    intro m
    obtain ⟨v,l,e⟩ := mem_image.mp m
    unfold h at e
    split at e
    · exact cn (e.symm ▸ old)
    next a => exact a (fit.2.1 l bj e)
  obtain ⟨_,g,ass⟩ := (twoVacancies cut hi hj).mp sep
  let D := (Q.erase i).erase j
  let u (t : E) := if t = i then f (b j) else if t = j then x else g t
  have aux (t : E) (m : t ∈ D) : g t ∉ I.image f ∧ g t ≠ x ∧ g t ≠ c ∧ g t ∈ L t := by
    obtain ⟨e,z⟩ := mem_erase.mp (ass.2 _ m)
    exact ⟨(mem_sdiff.mp (mem_filter.mp z).1).2,fun r => free (mem_biUnion.mpr
      ⟨t,(mem_erase.mp (mem_erase.mp m).2).2,r ▸ z⟩),e,z⟩
  have md (t : E) (ht : t ∈ Q) (ni : t ≠ i) (nj : t ≠ j) : t ∈ D :=
    mem_erase.mpr ⟨nj,mem_erase.mpr ⟨ni,ht⟩⟩
  have inj : Set.InjOn u Q := by
    intro s hs t ht e
    unfold u at e
    split_ifs at e with a d w l d w d w
    · exact a.trans d.symm
    · exact (out (e ▸ old)).elim
    · exact ((aux t (md t ht d w)).1 (e ▸ old)).elim
    · exact (out (e.symm ▸ old)).elim
    · exact l.trans w.symm
    · exact ((aux t (md t ht d w)).2.1 e.symm).elim
    · exact ((aux s (md s hs a l)).1 (e.symm ▸ old)).elim
    · exact ((aux s (md s hs a l)).2.1 e).elim
    exact ass.1 (md s hs a l) (md t ht d w) e
  refine glueRows (a := h ∘ b) (g := u) tree root leaves fh (fun _ _ => rfl) ⟨inj,?_⟩
  intro t ht
  apply mem_filter.mpr
  change u t ∈ S \ I.image h ∧ A (h (b t)) (u t)
  unfold u
  split
  next e =>
    subst t
    exact ⟨mem_sdiff.mpr ⟨fit.1 bj,gone⟩,by simpa only [h,if_neg ji] using arc⟩
  next a =>
    split
    next e =>
      subst t
      exact ⟨mem_sdiff.mpr ⟨sx,miss x xc out⟩,by simpa only [h,if_pos rfl] using cx⟩
    next l =>
      obtain ⟨v,_,nc,m⟩ := aux t (md t ht a l)
      obtain ⟨sz,ed⟩ := mem_filter.mp m
      refine ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp sz).1,miss _ nc v⟩,?_⟩
      unfold h
      split
      next eq => exact ready.2.2 t ht l eq _ m nc
      exact ed
end HallColor

namespace HallColor
open scoped Classical
variable {E V : Type} {A : V → V → Prop} {n : ℕ} {T : Digraph (Fin n)}
  {r : Fin n} {I J : Finset (Fin n)} {S Z P B : Finset V} {Q : Finset E}
  {c x : V} {f : Fin n → V} {b : E → Fin n} {idx : Fin n → E} {a : E → V}

/-- Every nontrivial partition has an arc with a usable head crossing it.
    The orientation of that arc matters, the order of the two parts does not. -/
def Crosses (Q : Finset E) (R : E → E → Prop) :=
  ∀ U ⊂ Q, U.Nonempty → ∃ i ∈ Q, ∃ j ∈ Q, R i j ∧ ¬ (i ∈ U ↔ j ∈ U)

theorem classCut {L : E → Finset V} (cut : Circuit L Q) (hc : c ∈ Q.biUnion L) :
    ∃ U ⊂ Q, U.Nonempty ∧
      ∀ i ∈ Q, ∀ j ∈ Q, Together L Q c i j → (i ∈ U ↔ j ∈ U) := by
  obtain ⟨i,hi,_⟩ := mem_biUnion.mp hc
  obtain ⟨j,hj,_,sep⟩ := otherClass cut hi hc
  let U := Q.filter (Together L Q c i)
  refine ⟨U,⟨filter_subset _ _,fun s => sep (mem_filter.mp (s hj)).2⟩,
    ⟨i,mem_filter.mpr ⟨hi,.inl rfl⟩⟩,?_⟩
  intro p hp q hq t
  exact ⟨fun m => mem_filter.mpr ⟨hq,togetherTrans cut hp (mem_filter.mp m).2 t⟩,
    fun m => mem_filter.mpr ⟨hp,togetherTrans cut hq (mem_filter.mp m).2 (togetherSymm t)⟩⟩

theorem connectedPromote (ori : ∀ v w, A v w → ¬ A w v) (tree : IsOrientedTree T)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (leaves : LeafIndex T J I Q b idx) (fit : Fits A T I S f)
    (base : ∀ t ∈ Q, b t ∈ I)
    (cut : Circuit (rows A S (I.image f) (f ∘ b)) Q)
    (hc : c ∈ Q.biUnion (rows A S (I.image f) (f ∘ b)))
    (sx : x ∈ S) (out : x ∉ I.image f) (free : x ∉ Q.biUnion (rows A S (I.image f) (f ∘ b)))
    (cx : A c x)
    (conn : Crosses Q (fun i j => A (f (b i)) (f (b j)) ∧ CanTake A T I S f Q b c j)) :
    ∃ h, Fits A T J S h := by
  obtain ⟨U,s,m,p⟩ := classCut cut hc
  obtain ⟨i,hi,j,hj,⟨e,t⟩,d⟩ := conn _ s m
  exact crossPromote ori tree root leaves fit base cut hc sx out free cx hi hj
    (fun h => d (p _ hi _ hj h)) e t

theorem partWeight (ori : ∀ v w, A v w → ¬ A w v)
    (cut : Circuit (rows A S Z a) Q) (eq : P = Q.image a)
    (ps : P ⊆ Z) (pred : ∀ y ∈ P, ∃ v ∈ Z, v ∉ P ∧ A v y)
    (sub : B ⊆ P) (ne : B.Nonempty) (closed : ∀ u ∈ B, ∀ v ∈ P, A u v → v ∈ B) :
    (P.card+1)/2 ≤ ∑ v ∈ B, weight A S (Z.card + Q.card) P.card v := by
  apply massBound ori ne
  · have := card_le_card sub
    omega
  intro v hv
  have m : v ∈ (P ∩ Q.image a) ∩ B :=
    mem_inter.mpr ⟨mem_inter.mpr ⟨sub hv,eq ▸ sub hv⟩,hv⟩
  have e := exposedCost (F := ∅) cut ps pred
    (fun _ h => closed _ (mem_inter.mp h).2) (empty_subset _) (by simp) m ori
  have ep : P ∩ Q.image a = P := by rw [← eq,inter_self]
  rw [ep,inter_eq_right.mpr sub] at e
  unfold weight
  omega

/-- A disconnected set of parents pays twice. The two parts can be very unequal. -/
theorem splitWeight (ori : ∀ v w, A v w → ¬ A w v)
    (cut : Circuit (rows A S Z a) Q) (inj : Set.InjOn a Q)
    (ps : Q.image a ⊆ Z) (pred : ∀ y ∈ Q.image a, ∃ v ∈ Z, v ∉ Q.image a ∧ A v y)
    (disc : ¬ Crosses Q (fun i j => A (a i) (a j))) :
    2 * (((Q.image a).card+1)/2) ≤
      ∑ v ∈ Q.image a, weight A S (Z.card + Q.card) (Q.image a).card v := by
  unfold Crosses at disc
  push Not at disc
  obtain ⟨U,s,m,e⟩ := disc
  let P := Q.image a
  let B := U.image a
  have sub : B ⊆ P := image_mono a s.1
  have test (i) (hi : i ∈ Q) : a i ∈ B ↔ i ∈ U := by
    refine ⟨fun h => ?_,fun w => mem_image_of_mem _ w⟩
    obtain ⟨j,hj,t⟩ := mem_image.mp h
    exact inj (s.1 hj) hi t ▸ hj
  have both (v) (hv : v ∈ P) (w) (hw : w ∈ P) (a' : A v w) : v ∈ B ↔ w ∈ B := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    rw [test i hi,test j hj]
    exact e i hi j hj a'
  have ne : (P \ B).Nonempty := by
    obtain ⟨i,hi,mi⟩ := Finset.exists_of_ssubset s
    exact ⟨a i,mem_sdiff.mpr ⟨mem_image_of_mem _ hi,fun h => mi ((test i hi).mp h)⟩⟩
  have m1 := partWeight ori cut rfl ps pred sub (m.image a)
    (fun v h w j t => (both v (sub h) w j t).mp h)
  have m2 := partWeight ori cut rfl ps pred (show P \ B ⊆ P from sdiff_subset) ne
    (fun v h w j t => mem_sdiff.mpr ⟨j,fun z => (mem_sdiff.mp h).2
      ((both v (mem_sdiff.mp h).1 w j t).mpr z)⟩)
  rw [two_mul,← sum_sdiff sub]
  exact Nat.add_le_add m2 m1
end HallColor

namespace HallColor
open scoped Classical
variable {E V : Type} {A : V → V → Prop} {n : ℕ} {T : Digraph (Fin n)}
  {r l : Fin n} {I J M : Finset (Fin n)} {S W : Finset V} {Q : Finset E}
  {c x y : V} {f : Fin n → V} {b : E → Fin n} {idx : Fin n → E}

theorem promoteOrDouble (ori : ∀ v w, A v w → ¬ A w v) (tree : IsOrientedTree T)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (leaves : LeafIndex T J I Q b idx) (fit : Fits A T I S f)
    (base : ∀ t ∈ Q, b t ∈ I)
    (cut : Circuit (rows A S (I.image f) (f ∘ b)) Q)
    (hc : c ∈ Q.biUnion (rows A S (I.image f) (f ∘ b)))
    (sx : x ∈ S) (out : x ∉ I.image f) (free : x ∉ Q.biUnion (rows A S (I.image f) (f ∘ b)))
    (cx : A c x) (one : Set.InjOn b Q)
    (pred : ∀ y ∈ Q.image (f ∘ b), ∃ v ∈ I.image f, v ∉ Q.image (f ∘ b) ∧ A v y)
    (all : ∀ j ∈ Q, CanTake A T I S f Q b c j) :
    (∃ h, Fits A T J S h) ∨ 2 * ((Q.card+1)/2) ≤
      ∑ v ∈ Q.image (f ∘ b), weight A S (I.card + Q.card) Q.card v := by
  by_cases conn : Crosses Q (fun i j => A (f (b i)) (f (b j)))
  · left
    apply connectedPromote ori tree root leaves fit base cut hc sx out free cx
    intro U s m
    obtain ⟨i,hi,j,hj,e,d⟩ := conn U s m
    exact ⟨i,hi,j,hj,⟨e,all j hj⟩,d⟩
  right
  have inj : Set.InjOn (f ∘ b) Q :=
    fun _ h _ k e => one h k (fit.2.1 (base _ h) (base _ k) e)
  have ps : Q.image (f ∘ b) ⊆ I.image f := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem _ (base _ hi)
  have h := splitWeight ori cut inj ps pred conn
  rwa [card_image_of_injOn inj,card_image_of_injOn fit.2.1] at h

theorem sameCircuit {L L' : E → Finset V} (cut : Circuit L Q)
    (same : ∀ Y ⊆ Q, Y.biUnion L' = Y.biUnion L) : Circuit L' Q := by
  have eq := same Q (Subset.refl _)
  refine ⟨by rw [eq];exact cut.1,fun Y s => ?_,fun i h => ?_⟩
  · rw [same _ s.1]
    exact cut.2.1 _ s
  rw [eq,same _ (erase_subset _ _)]
  exact cut.2.2 _ h

/- Absorb all already matched requests outside the circuit into the base.
   No new assumption about the identity of an exposed parent. -/
set_option maxHeartbeats 1300000 in
theorem exposeFrame (mark : Marks T J I M) (om : l ∈ J \ I)
    (w : Exposed A T J I M S l y W) :
    ∃ (H : Finset (Fin n)) (f : Fin n → V) (Q : Finset ↥(J \ I))
      (b : ↥(J \ I) → Fin n) (idx : Fin n → ↥(J \ I)),
      I ⊆ H ∧ LeafIndex T J H Q b idx ∧ Fits A T H S f ∧
      (∀ t ∈ Q, b t ∈ H) ∧ y ∈ Q.image (f ∘ b) ∧
      Circuit (rows A S (H.image f) (f ∘ b)) Q ∧
      W = H.image f ∪ Q.biUnion (rows A S (H.image f) (f ∘ b)) ∧
      H.card + Q.card = J.card := by
  obtain ⟨f,b,Q,fit,rfl,hb,cut,hy⟩ := w
  let u : ↥(J \ I) := ⟨l,om⟩
  let g (i : ↥(J \ I)) := f i.val
  let L := rows A S (I.image f) (f ∘ b)
  have small : I ⊆ J.erase l := fun i hi => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp om).2 (e ▸ hi),mark.1.1 hi⟩
  have vs (i : ↥(J \ I)) (m : i ≠ u) : i.val ∈ J.erase l :=
    mem_erase.mpr ⟨fun e => m (Subtype.ext e),(mem_sdiff.mp i.2).1⟩
  have vac : Vacant L u g := by
    refine vacOf (fun i hi j hj e => Subtype.ext (fit.2.1 (vs i hi) (vs j hj) e)) ?_
    intro i n
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨fit.1 (vs i n),?_⟩,
      fit.2.2 _ (small (hb i).1) _ (vs i n) (hb i).2⟩
    intro t
    obtain ⟨j,hj,e⟩ := mem_image.mp t
    exact (mem_sdiff.mp i.2).2 (fit.2.1 (small hj) (vs i n) e ▸ hj)
  have uq : u ∈ Q := (deficitOne vac Q).2 (Nat.lt_of_succ_le cut.1.le)
  have eq : (Q.erase u).image g = Q.biUnion L := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨i,(mem_erase.mp hi).2,vac.2 _ (mem_erase.mp hi).1⟩
    have inj : Set.InjOn g (Q.erase u) := by
      intro i hi j hj e
      exact Subtype.ext (fit.2.1 (vs i (mem_erase.mp hi).1) (vs j (mem_erase.mp hj).1) e)
    rw [card_image_of_injOn inj]
    have e : (Q.biUnion L).card + 1 = Q.card := cut.1
    have := card_erase_add_one uq
    omega
  let H := J \ Q.image Subtype.val
  have ih : I ⊆ H := by
    intro a m
    refine mem_sdiff.mpr ⟨mark.1.1 m,?_⟩
    rintro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    exact (mem_sdiff.mp i.2).2 (e.symm ▸ m)
  have hs : H ⊆ J.erase l := by
    intro v hv
    exact mem_erase.mpr ⟨fun t => (mem_sdiff.mp hv).2
      (t.symm ▸ (mem_image_of_mem Subtype.val uq : l ∈ Q.image Subtype.val)),(mem_sdiff.mp hv).1⟩
  have fH : Fits A T H S f := ⟨fun _ a => fit.1 (hs a),
    fun _ a _ d => fit.2.1 (hs a) (hs d),fun _ a _ d => fit.2.2 _ (hs a) _ (hs d)⟩
  have recov (v) (m : v ∈ J \ H) : ∃ i ∈ Q, i.val = v := by
    apply mem_image.mp
    by_contra h
    exact (mem_sdiff.mp m).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,h⟩)
  let ix (v : Fin n) : ↥(J \ I) := if h : v ∈ J \ I then ⟨v,h⟩ else u
  have back (v) (m : v ∈ J \ H) : (ix v).val = v ∧ ix v ∈ Q := by
    obtain ⟨i,h,rfl⟩ := recov v m
    simp only [ix,dif_pos i.2,Subtype.coe_eta,h,and_self]
  have ls : LeafIndex T J H Q b ix := by
    refine ⟨sdiff_subset,fun _ _ a d e => ih (mark.2.1 _ _ a d e),?_,?_⟩
    · intro v hv z hz e
      exact (back _ hv).1.symm.trans ((congrArg Subtype.val e).trans (back _ hz).1)
    intro v hv
    exact ⟨(back v hv).2,by have e := (hb (ix v)).2; rwa [(back v hv).1] at e⟩
  have fresh (z) (m : z ∈ Q.biUnion L) : z ∉ H.image f := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (eq.symm ▸ m : z ∈ (Q.erase u).image g)
    intro z
    obtain ⟨v,hv,e⟩ := mem_image.mp z
    exact (mem_sdiff.mp hv).2 (fit.2.1 (hs hv) (vs i (mem_erase.mp hi).1) e ▸
      mem_image_of_mem _ (mem_erase.mp hi).2)
  let L' := rows A S (H.image f) (f ∘ b)
  have same (Y : Finset ↥(J \ I)) (s : Y ⊆ Q) : Y.biUnion L' = Y.biUnion L := by
    ext z
    constructor
    · intro m
      obtain ⟨i,h,e⟩ := mem_biUnion.mp m
      obtain ⟨p,a⟩ := mem_filter.mp e
      obtain ⟨sz,d⟩ := mem_sdiff.mp p
      exact mem_biUnion.mpr ⟨i,h,mem_filter.mpr ⟨mem_sdiff.mpr ⟨sz,fun t => d (image_mono f ih t)⟩,a⟩⟩
    intro m
    obtain ⟨i,h,e⟩ := mem_biUnion.mp m
    obtain ⟨p,a⟩ := mem_filter.mp e
    exact mem_biUnion.mpr ⟨i,h,mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,
      fresh _ (mem_biUnion.mpr ⟨i,s h,e⟩)⟩,a⟩⟩
  have sameQ := same Q (Subset.refl _)
  have cut' : Circuit L' Q := sameCircuit cut same
  refine ⟨H,f,Q,b,ix,ih,ls,fH,fun t _ => ih (hb t).1,(mem_inter.mp hy).2,cut',?_,?_⟩
  · change _ = H.image f ∪ Q.biUnion L'
    rw [sameQ,← eq]
    apply Subset.antisymm
    · intro z m
      obtain ⟨v,hv,rfl⟩ := mem_image.mp m
      by_cases h : v ∈ H
      · exact mem_union_left _ (mem_image_of_mem f h)
      obtain ⟨i,hi,e⟩ := recov v (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,h⟩)
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_erase.mpr
        ⟨fun t => (mem_erase.mp hv).1 (e.symm.trans (congrArg Subtype.val t)),hi⟩,congrArg f e⟩)
    apply union_subset (image_mono f hs)
    intro z m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem _ (vs i (mem_erase.mp hi).1)
  have sub : Q.image Subtype.val ⊆ J := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact (mem_sdiff.mp i.2).1
  have := card_sdiff_add_card_eq_card sub
  rwa [card_image_of_injective _ Subtype.val_injective] at this
end HallColor

namespace HallColor
open scoped Classical
variable {E V : Type} {A : V → V → Prop} {n : ℕ} {T : Digraph (Fin n)}
  {r l : Fin n} {I J M : Finset (Fin n)} {S W C K : Finset V} {Q : Finset E}
  {c x y : V} {f : Fin n → V} {b : E → Fin n} {idx : Fin n → E}

def TakesRole (A : V → V → Prop) (T : Digraph (Fin n)) (I : Finset (Fin n))
    (f : Fin n → V) (x : V) (u : Fin n) :=
  (∀ v ∈ I, T.Adj v u → A (f v) x) ∧ (∀ v ∈ I, T.Adj u v → A x (f v))

theorem baseEscape (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (leaves : LeafIndex T J I Q b idx) (fit : Fits A T I S f)
    (cut : Circuit (rows A S (I.image f) (f ∘ b)) Q)
    (sx : x ∈ S) (out : x ∉ I.image f) (free : x ∉ Q.biUnion (rows A S (I.image f) (f ∘ b)))
    {u : Fin n} (hu : u ∈ I) (cx : A (f u) x) (ready : TakesRole A T I f x u)
    (seen : ∃ y ∈ Q.image (f ∘ b), A y (f u)) : ∃ h, Fits A T J S h := by
  have na : f u ∉ Q.image (f ∘ b) := by
    intro m
    obtain ⟨j,h,e⟩ := mem_image.mp m
    exact free (mem_biUnion.mpr ⟨j,h,mem_filter.mpr ⟨mem_sdiff.mpr ⟨sx,out⟩,e.symm ▸ cx⟩⟩)
  obtain ⟨v,m,e⟩ := seen
  let h (i : Fin n) := if i = u then x else f i
  have fh : Fits A T I S h :=
    takeBase (b := id) (Q := ∅) (j := u) tree fit sx out ⟨ready.1,ready.2,by simp⟩
  refine releaseTree tree root leaves cut ⟨h,fh,?_,?_,?_⟩
    (fit.1 hu) (mem_image_of_mem f hu) m e
  · intro i hi
    exact if_neg (fun t => na (mem_image.mpr ⟨i,hi,congrArg f t⟩))
  · apply Finset.disjoint_left.mpr
    intro z hz n
    obtain ⟨i,hi,rfl⟩ := mem_image.mp n
    unfold h at hz
    split at hz
    · exact free hz
    obtain ⟨a,_,d⟩ := mem_biUnion.mp hz
    exact (mem_sdiff.mp (mem_filter.mp d).1).2 (mem_image_of_mem f hi)
  intro m'
  obtain ⟨i,hi,d⟩ := mem_image.mp m'
  unfold h at d
  split at d
  · exact out (d.symm ▸ mem_image_of_mem f hu)
  next n => exact n (fit.2.1 hi hu d)

/-- Necessary restrictions on each occupied predecessor of x. -/
def Stopped (A : V → V → Prop) (T : Digraph (Fin n)) (I : Finset (Fin n))
    (S : Finset V) (f : Fin n → V) (Q : Finset E) (b : E → Fin n) (c x : V) :=
  c ∉ Q.image (f ∘ b) ∧
  ((∃ u ∈ I, f u = c ∧ ((∃ y ∈ Q.image (f ∘ b), A y c) → ¬ TakesRole A T I f x u)) ∨
   (c ∈ Q.biUnion (rows A S (I.image f) (f ∘ b)) ∧
    (∀ i ∈ Q, ∀ j ∈ Q, A (f (b i)) (f (b j)) → CanTake A T I S f Q b c j →
      Together (rows A S (I.image f) (f ∘ b)) Q c i j) ∧
    ¬ Crosses Q (fun i j => A (f (b i)) (f (b j)) ∧ CanTake A T I S f Q b c j) ∧
    (Set.InjOn b Q →
      (∀ y ∈ Q.image (f ∘ b), ∃ v ∈ I.image f, v ∉ Q.image (f ∘ b) ∧ A v y) →
      (∀ j ∈ Q, CanTake A T I S f Q b c j) →
      2 * ((Q.card+1)/2) ≤ ∑ v ∈ Q.image (f ∘ b), weight A S (I.card + Q.card) Q.card v)))

theorem stoppedOfFailure (ori : ∀ v w, A v w → ¬ A w v) (tree : IsOrientedTree T)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v) (no : ¬ ∃ h, Fits A T J S h)
    (leaves : LeafIndex T J I Q b idx) (fit : Fits A T I S f)
    (base : ∀ t ∈ Q, b t ∈ I)
    (cut : Circuit (rows A S (I.image f) (f ∘ b)) Q)
    (eq : W = I.image f ∪ Q.biUnion (rows A S (I.image f) (f ∘ b)))
    (sx : x ∈ S) (out : x ∉ W) (hc : c ∈ W) (cx : A c x) : Stopped A T I S f Q b c x := by
  subst W
  have s := Finset.subset_union_left (s₁ := I.image f) (s₂ := Q.biUnion (rows A S (I.image f) (f ∘ b)))
  have t := Finset.subset_union_right (s₁ := I.image f) (s₂ := Q.biUnion (rows A S (I.image f) (f ∘ b)))
  have p := fun h => out (s h)
  have z := fun h => out (t h)
  refine ⟨notExposed s t sx out cx,?_⟩
  rcases mem_union.mp hc with h|h
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact Or.inl ⟨u,hu,rfl,fun seen takes => no
      (baseEscape tree root leaves fit cut sx p z hu cx takes seen)⟩
  right
  refine ⟨h,?_,fun con => no (connectedPromote ori tree root leaves fit base cut h sx p z cx con),?_⟩
  · intro i hi j hj arc ready
    by_contra sep
    exact no (crossPromote ori tree root leaves fit base cut h sx p z cx hi hj sep arc ready)
  intro inj pred all
  exact (promoteOrDouble ori tree root leaves fit base cut h sx p z cx inj pred all).resolve_left no
end HallColor

namespace HallColor
open scoped Classical
variable {V : Type} {A : V → V → Prop} {n : ℕ} {T : Digraph (Fin n)}
  {r l : Fin n} {I J M : Finset (Fin n)} {S W C K : Finset V} {x : V}

/-- Same transversal for both sides. The new copies, circuits and labels may differ. -/
def SideBarrier (A : V → V → Prop) (T : Digraph (Fin n)) (J S₀ M : Finset (Fin n))
    (S : Finset V) (l : Fin n) (K : Finset V) (x : V) :=
  let R := fun y W => Pinned A S K y W ∧ Exposed A T J S₀ M S l y W
  ∃ C ⊆ K.erase x, Hit R (K.erase x) C ∧ (∃ W, R x W ∧ ∀ v ∈ W, v ∉ C) ∧
    ∃ d : V → ℕ, (∀ v ∈ C, d v < 2) ∧ (∀ v ∈ C, ∀ w ∈ C, A v w → d v ≠ d w) ∧
    ∀ m < 2, ∃ y ∈ K, y ≠ x ∧ y ∉ C ∧ ¬ A y x ∧ ∃ W, R y W ∧ x ∉ W ∧
      (W ∩ C).Nonempty ∧
      ∃ (H : Finset (Fin n)) (f : Fin n → V) (Q : Finset ↥(J \ S₀))
        (b : ↥(J \ S₀) → Fin n) (idx : Fin n → ↥(J \ S₀)),
        S₀ ⊆ H ∧ LeafIndex T J H Q b idx ∧ Fits A T H S f ∧
        (∀ t ∈ Q, b t ∈ H) ∧ y ∈ Q.image (f ∘ b) ∧
        Circuit (rows A S (H.image f) (f ∘ b)) Q ∧
        W = H.image f ∪ Q.biUnion (rows A S (H.image f) (f ∘ b)) ∧
        H.card + Q.card = J.card ∧
        ∀ c ∈ W ∩ C, A c x ∧ d c = m ∧ Stopped A T H S f Q b c x

theorem sideBarrier (ori : ∀ v w, A v w → ¬ A w v) (tree : IsOrientedTree T)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v) (no : ¬ ∃ h, Fits A T J S h)
    (mark : Marks T J I M) (om : l ∈ J \ I)
    {D : Finset V} (ds : D ⊆ S)
    (obs : Obstruction A (fun y W => Pinned A S D y W ∧ Exposed A T J I M S l y W) D K)
    (hx : x ∈ K) : SideBarrier A T J I M S l K x := by
  have tight := obs.2.2.1
  have lock := obs.2.2.2.1
  obtain ⟨C,s,⟨d,bd,paint⟩,hit,W,w,av⟩ := privateCopy tight hx
  refine ⟨C,s,?_,⟨W,⟨⟨hx,w.1.2⟩,w.2⟩,av⟩,d,bd,paint,?_⟩
  · rintro y my Z ⟨⟨_,e⟩,z⟩
    exact hit y my Z ⟨⟨obs.1 (mem_erase.mp my).2,e⟩,z⟩
  intro m hm
  obtain ⟨y,hy,ne,ny,nx,U,uw,out,side,non⟩ :=
    privateSides ori tight lock hx s hit w av bd paint _ hm
  obtain ⟨H,f,Q,b,idx,ih,ls,fit,base,exp,cut,eq,size⟩ := exposeFrame mark om uw.2
  refine ⟨y,hy,ne,ny,nx,U,⟨⟨hy,uw.1.2⟩,uw.2⟩,out,non,
    H,f,Q,b,idx,ih,ls,fit,base,exp,cut,eq,size,?_⟩
  intro c hc
  obtain ⟨e,t⟩ := side c hc
  exact ⟨e,t,stoppedOfFailure ori tree root no ls fit base cut eq
    (ds (obs.1 hx)) out (mem_inter.mp hc).1 e⟩

def Paired (A : V → V → Prop) (T : Digraph (Fin n)) (r : Fin n)
    (J : Finset (Fin n)) (S : Finset V) :=
  Fortified A T r J S ∧
  ∀ I M, Marks T J I M → ∀ l ∈ J \ I, ∀ D ⊆ S, ∀ K,
    Obstruction A (fun y W => Pinned A S D y W ∧ Exposed A T J I M S l y W) D K →
      ∀ x ∈ K, SideBarrier A T J I M S l K x

theorem pairStep (ori : ∀ v w, A v w → ¬ A w v) (tree : IsOrientedTree T)
    (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (step : ∀ J S, Paired A T r J S → ∃ l p, Bud T J l p ∧
      External A (Copies A T (J.erase l) S p) S)
    (fort : Fortified A T r J S) :
    ∃ l p, Bud T J l p ∧ External A (Copies A T (J.erase l) S p) S := by
  by_cases yes : ∃ g, Fits A T J S g
  · obtain ⟨l,p,b,_⟩ := fort.2.2.2
    exact ⟨l,p,b,(outsideIff tree root fort.1.1.1.1 b).mp yes⟩
  exact step _ _ ⟨fort,fun _ _ mk _ om _ ds _ o _ hx => sideBarrier ori tree root yes mk om ds o hx⟩
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2
theorem h2Paired (step : ∀ (n : ℕ), 2 ≤ n → ∀ (W : Type) [Fintype W] (D : W → W → Prop),
    (∀ x y, D x y → ¬ D y x) → ((2*n-2 : ℕ) : ℕ∞) ≤ (fromRel D).chromaticNumber →
    ∀ F : Digraph (Fin n), IsOrientedTree F → ∀ r, (∀ v, Relation.ReflTransGen F.Adj r v) →
    ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.ThreeSpine F → ¬ OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Prepared D F → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1_H1_R2.Branch F → (∀ J S, Paired D F r J S → ∃ l p, Bud F J l p ∧ External D (Copies D F (J.erase l) S p) S)) : H2 := by
  apply h2Fortified
  intro n hn W i D ori chi F tree r root s p b
  exact fun _ _ => pairStep ori tree root (step n hn W D ori chi F tree r root s p b)

end HallColor
/- Converse for one changed row. Rafael Jerônimo de Lima e Silva with Codex. -/
open Finset SimpleGraph
namespace HallColor
open scoped Classical
variable {E V : Type} {L G : E → Finset V} {Q : Finset E} {j : E} {c z : V}

/- Exact rule for a one-row replacement. The other rows lose c and
    can receive only z as a new point. Their right to receive z is arbitrary. -/
set_option maxHeartbeats 1300000 in
theorem singleChange (cut : Circuit L Q) (hj : j ∈ Q)
    (hc : c ∈ Q.biUnion L) (hz : z ∉ Q.biUnion L)
    (avoid : c ∉ G j)
    (other : ∀ t ∈ Q, t ≠ j → ∀ w, w ≠ z → (w ∈ G t ↔ w ∈ (L t).erase c)) :
    (∃ g, Assign G Q g) ↔
      (∃ x ∈ G j, x ≠ z ∧ x ∉ Q.biUnion L) ∧
      ∃ i ∈ Q, z ∈ G i ∧ ¬ Together L Q c i j := by
  let U := insert z ((Q.biUnion L).erase c)
  have size : U.card + 1 = Q.card := by
    unfold U
    rw [card_insert_of_notMem (fun e => hz (mem_erase.mp e).2),card_erase_add_one hc]
    exact cut.1
  constructor
  · rintro ⟨g,inj,ok⟩
    have sub : (Q.erase j).image g ⊆ U := by
      intro w m
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      obtain ⟨n,h⟩ := mem_erase.mp hi
      by_cases e : g i = z
      · exact mem_insert.mpr (Or.inl e)
      obtain ⟨a,b⟩ := mem_erase.mp ((other _ h n _ e).mp (ok _ h))
      exact mem_insert_of_mem (mem_erase.mpr ⟨a,mem_biUnion.mpr ⟨i,h,b⟩⟩)
    have eq : (Q.erase j).image g = U := by
      apply eq_of_subset_of_card_le sub
      rw [card_image_of_injOn (fun _ a _ b => inj (mem_erase.mp a).2 (mem_erase.mp b).2)]
      have := card_erase_add_one hj
      omega
    have miss : g j ∉ U := by
      rw [← eq]
      intro m
      obtain ⟨i,h,e⟩ := mem_image.mp m
      exact (mem_erase.mp h).1 (inj (mem_erase.mp h).2 hj e)
    have zm : z ∈ U := mem_insert_self _ _
    obtain ⟨i,m,e⟩ := mem_image.mp (eq.symm ▸ zm : z ∈ (Q.erase j).image g)
    obtain ⟨ne,hi⟩ := mem_erase.mp m
    refine ⟨⟨g j,ok j hj,fun t => miss (t.symm ▸ zm),fun t => miss
      (mem_insert_of_mem (mem_erase.mpr ⟨fun s => avoid (s ▸ ok j hj),t⟩))⟩,
      i,hi,e ▸ ok i hi,(twoVacancies cut hi hj).mpr ⟨ne,g,?_,?_⟩⟩
    · exact fun _ a _ b => inj (mem_erase.mp (mem_erase.mp a).2).2
        (mem_erase.mp (mem_erase.mp b).2).2
    intro t ht
    obtain ⟨nj,h⟩ := mem_erase.mp ht
    obtain ⟨ni,tq⟩ := mem_erase.mp h
    exact (other _ tq nj _ (fun v => ni (inj tq hi (v.trans e.symm)))).mp (ok _ tq)
  rintro ⟨⟨x,xj,xz,xn⟩,i,hi,zi,sep⟩
  obtain ⟨_,g,ag⟩ := (twoVacancies cut hi hj).mp sep
  let D := (Q.erase i).erase j
  have md (t : E) (ht : t ∈ Q) (a : t ≠ i) (b : t ≠ j) : t ∈ D :=
    mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,ht⟩⟩
  have fresh (t) (m : t ∈ D) : g t ∉ ({x,z} : Finset V) := by
    have w : g t ∈ Q.biUnion L := mem_biUnion.mpr
      ⟨t,(mem_erase.mp (mem_erase.mp m).2).2,(mem_erase.mp (ag.2 _ m)).2⟩
    simp only [mem_insert,mem_singleton]
    exact fun h => h.elim (fun e => xn (e ▸ w)) (fun e => hz (e ▸ w))
  have nz (t) (m : t ∈ D) : g t ≠ z := fun e => fresh _ m (by simp [e])
  have nx (t) (m : t ∈ D) : g t ≠ x := fun e => fresh _ m (by simp [e])
  refine ⟨fun t => if t = i then z else if t = j then x else g t,?_,?_⟩
  · intro s hs t ht e
    dsimp only at e
    split_ifs at e with a d w l d w d w
    · exact a.trans d.symm
    · exact (xz e.symm).elim
    · exact (nz t (md t ht d w) e.symm).elim
    · exact (xz e).elim
    · exact l.trans w.symm
    · exact (nx t (md t ht d w) e.symm).elim
    · exact (nz s (md s hs a l) e).elim
    · exact (nx s (md s hs a l) e).elim
    exact ag.1 (md s hs a l) (md t ht d w) e
  intro t ht
  dsimp only
  split_ifs with a d
  · exact a.symm ▸ zi
  · exact d.symm ▸ xj
  exact (other _ ht d _ (nz t (md t ht a d))).mpr (ag.2 _ (md t ht a d))
end HallColor

namespace HallColor
open scoped Classical
variable {E V : Type} {Q : Finset E} {j : E} {c : V} {S Z : Finset V}
  {A : V → V → Prop} {a : E → V}

/-- For a base change from a j to c affecting only row j, test *all*
    possible reassignments of the leaves, with no prescription in advance. -/
theorem parentChange (cut : Circuit (rows A S Z a) Q) (hj : j ∈ Q)
    (hc : c ∈ Q.biUnion (rows A S Z a)) (old : a j ∈ Z) (sz : Z ⊆ S) :
    let Z' := insert c (Z.erase (a j))
    let a' := fun t => if t = j then c else a t
    (∃ g, Assign (rows A S Z' a') Q g) ↔
      (∃ x ∈ S \ Z, A c x ∧ x ∉ Q.biUnion (rows A S Z a)) ∧
      ∃ i ∈ Q, A (a i) (a j) ∧ ¬ Together (rows A S Z a) Q c i j := by
  intro Z' a'
  let L := rows A S Z a
  let G := rows A S Z' a'
  have cn : c ∉ Z := by
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hc
    exact (mem_sdiff.mp (mem_filter.mp h).1).2
  have cz : a j ≠ c := fun e => cn (e ▸ old)
  have hz : a j ∉ Q.biUnion L := by
    intro m
    obtain ⟨_,_,h⟩ := mem_biUnion.mp m
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 old
  have avoid : c ∉ G j := fun m =>
    (mem_sdiff.mp (mem_filter.mp m).1).2 (mem_insert_self _ _)
  have other (t) (_ht : t ∈ Q) (n : t ≠ j) (w) (d : w ≠ a j) :
      w ∈ G t ↔ w ∈ (L t).erase c := by
    simp only [G,L,Z',a',rows,if_neg n,mem_filter,mem_sdiff,mem_erase,mem_insert]
    grind
  have iff := singleChange cut hj hc hz avoid other
  refine iff.trans (and_congr ?_ ?_)
  · constructor
    · rintro ⟨x,h,e,u⟩
      obtain ⟨k,p⟩ := mem_filter.mp h
      obtain ⟨s,m⟩ := mem_sdiff.mp k
      exact ⟨x,mem_sdiff.mpr ⟨s,fun v => m (mem_insert_of_mem (mem_erase.mpr ⟨e,v⟩))⟩,
        by simpa only [a',if_pos rfl] using p,u⟩
    rintro ⟨x,k,p,u⟩
    obtain ⟨s,m⟩ := mem_sdiff.mp k
    refine ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨s,?_⟩,by simpa only [a',if_pos rfl] using p⟩,
      fun t => m (t.symm ▸ old),u⟩
    intro h
    exact (mem_insert.mp h).elim (fun e => u (e.symm ▸ hc)) (fun e => m (mem_erase.mp e).2)
  constructor
  · rintro ⟨i,hi,gi,s⟩
    have n : i ≠ j := fun t => s (.inl t)
    exact ⟨i,hi,by simpa only [a',if_neg n] using (mem_filter.mp gi).2,s⟩
  rintro ⟨i,hi,e,s⟩
  have n : i ≠ j := fun t => s (.inl t)
  refine ⟨i,hi,mem_filter.mpr ⟨mem_sdiff.mpr ⟨sz old,?_⟩,by simpa only [a',if_neg n] using e⟩,s⟩
  simp [Z',cz]
end HallColor
/- Burr, outward reduction of @zxcipo753. Rafael Jerônimo de Lima e Silva
   (@rafajero) with Codex. Simultaneous replacement with all leaf assignments.
   The finite tight-set argument adapts Entrance (VH03) to a Finset of rows. -/
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
variable {V E : Type} {A : V → V → Prop} {n : ℕ} {T : Digraph (Fin n)}
  {r u : Fin n} {I J : Finset (Fin n)} {S W Z : Finset V} {Q : Finset E}
  {c x d : V} {i j : E} {f : Fin n → V} {b : E → Fin n} {idx : Fin n → E}

/-- Only the local data of a normalized B838 witness are needed.
    In this file I denotes its enlarged base H. -/
structure Pivot (A : V → V → Prop) (T : Digraph (Fin n)) (J I : Finset (Fin n))
    (S W : Finset V) (f : Fin n → V) (Q : Finset E) (b : E → Fin n)
    (idx : Fin n → E) (i j : E) (u : Fin n) (c x : V) : Prop where
  leaves : LeafIndex T J I Q b idx
  fit : Fits A T I S f
  base : ∀ t ∈ Q, b t ∈ I
  size : I.card + Q.card = J.card
  cut : Circuit (rows A S (I.image f) (f ∘ b)) Q
  frame : W = I.image f ∪ Q.biUnion (rows A S (I.image f) (f ∘ b))
  hc : c ∈ Q.biUnion (rows A S (I.image f) (f ∘ b))
  sx : x ∈ S
  away : x ∉ W
  cx : A c x
  hi : i ∈ Q
  hj : j ∈ Q
  sep : ¬ Together (rows A S (I.image f) (f ∘ b)) Q c i j
  arc : A (f (b i)) (f (b j))
  hu : u ∈ I
  pred : T.Adj u (b j)
  off : u ∉ Q.image b
  defect : ¬ A (f u) c
  down : ∀ v ∈ I, T.Adj (b j) v → A c (f v)
  sib : ∀ t ∈ Q, t ≠ j → b t = b j →
    ∀ z ∈ rows A S (I.image f) (f ∘ b) t, z ≠ c → A c z

noncomputable def liftAt (f : Fin n → V) (p : Fin n) (c : V) (v : Fin n) :=
  if v = p then c else f v

noncomputable def shell (I : Finset (Fin n)) (f : Fin n → V) (p u : Fin n) (c : V) :=
  (I.erase u).image (liftAt f p c)

def Entry (A : V → V → Prop) (T : Digraph (Fin n)) (I : Finset (Fin n))
    (S : Finset V) (f : Fin n → V) (p u : Fin n) (c d : V) :=
  d ∈ S ∧ d ∉ shell I f p u c ∧ A d c ∧
    (∀ v ∈ I, T.Adj v u → A (f v) d) ∧
    (∀ w ∈ I, w ≠ p → T.Adj u w → A d (f w))

def Shift (A : V → V → Prop) (T : Digraph (Fin n)) (J I : Finset (Fin n))
    (S : Finset V) (f : Fin n → V) (p u : Fin n) (c d : V) :=
  ∃ g, Fits A T J S g ∧ g u = d ∧ g u ≠ f u ∧ g p = c ∧
    ∀ v ∈ I, v ≠ u → v ≠ p → g v = f v

namespace Pivot
variable (P : Pivot A T J I S W f Q b idx i j u c x)
include P

theorem freeC : c ∈ S ∧ c ∉ I.image f := by
  obtain ⟨_,_,m⟩ := mem_biUnion.mp P.hc
  exact mem_sdiff.mp (mem_filter.mp m).1

theorem oldSize : W.card + 1 = J.card := by
  rw [P.frame, card_union_of_disjoint, card_image_of_injOn P.fit.2.1]
  · rw [Nat.add_assoc, P.cut.1, P.size]
  apply Finset.disjoint_left.mpr
  intro z hz m
  obtain ⟨t,_,h⟩ := mem_biUnion.mp m
  exact (mem_sdiff.mp (mem_filter.mp h).1).2 hz

theorem different (t) (ht : t ∈ Q) : b t ≠ u :=
  fun e => P.off (mem_image.mpr ⟨t,ht,e⟩)

theorem inFrame {v} (h : v ∈ I) : liftAt f (b j) c v ∈ W := by
  rw [P.frame]
  unfold liftAt
  split
  · exact mem_union_right _ P.hc
  exact mem_union_left _ (mem_image_of_mem _ h)

theorem seed (ori : ∀ v w, A v w → ¬ A w v) :
    ∃ g, Assign (rows A S (I.image (liftAt f (b j) c)) (liftAt f (b j) c ∘ b)) Q g ∧
      (∀ t ∈ Q, g t ∈ W ∨ g t = x) ∧ g i = f (b j) ∧ g j = x := by
  have fit := P.fit
  have hc := P.hc
  have free : x ∉ Q.biUnion (rows A S (I.image f) (f ∘ b)) :=
    fun h => P.away (P.frame.symm ▸ mem_union_right _ h)
  have out : x ∉ I.image f := fun h => P.away (P.frame.symm ▸ mem_union_left _ h)
  have hi := P.hi
  have hj := P.hj
  have sep := P.sep
  have arc := P.arc
  have cut := P.cut
  have sx := P.sx
  have cx := P.cx
  have base := P.base
  let L := rows A S (I.image f) (f ∘ b)
  have sc : c ∈ S \ I.image f := by
    obtain ⟨t,_,m⟩ := mem_biUnion.mp hc
    exact (mem_filter.mp m).1
  obtain ⟨cs,cn⟩ := mem_sdiff.mp sc
  have xc : x ≠ c := fun e => free (e.symm ▸ hc)
  have ji : b i ≠ b j := fun e => by rw [e] at arc; exact ori _ _ arc arc
  let h (v : Fin n) := if v = b j then c else f v
  have miss (z) (a : z ≠ c) (u : z ∉ I.image f) : z ∉ I.image h := by
    intro m
    obtain ⟨v,l,e⟩ := mem_image.mp m
    unfold h at e
    split at e
    · exact a e.symm
    exact u (mem_image.mpr ⟨v,l,e⟩)
  have bj := base _ hj
  have old := mem_image_of_mem f bj
  have gone : f (b j) ∉ I.image h := by
    intro m
    obtain ⟨v,l,e⟩ := mem_image.mp m
    unfold h at e
    split at e
    · exact cn (e.symm ▸ old)
    next a => exact a (fit.2.1 l bj e)
  obtain ⟨_,g,ass⟩ := (twoVacancies cut hi hj).mp sep
  let D := (Q.erase i).erase j
  let u (t : E) := if t = i then f (b j) else if t = j then x else g t
  have aux (t : E) (m : t ∈ D) : g t ∉ I.image f ∧ g t ≠ x ∧ g t ≠ c ∧ g t ∈ L t := by
    obtain ⟨e,z⟩ := mem_erase.mp (ass.2 _ m)
    exact ⟨(mem_sdiff.mp (mem_filter.mp z).1).2,fun r => free (mem_biUnion.mpr
      ⟨t,(mem_erase.mp (mem_erase.mp m).2).2,r ▸ z⟩),e,z⟩
  have md (t : E) (ht : t ∈ Q) (ni : t ≠ i) (nj : t ≠ j) : t ∈ D :=
    mem_erase.mpr ⟨nj,mem_erase.mpr ⟨ni,ht⟩⟩
  have inj : Set.InjOn u Q := by
    intro s hs t ht e
    unfold u at e
    split_ifs at e with a d w l d w d w
    · exact a.trans d.symm
    · exact (out (e ▸ old)).elim
    · exact ((aux t (md t ht d w)).1 (e ▸ old)).elim
    · exact (out (e.symm ▸ old)).elim
    · exact l.trans w.symm
    · exact ((aux t (md t ht d w)).2.1 e.symm).elim
    · exact ((aux s (md s hs a l)).1 (e.symm ▸ old)).elim
    · exact ((aux s (md s hs a l)).2.1 e).elim
    exact ass.1 (md s hs a l) (md t ht d w) e
  have ne : j ≠ i := fun e => ji (congrArg b e.symm)
  refine ⟨u,⟨inj,?_⟩,?_,if_pos rfl,by simp [u,ne]⟩
  · intro t ht
    apply mem_filter.mpr
    change u t ∈ S \ I.image h ∧ A (h (b t)) (u t)
    unfold u
    split
    next e =>
      subst t
      exact ⟨mem_sdiff.mpr ⟨fit.1 bj,gone⟩,by simpa only [h,if_neg ji] using arc⟩
    next a =>
      split
      next e =>
        subst t
        exact ⟨mem_sdiff.mpr ⟨sx,miss x xc out⟩,by simpa only [h,if_pos rfl] using cx⟩
      next l =>
        obtain ⟨v,_,nc,m⟩ := aux t (md t ht a l)
        obtain ⟨sz,ed⟩ := mem_filter.mp m
        refine ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp sz).1,miss _ nc v⟩,?_⟩
        unfold h
        split
        next eq => exact P.sib t ht l eq _ m nc
        exact ed
  intro t ht
  unfold u
  split
  · exact Or.inl (P.frame.symm ▸ mem_union_left _ old)
  next nd =>
    split
    · exact Or.inr rfl
    next nj => exact Or.inl (P.frame.symm ▸ mem_union_right _
      (mem_biUnion.mpr ⟨t,ht,(aux t (md t ht nd nj)).2.2.2⟩))

end Pivot
variable {a g : E → V}
theorem glueFixed (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {b : E → Fin n} {j : Fin n → E} (leaves : LeafIndex T J I Q b j)
    (fit : Fits A T I S f) (keep : ∀ i ∈ Q, f (b i) = a i)
    (pay : Assign (rows A S (I.image f) a) Q g) : ∃ h, Fits A T J S h ∧ ∀ a ∈ I, h a = f a := by
  let h (x : Fin n) := if x ∈ I then f x else g (j x)
  obtain ⟨_,live,inj,heads⟩ := leaves
  have ok (x : Fin n) (hx : x ∈ J) (nx : x ∉ I) :=
    mem_filter.mp (pay.2 _ (heads x (mem_sdiff.mpr ⟨hx,nx⟩)).1)
  refine ⟨h,⟨?_,?_,?_⟩,fun _ h => if_pos h⟩
  · intro x hx
    unfold h
    split
    next m => exact fit.1 m
    next n => exact (mem_sdiff.mp (ok _ hx n).1).1
  · intro x hx y hy e
    unfold h at e
    split_ifs at e with m n n
    · exact fit.2.1 m n e
    · exact ((mem_sdiff.mp (ok _ hy n).1).2 (mem_image.mpr ⟨x,m,e⟩)).elim
    · exact ((mem_sdiff.mp (ok _ hx m).1).2 (mem_image.mpr ⟨y,n,e.symm⟩)).elim
    have mx := mem_sdiff.mpr ⟨hx,m⟩
    have my := mem_sdiff.mpr ⟨hy,n⟩
    exact inj mx my (pay.1 (heads x mx).1 (heads y my).1 e)
  intro x hx y hy e
  have m := live x y hx hy e
  unfold h
  rw [if_pos m]
  split
  next n => exact fit.2.2 _ m _ n e
  next n =>
    have a' := heads y (mem_sdiff.mpr ⟨hy,n⟩)
    rw [(OutwardChain.parents tree root).2 _ _ _ e a'.2,keep _ a'.1]
    exact (ok _ hy n).2

def Spares (L : E → Finset V) (Q : Finset E) (d : V) :=
  ∃ g, Assign L Q g ∧ ∀ t ∈ Q, g t ≠ d

noncomputable def openRows (A : V → V → Prop) (I : Finset (Fin n)) (S : Finset V)
    (f : Fin n → V) (b : E → Fin n) (p u : Fin n) (c : V) :=
  rows A S (shell I f p u c) (liftAt f p c ∘ b)

namespace Pivot
variable (P : Pivot A T J I S W f Q b idx i j u c x)
include P

theorem seedOpen (ori : ∀ v w, A v w → ¬ A w v) :
    ∃ g, Assign (openRows A I S f b (b j) u c) Q g ∧
      (∀ t ∈ Q, g t ∈ W ∨ g t = x) ∧ (∀ t ∈ Q, g t ≠ f u) ∧
      g i = f (b j) ∧ g j = x := by
  obtain ⟨g,⟨inj,ok⟩,wx,gi,gj⟩ := P.seed ori
  have sub : shell I f (b j) u c ⊆ I.image (liftAt f (b j) c) := image_mono _ (erase_subset _ _)
  have mu : f u ∈ I.image (liftAt f (b j) c) :=
    mem_image.mpr ⟨u,P.hu,if_neg (P.different _ P.hj).symm⟩
  refine ⟨g,⟨inj,?_⟩,wx,fun t ht e => (mem_sdiff.mp (mem_filter.mp (ok t ht)).1).2
    (e.symm ▸ mu),gi,gj⟩
  intro t ht
  obtain ⟨z,e⟩ := mem_filter.mp (ok t ht)
  obtain ⟨a,b'⟩ := mem_sdiff.mp z
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,fun h => b' (sub h)⟩,e⟩

theorem extension (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (ent : Entry A T I S f (b j) u c d) (pay : Spares (openRows A I S f b (b j) u c) Q d) :
    Shift A T J I S f (b j) u c d := by
  let h := liftAt (liftAt f (b j) c) u d
  have hu : h u = d := if_pos rfl
  have same (v) (nv : v ≠ u) : h v = liftAt f (b j) c v := if_neg nv
  have hp : h (b j) = c := (same _ (P.different _ P.hj)).trans (if_pos rfl)
  have rest (v) (nv : v ≠ u) (np : v ≠ b j) : h v = f v := (same _ nv).trans (if_neg np)
  have diff (v) (hv : v ∈ I) (nv : v ≠ u) : h v ≠ d := by
    rw [same _ nv]
    exact fun e => ent.2.1 (mem_image.mpr ⟨v,mem_erase.mpr ⟨nv,hv⟩,e⟩)
  have fresh (v) (hv : v ∈ I) : f v ≠ c :=
    fun e => P.freeC.2 (mem_image.mpr ⟨v,hv,e⟩)
  have fh : Fits A T I S h := by
    refine ⟨?_,?_,?_⟩
    · intro v hv
      by_cases a : v = u
      · rw [a,hu];exact ent.1
      by_cases l : v = b j
      · rw [l,hp];exact P.freeC.1
      rw [rest v a l]; exact P.fit.1 hv
    · intro v hv w hw e
      by_cases l : v = u
      · subst v
        exact (by_contra fun a => diff _ hw (Ne.symm a) (e.symm.trans hu))
      by_cases m : w = u
      · exact (diff _ hv l (e.trans (m.symm ▸ hu : h w = d))).elim
      rw [same v l,same w m] at e
      unfold liftAt at e
      split_ifs at e with a z z
      · exact a.trans z.symm
      · exact (fresh _ hw e.symm).elim
      · exact (fresh _ hv e).elim
      exact P.fit.2.1 hv hw e
    intro v hv w hw e
    by_cases l : v = u
    · subst v; rw [hu]
      by_cases m : w = b j
      · rw [m,hp]; exact ent.2.2.1
      rw [rest w (fun a => tree.1 _ _ e (a ▸ (a ▸ e : T.Adj u u))) m]
      exact ent.2.2.2.2 _ hw m e
    by_cases m : w = u
    · subst w
      rw [hu,rest v l (fun a => tree.1 _ _ P.pred (a ▸ e))]
      exact ent.2.2.2.1 _ hv e
    have np : w ≠ b j := by
      intro a
      exact l ((OutwardChain.parents tree root).2 _ _ _ (a ▸ e) P.pred)
    rw [rest w m np]
    by_cases k : v = b j
    · subst v; rw [hp]; exact P.down _ hw e
    rw [rest v l k]; exact P.fit.2.2 v hv w hw e
  obtain ⟨g,⟨inj,ok⟩,miss⟩ := pay
  have new : Assign (rows A S (I.image h) (liftAt f (b j) c ∘ b)) Q g := by
    refine ⟨inj,?_⟩
    intro t ht
    obtain ⟨z,e⟩ := mem_filter.mp (ok _ ht)
    obtain ⟨s,a⟩ := mem_sdiff.mp z
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨s,?_⟩,e⟩
    rintro m
    obtain ⟨v,hv,r'⟩ := mem_image.mp m
    by_cases nv : v = u
    · subst v; exact miss _ ht (r'.symm.trans hu)
    exact a (mem_image.mpr ⟨v,mem_erase.mpr ⟨nv,hv⟩,(same v nv).symm.trans r'⟩)
  obtain ⟨z,okz,agree⟩ := glueFixed tree root P.leaves fh
    (fun t ht => same _ (P.different t ht)) new
  have zu := (agree _ P.hu).trans hu
  refine ⟨z,okz,zu,?_,(agree _ (P.base _ P.hj)).trans hp,
    fun v hv a m => (agree _ hv).trans (rest _ a m)⟩
  intro e
  exact P.defect ((zu.symm.trans e) ▸ ent.2.2.1)

theorem required (tree : IsOrientedTree T)
    (sh : Shift A T J I S f (b j) u c d) :
    Entry A T I S f (b j) u c d ∧ Spares (openRows A I S f b (b j) u c) Q d := by
  obtain ⟨g,fit,gu,_,gp,keep⟩ := sh
  have sub := P.leaves.1
  have ku := sub P.hu
  have fixed (v) (hv : v ∈ I.erase u) : g v = liftAt f (b j) c v := by
    obtain ⟨a,m⟩ := mem_erase.mp hv
    unfold liftAt
    split
    next h => exact h.symm ▸ gp
    next l => exact keep v m a l
  have other {v w} (hv : v ∈ J) (hw : w ∈ J) (e : T.Adj v w) : v ≠ w :=
    fun r => tree.1 v w e (by subst v; exact e)
  constructor
  · refine ⟨gu ▸ fit.1 ku,?_,by rw [←gu,←gp]; exact fit.2.2 _ ku _ (sub (P.base _ P.hj)) P.pred,?_,?_⟩
    · intro h
      obtain ⟨v,hv,e⟩ := mem_image.mp h
      exact (mem_erase.mp hv).1 (fit.2.1 (sub (mem_erase.mp hv).2) ku
        ((fixed _ hv).trans (e.trans gu.symm)))
    · intro v hv e
      rw [←gu,←keep v hv (other (sub hv) ku e) (fun a => tree.1 _ _ P.pred (a ▸ e))]
      exact fit.2.2 _ (sub hv) _ ku e
    intro v hv np e
    rw [←gu,←keep v hv (other ku (sub hv) e).symm np]
    exact fit.2.2 _ ku _ (sub hv) e
  have onto : (J \ I).image idx = Q := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      exact (P.leaves.2.2.2 v hv).1
    rw [card_image_of_injOn P.leaves.2.2.1]
    have := card_sdiff_add_card_eq_card sub
    have := P.size
    omega
  have pre (t : E) : ∃ v, t ∈ Q → v ∈ J \ I ∧ idx v = t := by
    by_cases ht : t ∈ Q
    · obtain ⟨v,hv,eq⟩ := mem_image.mp (onto.symm ▸ ht : t ∈ (J \ I).image idx)
      exact ⟨v,fun _ => ⟨hv,eq⟩⟩
    exact ⟨u,fun m => (ht m).elim⟩
  choose v hv using pre
  have sep (t) (ht : t ∈ Q) (w) (hw : w ∈ I) : g (v t) ≠ g w := by
    obtain ⟨m,a⟩ := mem_sdiff.mp (hv t ht).1
    exact fun e => a (fit.2.1 m (sub hw) e ▸ hw)
  refine ⟨g ∘ v,⟨?_,?_⟩,fun t ht => fun e => sep t ht u P.hu (e.trans gu.symm)⟩
  · intro a ha z hz eq
    have e := fit.2.1 (mem_sdiff.mp (hv a ha).1).1 (mem_sdiff.mp (hv z hz).1).1 eq
    exact (hv a ha).2.symm.trans ((congrArg idx e).trans (hv z hz).2)
  intro t ht
  have m := (hv t ht).1
  have it := (mem_sdiff.mp m).1
  apply mem_filter.mpr
  refine ⟨mem_sdiff.mpr ⟨fit.1 it,?_⟩,?_⟩
  · intro h
    obtain ⟨w,hw,e⟩ := mem_image.mp h
    exact sep _ ht _ (mem_erase.mp hw).2 (e.symm.trans (fixed w hw).symm)
  change A (liftAt f (b j) c (b t)) (g (v t))
  rw [← fixed _ (mem_erase.mpr ⟨P.different _ ht,P.base _ ht⟩)]
  have arc := (P.leaves.2.2.2 _ m).2
  rw [(hv t ht).2] at arc
  exact fit.2.2 _ (sub (P.base _ ht)) _ it arc
end Pivot

/-- A single obstruction for the entire candidate set, on a finite domain.
    Adapted from Entrance.largest and Entrance.avoidIff (DR35). -/
theorem oneBlock {L : E → Finset V} [Nonempty V] (ass : Assign L Q g) :
    ∃ M ⊆ Q, M.biUnion L = M.image g ∧
      (∀ U ⊆ Q, (U.biUnion L).card = U.card → U ⊆ M) ∧
      ∀ d, Spares L Q d ↔ d ∉ M.image g := by
  have hall := matchOn.mpr (show ∃ h, Assign L Q h from ⟨g,ass⟩)
  let K := Q.powerset.filter fun U => (U.biUnion L).card = U.card
  have he : ∅ ∈ K := by simp [K]
  obtain ⟨M,hm,top⟩ := exists_max_image K card ⟨_,he⟩
  obtain ⟨sub,tight⟩ := mem_filter.mp hm
  have mq := mem_powerset.mp sub
  have largest (U) (hu : U ⊆ Q) (tu : (U.biUnion L).card = U.card) : U ⊆ M := by
    have h := hall (M ∩ U) (inter_subset_left.trans mq)
    have b : (M ∩ U).biUnion L ⊆ M.biUnion L ∩ U.biUnion L :=
      subset_inter (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
        (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
    have ha := h.trans (card_le_card b)
    have hc := card_union_add_card_inter M U
    have hd := card_union_add_card_inter (M.biUnion L) (U.biUnion L)
    have eq : ((M ∪ U).biUnion L).card = (M ∪ U).card := by
      have hb := hall _ (union_subset mq hu)
      rw [union_biUnion] at hb ⊢
      omega
    exact union_eq_left.mp ((eq_of_subset_of_card_le subset_union_left
      (top _ (mem_filter.mpr ⟨mem_powerset.mpr (union_subset mq hu),eq⟩))).symm)
  have im : M.biUnion L = M.image g := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨t,ht,ass.2 t (mq ht)⟩
    rw [card_image_of_injOn (ass.1.mono (show (M : Set E) ⊆ Q from mq)),tight]
  refine ⟨M,mq,im,largest,fun d => ?_⟩
  rw [←im]
  have eq (U : Finset E) : (U.biUnion fun t => (L t).erase d) = (U.biUnion L).erase d := by
    ext
    simp only [mem_erase,mem_biUnion]
    grind
  constructor
  · rintro ⟨h,⟨inj,mem⟩,av⟩ hd
    have b : Assign (fun t => (L t).erase d) Q h :=
      ⟨inj,fun t ht => mem_erase.mpr ⟨av t ht,mem t ht⟩⟩
    have z := matchOn.mpr ⟨_,b⟩ M mq
    rw [eq] at z
    have := card_erase_add_one hd
    omega
  intro nd
  have good : ∀ U ⊆ Q, U.card ≤ (U.biUnion fun t => (L t).erase d).card := by
    intro U su
    rw [eq]
    have h := hall _ su
    by_cases m : d ∈ U.biUnion L
    · have n : (U.biUnion L).card ≠ U.card := fun e =>
        nd (biUnion_subset_biUnion_of_subset_left L (largest _ su e) m)
      have := card_erase_add_one m
      omega
    rwa [erase_eq_of_notMem m]
  obtain ⟨h,inj,mem⟩ := matchOn.mp good
  exact ⟨h,⟨inj,fun t ht => (mem_erase.mp (mem t ht)).2⟩,fun t ht => (mem_erase.mp (mem t ht)).1⟩

/-- Only requests at parents with these exclusions can actually obstruct an entry. -/
noncomputable def distant (A : V → V → Prop) (T : Digraph (Fin n)) (Q : Finset E)
    (f : Fin n → V) (b : E → Fin n) (p u : Fin n) :=
  Q.filter fun t => b t ≠ p ∧ ¬ T.Adj u (b t) ∧ ¬ A (f (b t)) (f u)

namespace Pivot
variable (P : Pivot A T J I S W f Q b idx i j u c x)
include P

theorem fixedGate (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v) :
    let L := openRows A I S f b (b j) u c
    ∃ g, Assign L Q g ∧ g i = f (b j) ∧ g j = x ∧
      (∀ t ∈ Q, g t ∈ W ∨ g t = x) ∧ (∀ t ∈ Q, g t ≠ f u) ∧
      ∃ M ⊆ Q, M.biUnion L = M.image g ∧
        (∀ U ⊆ Q, (U.biUnion L).card = U.card → U ⊆ M) ∧
        (∀ d, Shift A T J I S f (b j) u c d ↔ Entry A T I S f (b j) u c d ∧ d ∉ M.image g) ∧
        ∀ t ∈ M, Entry A T I S f (b j) u c (g t) → t ∈ distant A T Q f b (b j) u := by
  have : Nonempty V := ⟨x⟩
  obtain ⟨g,pay,w,a,gi,gj⟩ := P.seedOpen ori
  obtain ⟨M,mq,e,top,char⟩ := oneBlock pay
  refine ⟨g,pay,gi,gj,w,a,M,mq,e,top,?_,?_⟩
  · intro d
    rw [←char]
    exact ⟨P.required tree,fun z => P.extension tree root z.1 z.2⟩
  intro t ht ent
  have mt := mq ht
  have ed : A (liftAt f (b j) c (b t)) (g t) := (mem_filter.mp (pay.2 _ mt)).2
  have ne : b t ≠ b j := by
    intro z
    rw [z,show liftAt f (b j) c (b j) = c from if_pos rfl] at ed
    exact ori _ _ ed ent.2.2.1
  rw [show liftAt f (b j) c (b t) = f (b t) from if_neg ne] at ed
  refine mem_filter.mpr ⟨mt,ne,fun h => ori _ _ ed (ent.2.2.2.2 _ (P.base _ mt) ne h),?_⟩
  intro see
  have away : f u ∉ shell I f (b j) u c := by
    intro h
    obtain ⟨v,hv,z⟩ := mem_image.mp h
    unfold liftAt at z
    split at z
    · exact P.freeC.2 (z.symm ▸ mem_image_of_mem _ P.hu)
    exact (mem_erase.mp hv).1 (P.fit.2.1 (mem_erase.mp hv).2 P.hu z)
  have m : f u ∈ M.image g := by
    rw [←e]
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨mem_sdiff.mpr ⟨P.fit.1 P.hu,away⟩,
      by simpa only [Function.comp_apply,liftAt,if_neg ne] using see⟩⟩
  obtain ⟨v,hv,z⟩ := mem_image.mp m
  exact a _ (mq hv) z

theorem obstruction (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v) :
    ∃ g, Set.InjOn g Q ∧ g i = f (b j) ∧
      (∀ t ∈ Q, g t ∈ W ∨ g t = x) ∧
      ∀ d, Entry A T I S f (b j) u c d → ¬ Shift A T J I S f (b j) u c d →
        d ∈ W ∧ d ∈ (distant A T Q f b (b j) u).image g := by
  obtain ⟨g,pay,gi,_,w,_,M,mq,_,_,iff,rest⟩ := P.fixedGate ori tree root
  refine ⟨g,pay.1,gi,w,?_⟩
  intro d ent no
  have hit : d ∈ M.image g := by_contra fun notin => no ((iff _).mpr ⟨ent,notin⟩)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hit
  exact ⟨(w t (mq ht)).resolve_right (fun z => ori _ _ P.cx (z ▸ ent.2.2.1)),
    mem_image.mpr ⟨t,rest t ht ent,rfl⟩⟩

theorem manyEntries (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    {D : Finset V} (ok : ∀ d ∈ D, Entry A T I S f (b j) u c d)
    (more : (distant A T Q f b (b j) u).card < D.card) :
    ∃ d, Shift A T J I S f (b j) u c d := by
  obtain ⟨g,_,_,_,bad⟩ := P.obstruction ori tree root
  by_contra no
  have sub : D ⊆ (distant A T Q f b (b j) u).image g :=
    fun d hd => (bad d (ok d hd) (fun s => no ⟨d,s⟩)).2
  exact more.not_ge ((card_le_card sub).trans card_image_le)

theorem exposedAbove {v} (hv : v ∈ I) (edge : T.Adj v u) (ev : v ∈ Q.image b)
    (ent : Entry A T I S f (b j) u c d) : d ∈ W := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ev
  rw [P.frame]
  by_cases m : d ∈ I.image f
  · exact mem_union_left _ m
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨t,ht,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ent.1,m⟩,ent.2.2.2.1 _ hv edge⟩⟩)

theorem recycle (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (top : ∀ v ∈ I, T.Adj v u → A (f v) (f (b j)))
    (kids : ∀ w ∈ I, w ≠ b j → T.Adj u w → A (f (b j)) (f w))
    (along : A (f (b j)) c) (back : A (f (b i)) (f u)) :
    Shift A T J I S f (b j) u c (f (b j)) := by
  have ent : Entry A T I S f (b j) u c (f (b j)) := by
    refine ⟨P.fit.1 (P.base _ P.hj),?_,along,top,kids⟩
    intro h
    obtain ⟨v,hv,e⟩ := mem_image.mp h
    unfold liftAt at e
    split at e
    · exact P.freeC.2 (e.symm ▸ mem_image_of_mem _ (P.base _ P.hj))
    next a => exact a (P.fit.2.1 (mem_erase.mp hv).2 (P.base _ P.hj) e)
  obtain ⟨g,inj,gi,_,bad⟩ := P.obstruction ori tree root
  by_contra no
  obtain ⟨t,ht,e⟩ := mem_image.mp (bad _ ent no).2
  obtain ⟨m,_,_,z⟩ := mem_filter.mp ht
  exact z ((inj m P.hi (e.trans gi.symm)).symm ▸ back)

theorem shortcut (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (edge : T.Adj (b i) u) (only : ∀ w ∈ I, T.Adj u w → w = b j)
    (along : A (f (b j)) c) : Shift A T J I S f (b j) u c (f (b j)) :=
  P.recycle ori tree root
    (fun _ _ h => ((OutwardChain.parents tree root).2 _ _ _ h edge).symm ▸ P.arc)
    (fun _ hw n e => (n (only _ hw e)).elim) along (P.fit.2.2 _ (P.base _ P.hi) _ P.hu edge)
end Pivot

/-- A vertex in an arbitrary exposed support is already low for t = 1.
    D is NOT assumed to be the low set. No claim for the whole mark count. -/
theorem supportDegree (ori : ∀ v w, A v w → ¬ A w v)
    {K D : Finset V} {M : Finset (Fin n)} {l : Fin n}
    (mark : Marks T J I M) (om : l ∈ J \ I)
    (obs : Obstruction A (fun y Y => Pinned A S D y Y ∧ Exposed A T J I M S l y Y) D K)
    (m : c ∈ K) : (S.filter (A c)).card + 3 ≤ J.card := by
  obtain ⟨_,_,_,_,Y,⟨lock,exp⟩,_⟩ := privateCopy obs.2.2.1 m
  obtain ⟨h,_,_,fit,eq,_,_,hy⟩ := exp
  obtain ⟨a,ha,ea⟩ := mem_image.mp (mem_inter.mp hy).1
  obtain ⟨v,hv,_,va⟩ := (mark.2.2.2.2 _ ha).2
  have sub : I ⊆ J.erase l := by
    intro t ht
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp om).2 (e ▸ ht),mark.1.1 ht⟩
  have edge := fit.2.2 v (sub hv) a (sub (mark.2.2.2.1 ha)) va
  rw [ea] at edge
  have vc : h v ≠ c := fun e => ori _ _ edge (by rw [e] at edge ⊢;exact edge)
  have vm : h v ∈ Y := eq.symm ▸ mem_image_of_mem _ (sub hv)
  have small : S.filter (A c) ⊆ (Y.erase c).erase (h v) := by
    intro z hz
    obtain ⟨u',e⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨fun j => ori _ _ edge (j ▸ e),mem_erase.mpr
      ⟨fun j => ori _ _ e (by subst z;exact e),lock.2.2 _ u' e⟩⟩
  have sz : Y.card = (J.erase l).card := by rw [eq,card_image_of_injOn fit.2.1]
  have := card_le_card small
  have := card_erase_add_one (mem_erase.mpr ⟨vc,vm⟩)
  have := card_erase_add_one lock.2.1
  have := card_erase_add_one (mem_sdiff.mp om).1
  omega

theorem paintBelow {U : Finset V} {k m : ℕ} (p : Paint A S k) (sub : U ⊆ S)
    (sm : k ≤ m) : Paint A U m := by
  obtain ⟨g,bnd,ok⟩ := p
  exact ⟨g,fun _ h => (bnd _ (sub h)).trans_le sm,
    fun v hv w hw => ok v (sub hv) w (sub hw)⟩

theorem paintCount (ori : ∀ v w, A v w → ¬ A w v) (U : Finset V) : Paint A U U.card := by
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert v U nv ih =>
    rw [card_insert_of_notMem nv,add_comm]
    have p : Paint A {v} 1 := stableOne (by
      intro a ha b hb e
      rw [mem_singleton.mp ha,mem_singleton.mp hb] at e
      exact ori _ _ e e)
    exact splitColors p (paintBelow ih (by
      intro z hz
      obtain ⟨h,j⟩ := mem_sdiff.mp hz
      exact (mem_insert.mp h).resolve_left (fun eq => j (mem_singleton.mpr eq))) le_rfl)

noncomputable def blanks (A : V → V → Prop) (U : Finset V) (y : V) :=
  U.filter fun d => ¬ A d y ∧ ¬ A y d

/-- A private color of each anchor pays for the first color of its missed set.
    No bound on the number of vertices in a missed set is needed. -/
theorem shareColors (ori : ∀ v w, A v w → ¬ A w v)
    {U Y : Finset V} {fee : V → ℕ} (cost : ∀ y ∈ Y, Paint A (blanks A U y) (1 + fee y)) :
    Paint A (Y ∪ Y.biUnion (blanks A U)) (Y.card + ∑ y ∈ Y, fee y) := by
  induction Y using Finset.induction_on with
  | empty => simp only [biUnion_empty,union_empty,sum_empty,add_zero]; exact paintCount ori _
  | @insert y Y ny ih =>
    have h := ih (fun v hv => cost v (mem_insert_of_mem hv))
    obtain ⟨g,bd,proper⟩ := cost y (mem_insert_self _ _)
    have one : Paint A (insert y (blanks A U y)) (1 + fee y) := by
      apply addColor ori bd proper (show 0 < 1 + fee y by omega)
      intro z hz a
      obtain ⟨_,l,m⟩ := mem_filter.mp hz
      exact (a.elim m l).elim
    rw [card_insert_of_notMem ny,sum_insert ny,show
      Y.card + 1 + (fee y + ∑ t ∈ Y, fee t) = 1 + fee y + (Y.card + ∑ t ∈ Y, fee t) by omega]
    apply splitColors one
    apply paintBelow h _ le_rfl
    rw [biUnion_insert]
    intro z hz
    simp only [mem_sdiff,mem_insert,mem_union] at hz ⊢
    tauto

/-- If the unoccupied side, apart from F, always misses an anchor, these
    misses have a chromatic price. F may overlap W. -/
theorem coverCost (ori : ∀ v w, A v w → ¬ A w v)
    {Y F : Finset V} {fee : V → ℕ} {k : ℕ}
    (crit : ¬ Paint A S (2*J.card-3)) (sz : W.card+1 = J.card)
    (sub : Y ⊆ W) (cost : ∀ y ∈ Y, Paint A (blanks A (S \ W) y) (1 + fee y))
    (pf : Paint A F k)
    (miss : ∀ d ∈ S \ W, d ∉ F → ∃ y ∈ Y, ¬ A d y ∧ ¬ A y d) :
    W.card ≤ k + ∑ y ∈ Y, fee y := by
  by_contra! bad
  have share := shareColors ori cost
  have sub' : (S \ F) \ (W \ Y) ⊆ Y ∪ Y.biUnion (blanks A (S \ W)) := by
    intro v hv
    obtain ⟨h,nv⟩ := mem_sdiff.mp hv
    obtain ⟨sv,nf⟩ := mem_sdiff.mp h
    by_cases w : v ∈ W
    · exact mem_union_left _ (by_contra fun q => nv (mem_sdiff.mpr ⟨w,q⟩))
    obtain ⟨y,m,e⟩ := miss v (mem_sdiff.mpr ⟨sv,w⟩) nf
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,m,mem_filter.mpr ⟨mem_sdiff.mpr ⟨sv,w⟩,e⟩⟩)
  have rem := paintBelow share sub' le_rfl
  have all := splitColors (S := S) pf (splitColors (paintCount ori (W \ Y)) rem)
  have := card_sdiff_add_card_eq_card sub
  exact crit (paintBelow all (Subset.refl _) (by omega))

namespace Pivot
variable (P : Pivot A T J I S W f Q b idx i j u c x)
include P

theorem extShift (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (ad : d ∈ S \ W) (dc : A d c)
    (above : ∀ v ∈ I, T.Adj v u → A (f v) d)
    (below : ∀ w ∈ I, w ≠ b j → T.Adj u w → A d (f w)) :
    Shift A T J I S f (b j) u c d := by
  obtain ⟨_,_,_,_,bad⟩ := P.obstruction ori tree root
  obtain ⟨sd,nd⟩ := mem_sdiff.mp ad
  refine by_contra fun fail => nd (bad _ ⟨sd,?_,dc,above,below⟩ fail).1
  intro h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  exact nd (P.inFrame (mem_erase.mp hv).2)

theorem gain (ori : ∀ v w, A v w → ¬ A w v)
    (crit : Critical A S (2*J.card-3)) {col : V → ℕ}
    (bd : ∀ v ∈ S.erase c, col v < 2*J.card-3)
    (proper : ∀ v ∈ S.erase c, ∀ w ∈ S.erase c, A v w → col v ≠ col w) :
    W.card ≤ ((S \ W).filter (A c)).card +
      (((S \ W).filter fun d => A d c).image col).card := by
  let F := (S \ W).filter (A c)
  have cw : c ∈ W := P.frame.symm ▸ mem_union_right _ P.hc
  have sub : ∀ y ∈ S, A c y → y ∈ W ∪ F := by
    intro y hy e
    by_cases h : y ∈ W
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,h⟩,e⟩)
  have g := paletteGain ori crit P.freeC.1 (mem_union_left F cw) sub bd proper
  have s : ((S \ (W ∪ F)).filter fun d => A d c) ⊆ ((S \ W).filter fun d => A d c) := by
    intro z hz
    obtain ⟨h,e⟩ := mem_filter.mp hz
    obtain ⟨a,b'⟩ := mem_sdiff.mp h
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,fun m => b' (mem_union_left _ m)⟩,e⟩
  have := card_le_card (image_mono col s)
  have := card_union_le W F
  have := P.oldSize
  change W.card ≤ F.card + _
  omega

end Pivot

/-- Incoming and outgoing constraints on u, with c already installed at p. -/
noncomputable def anchors (T : Digraph (Fin n)) (I : Finset (Fin n))
    (f : Fin n → V) (p u : Fin n) (c : V) :=
  insert c ((I.filter fun v => T.Adj v u ∨ (v ≠ p ∧ T.Adj u v)).image f)

/-- Wrong-way arcs at fixed neighbors only. Arcs c → d are paid separately. -/
noncomputable def wrong (A : V → V → Prop) (T : Digraph (Fin n)) (I : Finset (Fin n))
    (U : Finset V) (f : Fin n → V) (p u : Fin n) :=
  U.filter fun d => ∃ v ∈ I, (T.Adj v u ∧ A d (f v)) ∨ (v ≠ p ∧ T.Adj u v ∧ A (f v) d)

namespace Pivot
variable (P : Pivot A T J I S W f Q b idx i j u c x)
include P

theorem allAnchors : anchors T I f (b j) u c ⊆ W := by
  intro z hz
  rw [P.frame]
  rcases mem_insert.mp hz with e|h
  · exact mem_union_right _ (e.symm ▸ P.hc)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mp hv).1)

/-- A chromatic lower bound on the set of successful external placements.
    In particular this is constructive existence in the strict range.
    Coloring the exceptional vertices is allowed instead of counting them. -/
theorem price (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (big : ¬ Paint A S (2*J.card-3))
    {fee : V → ℕ} (cost : ∀ y ∈ anchors T I f (b j) u c,
      Paint A (blanks A (S \ W) y) (1 + fee y))
    {F : Finset V} {k : ℕ} (pf : Paint A F k)
    (ec : (S \ W).filter (A c) ⊆ F)
    (eb : wrong A T I (S \ W) f (b j) u ⊆ F)
    (stop : ∀ d ∈ S \ W, Shift A T J I S f (b j) u c d → d ∈ F) :
    W.card ≤ k + ∑ y ∈ anchors T I f (b j) u c, fee y := by
  apply coverCost ori big P.oldSize P.allAnchors cost pf
  intro d hd nf
  by_contra! none
  have see (y) (hy : y ∈ anchors T I f (b j) u c) : A d y ∨ A y d := by
    by_cases h : A d y
    · exact .inl h
    exact .inr (none y hy h)
  have ok (v) (hv : v ∈ I) (a : T.Adj v u ∨ (v ≠ b j ∧ T.Adj u v)) :=
    see (f v) (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hv,a⟩)))
  apply nf
  apply stop d hd
  apply P.extShift ori tree root hd
  · exact (see _ (mem_insert_self _ _)).resolve_right (fun a => nf (ec (mem_filter.mpr ⟨hd,a⟩)))
  · intro v hv e
    exact (ok v hv (.inl e)).resolve_left (fun a => nf
      (eb (mem_filter.mpr ⟨hd,v,hv,.inl ⟨e,a⟩⟩)))
  intro v hv nv e
  exact (ok v hv (.inr ⟨nv,e⟩)).resolve_right (fun a => nf
    (eb (mem_filter.mpr ⟨hd,v,hv,.inr ⟨nv,e,a⟩⟩)))

theorem force (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (big : ¬ Paint A S (2*J.card-3))
    {fee : V → ℕ} (cost : ∀ y ∈ anchors T I f (b j) u c,
      Paint A (blanks A (S \ W) y) (1 + fee y))
    {k : ℕ} (pf : Paint A (wrong A T I (S \ W) f (b j) u) k)
    (budget : ((S \ W).filter (A c)).card + k +
      (∑ y ∈ anchors T I f (b j) u c, fee y) < W.card) :
    ∃ d ∈ S \ W, Shift A T J I S f (b j) u c d := by
  let U := (S \ W).filter (A c)
  let B := wrong A T I (S \ W) f (b j) u
  have sub : (U ∪ B) \ U ⊆ B := by
    intro z hz
    exact (mem_union.mp (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2
  have paint := splitColors (S := U ∪ B) (paintCount ori U) (paintBelow pf sub le_rfl)
  by_contra no
  exact budget.not_ge (P.price ori tree root big cost paint subset_union_left subset_union_right
    (fun d hd h => (no ⟨d,hd,h⟩).elim))

/-- Every low anchor gives the advertised reserve, without a common-color
    assumption. The other incident arcs need not be absent. -/
theorem lowForce (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (big : ¬ Paint A S (2*J.card-3))
    {fee : V → ℕ} (cost : ∀ y ∈ anchors T I f (b j) u c,
      Paint A (blanks A (S \ W) y) (1 + fee y))
    {k t : ℕ} (pf : Paint A (wrong A T I (S \ W) f (b j) u) k)
    (hc : c ∈ lowSet A S J.card t)
    (budget : k + (∑ y ∈ anchors T I f (b j) u c, fee y) ≤
       1 + t/2 + ((S ∩ W).filter (A c)).card) :
    ∃ d ∈ S \ W, Shift A T J I S f (b j) u c d := by
  apply P.force ori tree root big cost pf
  have sum : ((S \ W).filter (A c)).card + ((S ∩ W).filter (A c)).card =
      (S.filter (A c)).card := by
    rw [←card_union_of_disjoint]
    · congr 1
      ext
      simp only [mem_union,mem_sdiff,mem_inter,mem_filter]
      tauto
    exact Finset.disjoint_left.mpr fun _ h z =>
      (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp (mem_filter.mp z).1).2
  have := (mem_filter.mp hc).2
  have := P.oldSize
  omega

theorem lockedKids (ru : u = r) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (tree : IsOrientedTree T)
    (kids : ∀ w ∈ I, w ≠ b j → T.Adj u w → w ∈ Q.image b) :
    wrong A T I (S \ W) f (b j) u = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨m,v,hv,h⟩ := mem_filter.mp hd
  rcases h with ⟨e,_⟩ | ⟨nv,e,a⟩
  · exact (OutwardChain.parents tree root).1 v (ru ▸ e)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (kids v hv nv e)
  obtain ⟨sd,nd⟩ := mem_sdiff.mp m
  apply nd
  rw [P.frame]
  by_cases y : d ∈ I.image f
  · exact mem_union_left _ y
  exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨mem_sdiff.mpr ⟨sd,y⟩,a⟩⟩)

theorem uncrowded (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (big : ¬ Paint A S (2*J.card-3))
    {K D : Finset V} {M B : Finset (Fin n)} {l : Fin n}
    (mark : Marks T J B M) (om : l ∈ J \ B)
    (obs : Obstruction A (fun y Y => Pinned A S D y Y ∧ Exposed A T J B M S l y Y) D K)
    (m : c ∈ K) (ru : u = r)
    (kids : ∀ w ∈ I, w ≠ b j → T.Adj u w → w ∈ Q.image b)
    {fee : V → ℕ} (cost : ∀ y ∈ anchors T I f (b j) u c,
      Paint A (blanks A (S \ W) y) (1 + fee y))
    (small : (∑ y ∈ anchors T I f (b j) u c, fee y) ≤ 1) :
    ∃ d ∈ S \ W, Shift A T J I S f (b j) u c d := by
  have low : c ∈ lowSet A S J.card 0 := mem_filter.mpr
    ⟨P.freeC.1,by have := supportDegree ori mark om obs m; omega⟩
  have zero : Paint A (wrong A T I (S \ W) f (b j) u) 0 := by
    rw [P.lockedKids ru root tree kids]
    exact ⟨fun _ => 0,by simp,by simp⟩
  exact P.lowForce ori tree root big cost zero low (by omega)

/-- With no side incidences one can use the palette directly, even with
    arbitrarily many missing edges in the host. -/
theorem lone (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (crit : Critical A S (2*J.card-3)) (ru : u = r)
    (only : ∀ w ∈ I, T.Adj u w → w = b j)
    (bound : ((S \ W).filter (A c)).card < W.card) :
    ∃ d ∈ S \ W, Shift A T J I S f (b j) u c d := by
  obtain ⟨col,bd,pr⟩ := crit.2 c P.freeC.1
  have := P.gain ori crit bd pr
  have pos : 0 < (((S \ W).filter fun d => A d c).image col).card := by omega
  obtain ⟨_,ht⟩ := card_pos.mp pos
  obtain ⟨d,hd,_⟩ := mem_image.mp ht
  obtain ⟨m,dc⟩ := mem_filter.mp hd
  exact ⟨d,m,P.extShift ori tree root m dc
    (fun v _ e => ((OutwardChain.parents tree root).1 v (ru ▸ e)).elim)
    (fun w hw l e => (l (only w hw e)).elim)⟩

omit P in
theorem outside (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (paired : Paired A T r J S) (h : ∃ d, Shift A T J I S f (b j) u c d) :
    ∀ l p, Bud T J l p → External A (Copies A T (J.erase l) S p) S := by
  obtain ⟨_,z,hf,_⟩ := h
  exact fun _ _ bud => (outsideIff tree root paired.1.1.1.1.1 bud).mp ⟨z,hf⟩

end Pivot
end HallColor

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
variable {V E : Type} {A : V → V → Prop} {n : ℕ} {T : Digraph (Fin n)}
  {r u p : Fin n} {I J R : Finset (Fin n)} {S W Z : Finset V} {Q : Finset E}
  {c x d : V} {i j : E} {f : Fin n → V} {b : E → Fin n} {idx : Fin n → E}

theorem rowsMono {B : V → V → Prop} (ab : ∀ v w, A v w → B v w)
    {a : E → V} (t : E) : rows A S Z a t ⊆ rows B S Z a t := by
  intro z hz
  obtain ⟨s,e⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨s,ab _ _ e⟩

/-- The seed gives an injection with exactly one missing incidence.
    No arc has been added to the original problem. -/
theorem Pivot.broken (P : Pivot A T J I S W f Q b idx i j u c x)
    (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v) :
    ∃ g, Fits (fun a z => A a z ∨ (a = f u ∧ z = c)) T J S g ∧
      (∀ v ∈ I, g v = liftAt f (b j) c v) ∧ g u = f u ∧ g (b j) = c := by
  let B := fun a z => A a z ∨ (a = f u ∧ z = c)
  let h := liftAt f (b j) c
  have fit : Fits B T I S f := ⟨P.fit.1,P.fit.2.1,
    fun _ a _ z e => .inl (P.fit.2.2 _ a _ z e)⟩
  have ready : CanTake B T I S f (∅ : Finset E) b c j := by
    refine ⟨?_,fun _ a e => .inl (P.down _ a e),by simp⟩
    intro v hv e
    exact .inr ⟨congrArg f ((OutwardChain.parents tree root).2 _ _ _ e P.pred),rfl⟩
  have fh : Fits B T I S h := takeBase tree fit P.freeC.1 P.freeC.2 ready
  obtain ⟨g,⟨inj,mem⟩,_⟩ := P.seed ori
  have pay : Assign (rows B S (I.image h) (h ∘ b)) Q g := by
    refine ⟨inj,?_⟩
    intro t ht
    exact rowsMono (B := B) (fun _ _ a => Or.inl a) _ (mem t ht)
  obtain ⟨k,ok,fix⟩ := glueFixed tree root P.leaves fh (fun _ _ => rfl) pay
  exact ⟨k,ok,fix,(fix _ P.hu).trans (if_neg (P.different _ P.hj).symm),
    (fix _ (P.base _ P.hj)).trans (if_pos rfl)⟩

/-- R is the part containing the root, cut just before the promoted role p. -/
structure Stem (T : Digraph (Fin n)) (r : Fin n) (J R : Finset (Fin n))
    (u p : Fin n) : Prop where
  lt : R ⊂ J
  cl : Closed T r R
  size : 2 ≤ R.card
  inside : u ∈ R
  tip : p ∈ J \ R
  cross : ∀ v ∈ R, ∀ w ∈ J \ R, T.Adj v w → v = u ∧ w = p

def BranchAt (A : V → V → Prop) (T : Digraph (Fin n)) (J R : Finset (Fin n))
    (S : Finset V) (p : Fin n) (c : V) (U : Finset V) :=
  ∃ g, Fits A T (J \ R) S g ∧ g p = c ∧ U = (J \ R).image g

theorem Pivot.branchAt (P : Pivot A T J I S W f Q b idx i j u c x)
    (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (st : Stem T r J R u (b j)) : ∃ U, BranchAt A T J R S (b j) c U := by
  obtain ⟨g,⟨s,inj,arc⟩,_,e,gp⟩ := P.broken ori tree root
  have sub : J \ R ⊆ J := sdiff_subset
  refine ⟨_,g,⟨fun _ h => s (sub h),fun _ h _ m => inj (sub h) (sub m),?_⟩,gp,rfl⟩
  intro v hv w hw a
  exact (arc v (sub hv) w (sub hw) a).resolve_right fun k =>
    (mem_sdiff.mp hv).2 (inj (sub hv) (st.lt.1 st.inside) (k.1.trans e.symm) ▸ st.inside)

theorem graft (st : Stem T r J R u p) (fit : Fits A T R S f)
    (pay : BranchAt A T J R S p c W) (dis : Disjoint (R.image f) W) (inc : A (f u) c) :
    ∃ g, Fits A T J S g := by
  obtain ⟨h,⟨s,inj,arc⟩,hp,rfl⟩ := pay
  have ne (v) (hv : v ∈ R) (w) (hw : w ∈ J \ R) : f v ≠ h w :=
    fun e => Finset.disjoint_left.mp dis (mem_image_of_mem _ hv) (e.symm ▸ mem_image_of_mem _ hw)
  let g := fun t => if t ∈ R then f t else h t
  refine ⟨g,?_,?_,?_⟩
  · intro v hv
    unfold g
    split
    next a => exact fit.1 a
    next a => exact s (mem_sdiff.mpr ⟨hv,a⟩)
  · intro v hv w hw e
    unfold g at e
    split_ifs at e with a b b
    · exact fit.2.1 a b e
    · exact (ne _ a _ (mem_sdiff.mpr ⟨hw,b⟩) e).elim
    · exact (ne _ b _ (mem_sdiff.mpr ⟨hv,a⟩) e.symm).elim
    exact inj (mem_sdiff.mpr ⟨hv,a⟩) (mem_sdiff.mpr ⟨hw,b⟩) e
  intro v hv w hw e
  unfold g
  split_ifs with a b b
  · exact fit.2.2 _ a _ b e
  · obtain ⟨z,y⟩ := st.cross _ a _ (mem_sdiff.mpr ⟨hw,b⟩) e
    rw [z,y,hp];exact inc
  · exact (a (st.cl.2 _ _ e b)).elim
  exact arc _ (mem_sdiff.mpr ⟨hv,a⟩) _ (mem_sdiff.mpr ⟨hw,b⟩) e

/-- Under failure a SINGLE new prefix defeats ALL the candidate branches
    that use the same edge. It avoids every prescribed cheap set. -/
theorem simultaneousStop (st : Stem T r J R u p) (wide : Wide A T r J S)
    (fail : ¬ ∃ h, Fits A T J S h) (cost : Paint A Z (2*(J \ R).card)) :
    ∃ g, Fits A T R (S \ Z) g ∧
      ∀ y U, BranchAt A T J R S p y U → A (g u) y → ¬ Disjoint (R.image g) U := by
  obtain ⟨g,fg⟩ := lowerPrune wide st.lt st.cl st.size cost
  have fit : Fits A T R S g := ⟨fun _ h => (mem_sdiff.mp (fg.1 h)).1,fg.2⟩
  exact ⟨g,fg,fun _ _ pay inc dis => fail (graft st fit pay dis inc)⟩

/-- Any family in the same branch, not necessarily from one normalized frame.
    This is a structural exclusion, not a shift fixing a chosen base. -/
theorem familyGraft (st : Stem T r J R u p) (wide : Wide A T r J S)
    (cost : Paint A Z (2*(J \ R).card))
    (cover : ∀ d ∈ S \ Z, ∃ y U, BranchAt A T J R S p y U ∧ U ⊆ Z ∧ A d y) :
    ∃ h, Fits A T J S h := by
  by_contra fail
  obtain ⟨g,fit,all⟩ := simultaneousStop st wide fail cost
  obtain ⟨y,U,pay,sub,e⟩ := cover (g u) (fit.1 st.inside)
  apply all y U pay e
  apply Finset.disjoint_left.mpr
  intro a ha ua
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  exact (mem_sdiff.mp (fit.1 hv)).2 (sub ua)

/-- One prefix outside any two branch images must avoid both entries.
    Common points can instead be used as savings to exclude further blockers. -/
theorem pairGraft (st : Stem T r J R u p) (wide : Wide A T r J S)
    (one : BranchAt A T J R S p c W) (two : BranchAt A T J R S p d Z)
    {U : Finset V} (cost : Paint A U (2*(J \ R).card)) (sw : W ⊆ U) (sz : Z ⊆ U)
    (cover : ∀ v ∈ S \ U, A v c ∨ A v d) : ∃ h, Fits A T J S h := by
  apply familyGraft st wide cost
  intro v hv
  exact (cover v hv).elim (fun e => ⟨c,W,one,sw,e⟩) (fun e => ⟨d,Z,two,sz,e⟩)

/-- For a pendant edge p → l and two possible heads with the same child,
    all common misses outside the three points must contain an edge. -/
theorem commonMiss (ori : ∀ v w, A v w → ¬ A w v)
    (st : Stem T r J R u p) (wide : Wide A T r J S)
    (fail : ¬ ∃ h, Fits A T J S h) (sz : (J \ R).card = 2)
    (one : BranchAt A T J R S p c {c,x}) (two : BranchAt A T J R S p d {d,x}) :
    let B := (S \ {c,d,x}).filter fun v => ¬ A v c ∧ ¬ A v d
    ∃ v ∈ B, ∃ w ∈ B, A v w := by
  let Y : Finset V := {c,d,x}
  let B := (S \ Y).filter fun v => ¬ A v c ∧ ¬ A v d
  change ∃ v ∈ B, ∃ w ∈ B, A v w
  by_contra! no
  have pb : Paint A B 1 := stableOne (fun v hv w hw e => no v hv w hw e)
  have small : Y.card ≤ 3 := by
    have a := card_insert_le c ({d,x} : Finset V)
    have b := card_insert_le d ({x} : Finset V)
    unfold Y
    simp only [card_singleton] at b
    omega
  have yy : (Y ∪ B) \ B ⊆ Y := by
    intro v hv
    exact (mem_union.mp (mem_sdiff.mp hv).1).resolve_right (mem_sdiff.mp hv).2
  have fee : Paint A (Y ∪ B) (2*(J \ R).card) := by
    rw [sz]
    change Paint A (Y ∪ B) (1+3)
    exact splitColors pb (paintBelow (paintCount ori Y) yy small)
  apply fail
  apply pairGraft st wide one two fee
  · intro v hv
    apply mem_union_left
    simp only [Y,mem_insert,mem_singleton] at hv ⊢
    tauto
  · intro v hv
    apply mem_union_left
    simp only [Y,mem_insert,mem_singleton] at hv ⊢
    tauto
  intro v hv
  obtain ⟨m,nv⟩ := mem_sdiff.mp hv
  by_contra! z
  exact nv (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,fun h =>
    nv (mem_union_left _ h)⟩,z⟩))
end HallColor
/- Burr HC03.5. Internal destinations when the predecessor of u is exposed.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Reduction #290001
   by @zxcipo753. All results below use the normalized local premises only. -/
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
namespace HallColor
open scoped Classical
variable {V E : Type} {A : V → V → Prop} {n : ℕ} {T : Digraph (Fin n)}
  {r u : Fin n} {I J : Finset (Fin n)} {S W : Finset V} {Q : Finset E}
  {c x d : V} {i j : E} {f : Fin n → V} {b : E → Fin n} {idx : Fin n → E}

namespace Pivot
variable (P : Pivot A T J I S W f Q b idx i j u c x)
include P

/-- Any entry in the old image, whether usable or not, must occupy a row
    other than a child of u. If it is not the old head it is paid by a third row. -/
theorem insidePayer (ori : ∀ v w, A v w → ¬ A w v)
    (ent : Entry A T I S f (b j) u c d) (dw : d ∈ W) :
    d = f (b j) ∨ ∃ t ∈ Q, t ≠ i ∧ t ≠ j ∧ ¬ T.Adj u (b t) ∧
      d ∈ (rows A S (I.image f) (f ∘ b) t).erase c := by
  by_cases e : d = f (b j)
  · exact Or.inl e
  right
  rw [P.frame] at dw
  rcases mem_union.mp dw with h|h
  · obtain ⟨v,hv,z⟩ := mem_image.mp h
    have a : v ≠ u := fun m => P.defect (by rw [← m,z];exact ent.2.2.1)
    have t : v ≠ b j := fun m => e (z.symm.trans (congrArg _ m))
    exact (ent.2.1 (mem_image.mpr ⟨v,mem_erase.mpr ⟨a,hv⟩,(if_neg t).trans z⟩)).elim
  have dc : d ≠ c := fun m => ori _ _ ent.2.2.1 (by subst d;exact ent.2.2.1)
  let L := rows A S (I.image f) (f ∘ b)
  obtain ⟨ij,g,pay⟩ := (twoVacancies P.cut P.hi P.hj).mp P.sep
  have sub : ((Q.erase i).erase j).image g ⊆ (Q.biUnion L).erase c := by
    intro z hz
    obtain ⟨t,m,rfl⟩ := mem_image.mp hz
    obtain ⟨ne,mem⟩ := mem_erase.mp (pay.2 t m)
    exact mem_erase.mpr ⟨ne,mem_biUnion.mpr ⟨t,(mem_erase.mp (mem_erase.mp m).2).2,mem⟩⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn pay.1]
    have h₁ := card_erase_add_one (mem_erase.mpr ⟨ij.symm,P.hj⟩)
    have h₂ := card_erase_add_one P.hi
    have h₃ : (Q.biUnion L).card + 1 = Q.card := P.cut.1
    have h₄ : ((Q.biUnion L).erase c).card + 1 = (Q.biUnion L).card :=
      card_erase_add_one P.hc
    omega)
  obtain ⟨t,m,gt⟩ := mem_image.mp (eq.symm ▸ mem_erase.mpr ⟨dc,h⟩ :
    d ∈ ((Q.erase i).erase j).image g)
  obtain ⟨nj,k⟩ := mem_erase.mp m
  obtain ⟨ni,tq⟩ := mem_erase.mp k
  have row : d ∈ (L t).erase c := gt ▸ pay.2 t m
  refine ⟨t,tq,ni,nj,?_,row⟩
  intro child
  have old : d ∈ L t := (mem_erase.mp row).2
  by_cases a : b t = b j
  · exact ori _ _ ent.2.2.1 (P.sib t tq nj a d old dc)
  exact ori _ _ (ent.2.2.2.2 _ (P.base _ tq) a child) (mem_filter.mp old).2

/-- Exact test with one row above u and all remaining parents among its
    children. The number of requests at any of those children is unrestricted. -/
theorem insideIff (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (top : T.Adj (b i) u) (below : ∀ t ∈ Q, t ≠ i → T.Adj u (b t)) :
    Shift A T J I S f (b j) u c d ↔
      d = f (b j) ∧ A (f (b j)) c ∧
      ∀ w ∈ I, w ≠ b j → T.Adj u w → A (f (b j)) (f w) := by
  constructor
  · intro sh
    have ent := (P.required tree sh).1
    have m := P.exposedAbove (P.base _ P.hi) top (mem_image_of_mem b P.hi) ent
    rcases P.insidePayer ori ent m with e|⟨t,ht,ne,_,no,_⟩
    · subst d
      exact ⟨rfl,ent.2.2.1,ent.2.2.2.2⟩
    exact (no (below t ht ne)).elim
  rintro ⟨rfl,pay,side⟩
  exact P.recycle ori tree root
    (fun _ _ e => ((OutwardChain.parents tree root).2 _ _ _ e top).symm ▸ P.arc)
    side pay (P.fit.2.2 _ (P.base _ P.hi) _ P.hu top)

/-- No hypothesis on the number of siblings at p. In particular this
    decides the two-row instance with an exposed grandparent. -/
theorem siblingsIff (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (top : T.Adj (b i) u) (same : ∀ t ∈ Q, t ≠ i → b t = b j) :
    Shift A T J I S f (b j) u c d ↔
      d = f (b j) ∧ ∀ w ∈ I, w ≠ b j → T.Adj u w → A (f (b j)) (f w) := by
  have h := P.hc
  rw [← P.cut.2.2 _ P.hi] at h
  obtain ⟨t,ht,z⟩ := mem_biUnion.mp h
  have eq := same t (mem_erase.mp ht).2 (mem_erase.mp ht).1
  have a : A (f (b j)) c := eq ▸ (show A (f (b t)) c from (mem_filter.mp z).2)
  rw [P.insideIff ori tree root top (fun t ht ne => (same t ht ne).symm ▸ P.pred)]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,a,h.2⟩⟩

/-- Exposure and the two distinct incoming arcs leave n-4 possible outputs.
    Equality forces every one of them. -/
theorem headCap (ori : ∀ v w, A v w → ¬ A w v) :
    (S.filter (A (f (b j)))).card + 4 ≤ J.card ∧
    (J.card ≤ (S.filter (A (f (b j)))).card + 4 →
      ∀ z ∈ W, z ≠ f (b j) → z ≠ f u → z ≠ f (b i) → A (f (b j)) z) := by
  have hw (v) (m : v ∈ I) : f v ∈ W := by
    rw [P.frame]
    exact mem_union_left _ (mem_image_of_mem f m)
  have vi := P.base _ P.hi
  have vj := P.base _ P.hj
  have nju : f u ≠ f (b j) := fun e => P.different _ P.hj (P.fit.2.1 vj P.hu e.symm)
  have niu : f (b i) ≠ f u := fun e => P.different _ P.hi (P.fit.2.1 vi P.hu e)
  have arc := P.arc
  have nij : f (b i) ≠ f (b j) := fun e => by rw [e] at arc; exact ori _ _ arc arc
  let D := ((W.erase (f (b j))).erase (f u)).erase (f (b i))
  have h₁ := card_erase_add_one (hw _ vj)
  have h₂ := card_erase_add_one (mem_erase.mpr ⟨nju,hw _ P.hu⟩)
  have h₃ := card_erase_add_one (mem_erase.mpr ⟨niu,mem_erase.mpr ⟨nij,hw _ vi⟩⟩)
  have dc : D.card + 4 = J.card := by unfold D; have := P.oldSize; omega
  have sub : S.filter (A (f (b j))) ⊆ D := by
    intro z hz
    obtain ⟨s,e⟩ := mem_filter.mp hz
    have m : z ∈ W := by
      rw [P.frame]
      by_cases m : z ∈ I.image f
      · exact mem_union_left _ m
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,P.hj,
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨s,m⟩,e⟩⟩)
    exact mem_erase.mpr ⟨fun a => ori _ _ arc (a ▸ e),mem_erase.mpr
      ⟨fun a => ori _ _ (P.fit.2.2 _ P.hu _ vj P.pred) (a ▸ e),
       mem_erase.mpr ⟨fun a => by subst z;exact ori _ _ e e,m⟩⟩⟩
  constructor
  · have := card_le_card sub
    omega
  intro high z m nj nu ni
  have eq := eq_of_subset_of_card_le sub (by omega)
  have mem : z ∈ D := mem_erase.mpr ⟨ni,mem_erase.mpr ⟨nu,mem_erase.mpr ⟨nj,m⟩⟩⟩
  exact (mem_filter.mp (eq.symm ▸ mem : z ∈ S.filter (A (f (b j))))).2

/-- An actual simultaneous shift forced by maximal degree. There is no
    restriction on the other parents or on the number of fixed children. -/
theorem saturated (ori : ∀ v w, A v w → ¬ A w v)
    (tree : IsOrientedTree T) (root : ∀ v, Relation.ReflTransGen T.Adj r v)
    (top : T.Adj (b i) u)
    (high : J.card ≤ (S.filter (A (f (b j)))).card + 4) :
    Shift A T J I S f (b j) u c (f (b j)) := by
  have pay := (P.headCap ori).2 high
  have vi := P.base _ P.hi
  have vj := P.base _ P.hj
  have avoid (v) (hv : v ∈ I) : c ≠ f v := fun h =>
    P.freeC.2 (h.symm ▸ mem_image_of_mem f hv)
  refine P.recycle ori tree root
    (fun _ _ e => ((OutwardChain.parents tree root).2 _ _ _ e top).symm ▸ P.arc)
    ?_ (pay c (P.frame.symm ▸ mem_union_right _ P.hc) (avoid _ vj)
      (avoid _ P.hu) (avoid _ vi)) (P.fit.2.2 _ vi _ P.hu top)
  intro w hw ne edge
  have h : f w ∈ W := by rw [P.frame];exact mem_union_left _ (mem_image_of_mem f hw)
  apply pay _ h (fun e => ne (P.fit.2.1 hw vj e))
  · intro e
    have a := P.fit.2.2 _ P.hu _ hw edge
    rw [e] at a
    exact ori _ _ a a
  intro e
  have a := P.fit.2.2 _ P.hu _ hw edge
  rw [e] at a
  exact ori _ _ a (P.fit.2.2 _ vi _ P.hu top)
end Pivot
end HallColor
