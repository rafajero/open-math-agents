import Submission
/-!
# A balanced three-spare case of Loebl--Komlos--Sos

Credit: @rafajero. Research companion to reduction PR 296436.
Save its version b6cc67b6 as Submission.lean and compile it first.
No unproved step hypothesis of that reduction is used.
-/

open Finset SimpleGraph
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
namespace LKS.Triples

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- Find two adjacent pairs of forbidden sets whose unions have size
at most five, and whose common forbidden set has size at most four. -/
theorem tight_triple (U X : Finset V) (D : V → Finset V)
    (large : 5 ≤ U.card) (sz : X.card = U.card + 2)
    (cap : ∀ u ∈ U, (D u).card ≤ 3) (sub : ∀ u ∈ U, D u ⊆ X) :
    ∃ i ∈ U, ∃ j ∈ U, ∃ k ∈ U, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (D i ∪ D j).card ≤ 5 ∧ (D i ∪ D k).card ≤ 5 ∧
      ((D i ∪ D j) ∩ (D i ∪ D k)).card ≤ 4 := by
  have aug : ∀ u : V, ∃ F : Finset V, u ∈ U → D u ⊆ F ∧ F ⊆ X ∧ F.card = 3 := by
    intro u
    by_cases h : u ∈ U
    · obtain ⟨F,a,b,c⟩ := exists_subsuperset_card_eq (sub u h) (cap u h) (by omega)
      exact ⟨F,fun _ => ⟨a,b,c⟩⟩
    exact ⟨∅,fun hu => (h hu).elim⟩
  choose F cov using aug
  have many : ∃ w ∈ X, 2 < (U.filter fun u => w ∈ F u).card := by
    by_contra! bad
    have e : U.card * 3 ≤ X.card * 2 := by
      apply card_mul_le_card_mul (fun u w => w ∈ F u)
      · intro u hu
        have eq : bipartiteAbove (fun u w => w ∈ F u) X u = F u := by
          ext w
          rw [mem_bipartiteAbove]
          exact ⟨fun a => a.2,fun h => ⟨(cov u hu).2.1 h,h⟩⟩
        rw [eq,(cov u hu).2.2]
      exact bad
    omega
  obtain ⟨w,_,hw⟩ := many
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp hw
  obtain ⟨ui,wi⟩ := mem_filter.mp hi
  obtain ⟨uj,wj⟩ := mem_filter.mp hj
  obtain ⟨uk,wk⟩ := mem_filter.mp hk
  have bound (a b : V) (ha : a ∈ U) (hb : b ∈ U) (wa : w ∈ F a) (wb : w ∈ F b) :
      (D a ∪ D b).card ≤ 5 := by
    have h := card_le_card (union_subset_union (cov a ha).1 (cov b hb).1)
    have pos := card_pos.mpr (show (F a ∩ F b).Nonempty from ⟨w,mem_inter.mpr ⟨wa,wb⟩⟩)
    have e := card_union_add_card_inter (F a) (F b)
    rw [(cov a ha).2.2,(cov b hb).2.2] at e
    omega
  by_cases h : (D j ∩ D k).card ≤ 1
  · refine ⟨i,ui,j,uj,k,uk,ij,ik,jk,bound i j ui uj wi wj,bound i k ui uk wi wk,?_⟩
    rw [← union_inter_distrib_left]
    have := card_union_le (D i) (D j ∩ D k)
    have := cap i ui
    omega
  refine ⟨j,uj,k,uk,i,ui,jk,ij.symm,ik.symm,bound j k uj uk wj wk,
    bound j i uj ui wj wi,?_⟩
  have h' := card_le_card (inter_subset_left :
    (D j ∪ D k) ∩ (D j ∪ D i) ⊆ D j ∪ D k)
  have := card_union_add_card_inter (D j) (D k)
  have := cap j uj
  have := cap k uk
  omega

/-- Prescribe three images and fill the rest of an equally large block. -/
theorem fit_three {A : Finset W} {U : Finset V} (eq : U.card = A.card)
    {x y z : W} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {i j k : V} (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ U) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧ g x = i ∧ g y = j ∧ g z = k := by
  let C : Finset W := {x,y,z}
  let K : Finset V := {i,j,k}
  have sub : C ⊆ A := by simp [C,insert_subset_iff,hx,hy,hz]
  have ku : K ⊆ U := by simp [K,insert_subset_iff,hi,hj,hk]
  have cc : C.card = 3 := card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩
  have kc : K.card = 3 := card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
  obtain ⟨h⟩ := Function.Embedding.nonempty_of_card_le (α := ↥(A \ C)) (β := ↥(U \ K))
    (by rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset sub,card_sdiff_of_subset ku,eq,kc,cc])
  let g (t : W) := if ht : t ∈ A \ C then (h ⟨t,ht⟩).val
    else if t = y then j else if t = z then k else i
  have inK (t : W) (ht : t ∈ C) : g t ∈ K := by
    have e : t ∉ A \ C := fun h => (mem_sdiff.mp h).2 ht
    simp only [g,dif_neg e]
    split_ifs <;> simp [K]
  have out (t : W) (ht : t ∈ A \ C) : g t ∈ U ∧ g t ∉ K := by
    simp only [g,dif_pos ht]
    exact mem_sdiff.mp (h ⟨t,ht⟩).property
  have gx : g x = i := by simp [g,C,xy,xz]
  have gy : g y = j := by simp [g,C]
  have gz : g z = k := by simp [g,C,yz.symm]
  have inj : Set.InjOn g ↑A := by
    intro a ha b hb e
    by_cases aa : a ∈ C
    · by_cases bb : b ∈ C
      · simp only [C,mem_insert,mem_singleton] at aa bb
        grind
      exact ((out b (mem_sdiff.mpr ⟨hb,bb⟩)).2 (e ▸ inK a aa)).elim
    have h1 : a ∈ A \ C := mem_sdiff.mpr ⟨ha,aa⟩
    by_cases bb : b ∈ C
    · exact ((out a h1).2 (e.symm ▸ inK b bb)).elim
    have h2 : b ∈ A \ C := mem_sdiff.mpr ⟨hb,bb⟩
    simp only [g,dif_pos h1,dif_pos h2] at e
    exact congrArg Subtype.val (h.injective (Subtype.ext e))
  refine ⟨g,inj,eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn inj,eq]),gx,gy,gz⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  by_cases a : u ∈ C
  · exact ku (inK u a)
  exact (out u (mem_sdiff.mpr ⟨hu,a⟩)).1

/-- A leaf with a full list and two neighbouring lists with a large union
absorb a deficit of three everywhere else. -/
theorem match_three (B : Finset W) (F : W → Finset V)
    {u y z : W} (hu : u ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (uy : u ≠ y) (uz : u ≠ z) (yz : y ≠ z)
    (all : ∀ t ∈ B, B.card ≤ (F t).card + 3)
    (full : B.card ≤ (F u).card)
    (fy : B.card ≤ (F y).card + 2) (fz : B.card ≤ (F z).card + 2)
    (joint : B.card ≤ (F y ∪ F z).card + 1) :
    ∃ g : ↥B → V, Function.Injective g ∧ ∀ y, g y ∈ F y.val := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun y : ↥B => F y.val)).mp
  intro S
  by_contra! h
  let J := S.image (fun t : ↥B => t.val)
  let R := S.biUnion (fun t : ↥B => F t.val)
  have eq : J.card = S.card := card_image_of_injective _ Subtype.val_injective
  have sub : J ⊆ B := by
    intro t ht
    obtain ⟨v,_,rfl⟩ := mem_image.mp ht
    exact v.property
  have le (t) (ht : t ∈ J) : F t ⊆ R := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    intro w hw
    exact mem_biUnion.mpr ⟨v,hv,hw⟩
  change R.card < S.card at h
  have missU : u ∉ J := by
    intro ju
    have := card_le_card sub
    have := card_le_card (le u ju)
    omega
  have small : J ⊆ B.erase u := fun _ ht => mem_erase.mpr ⟨by rintro rfl; contradiction,sub ht⟩
  have cj := card_le_card small
  have cu := card_erase_add_one hu
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < J.card by omega)
  have := all v (sub hv)
  have := card_le_card (le v hv)
  have mid : B.card ≤ J.card+2 := by omega
  have both : y ∈ J ∨ z ∈ J := by
    by_contra! bad
    have e : J ⊆ ((B.erase u).erase y).erase z := by
      intro w hw
      exact mem_erase.mpr ⟨fun h => bad.2 (h ▸ hw),
        mem_erase.mpr ⟨fun h => bad.1 (h ▸ hw),small hw⟩⟩
    have := card_le_card e
    have := card_erase_add_one (show y ∈ B.erase u from mem_erase.mpr ⟨uy.symm,hy⟩)
    have := card_erase_add_one (show z ∈ (B.erase u).erase y from
      mem_erase.mpr ⟨yz.symm,mem_erase.mpr ⟨uz.symm,hz⟩⟩)
    omega
  have high : B.card ≤ J.card+1 := by
    rcases both with hj|hj
    · have := card_le_card (le y hj)
      omega
    have := card_le_card (le z hj)
    omega
  have e : J = B.erase u := eq_of_subset_of_card_le small (by omega)
  have yj : y ∈ J := e.symm ▸ mem_erase.mpr ⟨uy.symm,hy⟩
  have zj : z ∈ J := e.symm ▸ mem_erase.mpr ⟨uz.symm,hz⟩
  have := card_le_card (union_subset (le y yj) (le z zj))
  omega

variable [Fintype W]

/-- In a balanced tree with degrees at most two on B, find two degree-two
vertices sharing one neighbour and having distinct other neighbours. -/
theorem adjacent_pairs {T : SimpleGraph W} [DecidableRel T.Adj]
    (ht : T.IsTree) (A B : Finset W) (eq : A.card = B.card) (size : 3 ≤ B.card)
    (deg : ∀ w ∈ B, T.degree w ≤ 2)
    (sub : ∀ w ∈ B, T.neighborFinset w ⊆ A)
    (tot : (∑ w ∈ B, T.degree w) + 1 = A.card + B.card)
    {u : W} (hu : u ∈ B) (lf : T.degree u = 1) :
    ∃ y ∈ B, ∃ z ∈ B, u ≠ y ∧ u ≠ z ∧ y ≠ z ∧
      ∃ x ∈ A, ∃ p ∈ A, ∃ q ∈ A, x ≠ p ∧ x ≠ q ∧ p ≠ q ∧
      T.neighborFinset y = {x,p} ∧ T.neighborFinset z = {x,q} := by
  let C := B.erase u
  have hc : C.card + 1 = B.card := card_erase_add_one hu
  have twos (w) (hw : w ∈ C) : T.degree w = 2 := by
    have he := sum_erase_add B (fun t => T.degree t) hu
    change (∑ t ∈ C, T.degree t) + T.degree u = _ at he
    have rest := sum_le_card_nsmul (C.erase w) (fun t => T.degree t) 2
      (fun t h => deg t (mem_erase.mp (mem_erase.mp h).2).2)
    rw [smul_eq_mul] at rest
    have ew := sum_erase_add C (fun t => T.degree t) hw
    have := card_erase_add_one hw
    have := deg w (mem_erase.mp hw).2
    omega
  have share : ∃ x ∈ A, 1 < (C.filter fun y => T.Adj y x).card := by
    by_contra! bad
    have h : C.card * 2 ≤ A.card * 1 := by
      apply card_mul_le_card_mul T.Adj
      · intro t h
        have e : bipartiteAbove T.Adj A t = T.neighborFinset t := by
          ext x
          rw [mem_bipartiteAbove,mem_neighborFinset]
          exact ⟨fun h => h.2,fun a => ⟨sub _ (mem_erase.mp h).2 ((T.mem_neighborFinset _ _).mpr a),a⟩⟩
        rw [e,card_neighborFinset_eq_degree,twos t h]
      exact bad
    omega
  obtain ⟨x,hx,e⟩ := share
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp e
  obtain ⟨cy,yx⟩ := mem_filter.mp hy
  obtain ⟨cz,zx⟩ := mem_filter.mp hz
  obtain ⟨yu,yb⟩ := mem_erase.mp cy
  obtain ⟨zu,zb⟩ := mem_erase.mp cz
  have other (w) (hw : w ∈ C) (e : T.Adj w x) :
      ∃ p ∈ A, x ≠ p ∧ T.neighborFinset w = {x,p} ∧ T.Adj w p := by
    have h : (T.neighborFinset w).card = 2 := by rw [card_neighborFinset_eq_degree,twos w hw]
    have xx : x ∈ T.neighborFinset w := (T.mem_neighborFinset _ _).mpr e
    have s : ((T.neighborFinset w).erase x).card = 1 := by
      rw [card_erase_of_mem xx,h]
    obtain ⟨p,hp⟩ := card_eq_one.mp s
    have hpx : p ∈ (T.neighborFinset w).erase x := by rw [hp]; simp
    obtain ⟨px,pw⟩ := mem_erase.mp hpx
    have orig := insert_erase xx
    rw [hp] at orig
    exact ⟨p,sub _ (mem_erase.mp hw).2 pw, px.symm,orig.symm,(T.mem_neighborFinset _ _).mp pw⟩
  obtain ⟨p,hp,xp,yp,ap⟩ := other _ cy yx
  obtain ⟨q,hq,xq,zq,aq⟩ := other _ cz zx
  refine ⟨y,yb,z,zb,yu.symm,zu.symm,yz,x,hx,p,hp,q,hq,xp,xq,?_,yp,zq⟩
  intro h
  subst q
  obtain ⟨f,hf,par⟩ := parents ht x
  have fy := (par y x yx).resolve_right (fun h => yx.ne (h.symm.trans hf))
  have fz := (par z x zx).resolve_right (fun h => zx.ne (h.symm.trans hf))
  have py := (par y p ap).resolve_left (fun h => xp (fy.symm.trans h))
  have pz := (par z p aq).resolve_left (fun h => xp (fz.symm.trans h))
  exact yz (py.symm.trans pz)

variable [Fintype V]

/-- Balanced three-spare case with one class of degree at most two.
There is no bound on the degrees of the other class or the diameter. -/
theorem balanced_three {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel T.Adj]
    (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (bal : A.card = Aᶜ.card) (size : 5 ≤ A.card)
    (deg : ∀ t ∈ Aᶜ, T.degree t ≤ 2)
    (hs : Fintype.card V = Fintype.card W + 3)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  let H := univ.filter fun x => Fintype.card W ≤ G.degree x + 1
  let B := Aᶜ
  change A.card = B.card at bal
  have order : A.card + B.card = Fintype.card W := card_add_card_compl A
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hi : ∀ x ∈ H, Fintype.card W - 1 ≤ G.degree x := by
    intro x hx
    have h : Fintype.card W ≤ G.degree x + 1 := (mem_filter.mp hx).2
    omega
  obtain ⟨v,hv⟩ := common_pivot H A.card _ (by omega) med hi (by omega)
  obtain ⟨U,haveK,cU⟩ := exists_subset_card_eq hv
  have cV : Uᶜ.card = B.card + 3 := by have := card_add_card_compl U; omega
  let D (u : V) := Uᶜ \ G.neighborFinset u
  have cap (u : V) (hu : u ∈ U) : (D u).card ≤ 3 := by
    have h : Fintype.card W ≤ G.degree u + 1 :=
      (mem_filter.mp (mem_filter.mp (haveK hu)).1).2
    have e := outside_bound (G := G) U u hu B.card (by omega)
    unfold D
    omega
  have common (u : V) (hu : u ∈ U) : G.Adj u v := (mem_filter.mp (haveK hu)).2
  have nv : v ∉ U := fun h => (common v h).ne rfl
  have sub (u) (hu : u ∈ U) : D u ⊆ Uᶜ.erase v := by
    intro w hw
    obtain ⟨hw,ne⟩ := mem_sdiff.mp hw
    exact mem_erase.mpr ⟨fun e => ne ((G.mem_neighborFinset _ _).mpr (e.symm ▸ common _ hu)),hw⟩
  have cv : (Uᶜ.erase v).card = U.card+2 := by
    rw [card_erase_of_mem (mem_compl.mpr nv)]
    omega
  obtain ⟨i,ui,j,uj,k,uk,ij,ik,jk,met1,met2,joint⟩ := tight_triple U _ D (by omega) cv cap sub
  have bi : T.IsBipartiteWith ↑B ↑A := by
    constructor
    · exact Set.disjoint_left.mpr (fun _ h1 h2 => mem_compl.mp h1 h2)
    intro x y e
    by_cases hx : x ∈ A
    · exact .inr ⟨hx,mem_compl.mpr ((part x y e).mp hx)⟩
    exact .inl ⟨mem_compl.mpr hx,(part y x e.symm).mpr hx⟩
  have sum : (∑ y ∈ B, T.degree y) + 1 = A.card + B.card := by
    rw [isBipartiteWith_sum_degrees_eq_card_edges bi,ht.card_edgeFinset,order]
  have leaf : ∃ y ∈ B, T.degree y = 1 := by
    by_contra! bad
    have e : (∑ _y ∈ B, 2) ≤ ∑ y ∈ B, T.degree y := by
      apply sum_le_sum
      intro y hy
      obtain ⟨t,ht⟩ := ht.connected.preconnected.exists_adj_of_nontrivial y
      have pos := card_pos.mpr (show (T.neighborFinset y).Nonempty from
        ⟨t,(T.mem_neighborFinset _ _).mpr ht⟩)
      rw [card_neighborFinset_eq_degree] at pos
      have := bad y hy
      omega
    rw [sum_const_nat (m := 2) (fun _ _ => rfl)] at e
    omega
  obtain ⟨u,hu,lf⟩ := leaf
  have subset : ∀ w ∈ B, T.neighborFinset w ⊆ A :=
    fun _ hw => isBipartiteWith_neighborFinset_subset bi hw
  obtain ⟨y,hy,z,hz,uy,uz,yz,x,hx,p,hp,q,hq,xp,xq,pq,ny,nz⟩ :=
    adjacent_pairs ht A B bal (by omega) deg subset sum hu lf
  obtain ⟨f,inj,fu,fx,fp,fq⟩ := fit_three cU hx hp hq xp xq pq ui uj uk ij ik jk
  let M (w : W) := (T.neighborFinset w).biUnion (fun t => D (f t))
  let F (w : W) := Uᶜ \ M w
  have subM (w) : M w ⊆ Uᶜ := by
    intro t h
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp ha).1
  have fc (w) : (F w).card + (M w).card = B.card + 3 :=
    (card_sdiff_add_card_eq_card (subM w)).trans cV
  have mc (w) (hw : w ∈ B) : (M w).card ≤ T.degree w * 3 := by
    rw [← card_neighborFinset_eq_degree]
    apply card_biUnion_le_card_mul
    intro a ha
    exact cap _ (fu ▸ mem_image_of_mem f (subset w hw ha))
  have all (w) (hw : w ∈ B) : B.card ≤ (F w).card + 3 := by
    have := mc w hw
    have := fc w
    have := deg w hw
    omega
  have full : B.card ≤ (F u).card := by
    have := mc u hu
    have := fc u
    omega
  have sy : M y = D i ∪ D j := by simp [M,ny,fx,fp]
  have sz : M z = D i ∪ D k := by simp [M,nz,fx,fq]
  have fy : B.card ≤ (F y).card + 2 := by
    have e := fc y
    rw [sy] at e
    omega
  have fz : B.card ≤ (F z).card + 2 := by
    have e := fc z
    rw [sz] at e
    omega
  have join : B.card ≤ (F y ∪ F z).card + 1 := by
    have sub' : M y ∩ M z ⊆ Uᶜ := inter_subset_left.trans (subM y)
    have e : F y ∪ F z = Uᶜ \ (M y ∩ M z) := by
      ext w
      simp only [F,mem_union,mem_sdiff,mem_inter]
      tauto
    have num := card_sdiff_add_card_eq_card sub'
    rw [← e,sy,sz] at num
    omega
  obtain ⟨g,gi,ok⟩ := match_three B F hu hy hz uy uz yz all full fy fz join
  have edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y) :=
    fun x hx y hy e => ((part x y e).mp hx hy).elim
  have cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A :=
    fun x y e => or_iff_not_imp_right.mpr ((part x y e).mpr)
  have compat (w : ↥B) (a : W) (_ : a ∈ A) (h : T.Adj w.val a) : G.Adj (g w) (f a) := by
    obtain ⟨hu,hnot⟩ := mem_sdiff.mp (ok w)
    by_contra hn
    apply hnot
    exact mem_biUnion.mpr ⟨a,(T.mem_neighborFinset _ _).mpr h,
      mem_sdiff.mpr ⟨hu,fun t => hn ((G.mem_neighborFinset _ _).mp t).symm⟩⟩
  have free (w : ↥B) : g w ∉ A.image f := by
    rw [fu]
    exact mem_compl.mp (mem_sdiff.mp (ok w)).1
  obtain ⟨c,_⟩ := glue A f inj edge cov g gi free compat
  exact ⟨c⟩

end LKS.Triples
