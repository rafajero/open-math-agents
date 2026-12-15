import Growing
/-!
# Pairs of adjacent two-element neighbourhoods for four unused vertices

Research by @rafajero. Continues Growing.lean (4eea3e49), with no open
step hypotheses. Throughout, d counts unused vertices of the host.
-/
open SimpleGraph Finset
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Triples LKS.Growing
namespace LKS.Patch
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

/-- Choose a centre among three four-element rows through a common point.
Both edges lose at most seven positions. Together they lose at most five. -/
theorem four_rows (U X : Finset V) (D : V → Finset V)
    (large : 2*U.card > X.card) (sz : 4 ≤ X.card)
    (cap : ∀ u ∈ U, (D u).card ≤ 4) (sub : ∀ u ∈ U, D u ⊆ X) :
    ∃ i ∈ U, ∃ j ∈ U, ∃ k ∈ U, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (D i ∪ D j).card ≤ 7 ∧ (D i ∪ D k).card ≤ 7 ∧
      ((D i ∪ D j) ∩ (D i ∪ D k)).card ≤ 5 := by
  have aug : ∀ u : V, ∃ F : Finset V, u ∈ U → D u ⊆ F ∧ F ⊆ X ∧ F.card = 4 := by
    intro u
    by_cases h : u ∈ U
    · obtain ⟨F,a,b,c⟩ := exists_subsuperset_card_eq (sub u h) (cap u h) (by omega)
      exact ⟨F,fun _ => ⟨a,b,c⟩⟩
    exact ⟨∅,fun hu => (h hu).elim⟩
  choose F cov using aug
  have many : ∃ w ∈ X, 2 < (U.filter fun u => w ∈ F u).card := by
    by_contra! bad
    have e : U.card * 4 ≤ X.card * 2 := by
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
      (D a ∪ D b).card ≤ 7 := by
    have h := card_le_card (union_subset_union (cov a ha).1 (cov b hb).1)
    have pos := card_pos.mpr (show (F a ∩ F b).Nonempty from ⟨w,mem_inter.mpr ⟨wa,wb⟩⟩)
    have e := card_union_add_card_inter (F a) (F b)
    rw [(cov a ha).2.2,(cov b hb).2.2] at e
    omega
  have orient (a b c : V) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
      (wa : w ∈ F a) (wb : w ∈ F b) (wc : w ∈ F c) :
      ((D a ∪ D b) ∩ (D a ∪ D c)).card ≤ 5 ∨
      ((D b ∪ D c) ∩ (D b ∪ D a)).card ≤ 5 := by
    have aux (u v t : V) (hu : u ∈ U) (hv : v ∈ U) (ht : t ∈ U)
        (h : ((F v ∩ F t) \ F u).card ≤ 1) :
        ((D u ∪ D v) ∩ (D u ∪ D t)).card ≤ 5 := by
      rw [← union_inter_distrib_left]
      have sub' : D u ∪ (D v ∩ D t) ⊆ F u ∪ ((F v ∩ F t) \ F u) := by
        intro x hx
        rcases mem_union.mp hx with a|a
        · exact mem_union_left _ ((cov _ hu).1 a)
        by_cases h : x ∈ F u
        · exact mem_union_left _ h
        obtain ⟨v',t'⟩ := mem_inter.mp a
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr
          ⟨(cov _ hv).1 v',(cov _ ht).1 t'⟩,h⟩)
      have := (card_le_card sub').trans (card_union_le _ _)
      have := (cov u hu).2.2
      omega
    by_cases h : ((F b ∩ F c) \ F a).card ≤ 1
    · exact .inl (aux _ _ _ ha hb hc h)
    right
    apply aux _ _ _ hb hc ha
    let Y := (F b ∩ F c) \ F a
    let Z := (F c ∩ F a) \ F b
    have dis : Disjoint Y Z := disjoint_left.mpr (fun _ hy hz =>
      (mem_sdiff.mp hz).2 (mem_inter.mp (mem_sdiff.mp hy).1).1)
    have total : Y ∪ Z ⊆ (F c).erase w := by
      intro x hx
      rcases mem_union.mp hx with y|z
      · exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp y).2 (e.symm ▸ wa),(mem_inter.mp (mem_sdiff.mp y).1).2⟩
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp z).2 (e.symm ▸ wb),(mem_inter.mp (mem_sdiff.mp z).1).1⟩
    have num := card_le_card total
    rw [card_union_of_disjoint dis,card_erase_of_mem wc,(cov c hc).2.2] at num
    unfold Y Z at num
    omega
  rcases orient i j k ui uj uk wi wj wk with h|h
  · exact ⟨i,ui,j,uj,k,uk,ij,ik,jk,bound _ _ ui uj wi wj,bound _ _ ui uk wi wk,h⟩
  exact ⟨j,uj,k,uk,i,ui,jk,ij.symm,ik.symm,bound _ _ uj uk wj wk,bound _ _ uj ui wj wi,h⟩

lemma patch {A K : Finset W} {U : Finset V} (ks : K ⊆ A)
    {f h : W → V} (inj : Set.InjOn f ↑A) (fu : A.image f = U)
    (hi : Set.InjOn h ↑(A \ K)) (hh : (A \ K).image h = (A \ K).image f) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      (∀ t ∈ K, g t = f t) ∧ ∀ t ∈ A \ K, g t = h t := by
  let g (x : W) := if x ∈ K then f x else h x
  have aux (x : W) (ax : x ∈ A) (nx : x ∉ K) : ∃ z ∈ A \ K, f z = h x :=
    mem_image.mp (show h x ∈ (A \ K).image f from hh ▸
      mem_image_of_mem h (mem_sdiff.mpr ⟨ax,nx⟩))
  have diff (x y : W) (kx : x ∈ K) (ay : y ∈ A) (ny : y ∉ K) : f x ≠ h y := by
    obtain ⟨z,hz,e⟩ := aux y ay ny
    intro he
    have xz := inj (ks kx) (mem_sdiff.mp hz).1 (he.trans e.symm)
    exact (mem_sdiff.mp hz).2 (xz ▸ kx)
  have gi : Set.InjOn g ↑A := by
    intro x ax y ay eq
    unfold g at eq
    split_ifs at eq with kx ky ky
    · exact inj ax ay eq
    · exact (diff x y kx ay ky eq).elim
    · exact (diff y x ky ax kx eq.symm).elim
    · exact hi (mem_sdiff.mpr ⟨ax,kx⟩) (mem_sdiff.mpr ⟨ay,ky⟩) eq
  refine ⟨g,gi,?_,fun t kt => if_pos kt,fun t ht => if_neg (mem_sdiff.mp ht).2⟩
  · rw [← fu]
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,ax,rfl⟩ := mem_image.mp hy
      unfold g
      split
      · exact mem_image_of_mem f ax
      next nx =>
        obtain ⟨z,hz,e⟩ := aux x ax nx
        exact mem_image.mpr ⟨z,(mem_sdiff.mp hz).1,e⟩
    rw [card_image_of_injOn inj,card_image_of_injOn gi]

variable [Fintype W] {T : SimpleGraph W} [DecidableRel T.Adj]

/-- A pair of adjacent subdivisions using three available vertices. -/
lemma fork (ht : T.IsTree) {A C : Finset W} (many : A.card < 2*C.card)
    (sub : ∀ w ∈ C, T.neighborFinset w ⊆ A)
    (deg : ∀ w ∈ C, T.degree w = 2) :
    ∃ y ∈ C, ∃ z ∈ C, y ≠ z ∧
      ∃ x ∈ A, ∃ p ∈ A, ∃ q ∈ A, x ≠ p ∧ x ≠ q ∧ p ≠ q ∧
      T.neighborFinset y = {x,p} ∧ T.neighborFinset z = {x,q} := by
  have share : ∃ x ∈ A, 1 < (C.filter fun y => T.Adj y x).card := by
    by_contra! bad
    have h : C.card * 2 ≤ A.card * 1 := by
      apply card_mul_le_card_mul T.Adj
      · intro t h
        have e : bipartiteAbove T.Adj A t = T.neighborFinset t := by
          ext x
          rw [mem_bipartiteAbove,mem_neighborFinset]
          exact ⟨fun h => h.2,fun a => ⟨sub _ h ((T.mem_neighborFinset _ _).mpr a),a⟩⟩
        rw [e,card_neighborFinset_eq_degree,deg t h]
      exact bad
    omega
  obtain ⟨x,hx,e⟩ := share
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp e
  obtain ⟨cy,yx⟩ := mem_filter.mp hy
  obtain ⟨cz,zx⟩ := mem_filter.mp hz
  have other (w) (hw : w ∈ C) (e : T.Adj w x) :
      ∃ p ∈ A, x ≠ p ∧ T.neighborFinset w = {x,p} ∧ T.Adj w p := by
    have h : (T.neighborFinset w).card = 2 := by rw [card_neighborFinset_eq_degree,deg w hw]
    have xx : x ∈ T.neighborFinset w := (T.mem_neighborFinset _ _).mpr e
    have s : ((T.neighborFinset w).erase x).card = 1 := by
      rw [card_erase_of_mem xx,h]
    obtain ⟨p,hp⟩ := card_eq_one.mp s
    have hpx : p ∈ (T.neighborFinset w).erase x := by rw [hp]; simp
    obtain ⟨px,pw⟩ := mem_erase.mp hpx
    have orig := insert_erase xx
    rw [hp] at orig
    exact ⟨p,sub _ hw pw, px.symm,orig.symm,(T.mem_neighborFinset _ _).mp pw⟩
  obtain ⟨p,hp,xp,yp,ap⟩ := other _ cy yx
  obtain ⟨q,hq,xq,zq,aq⟩ := other _ cz zx
  refine ⟨y,cy,z,cz,yz,x,hx,p,hp,q,hq,xp,xq,?_,yp,zq⟩
  intro h
  subst q
  have bound := overlap ht yz
  rw [yp,zq,inter_self,card_eq_two.mpr ⟨_,_,xp,rfl⟩] at bound
  omega

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A pair of lists with union size at least b-1 and individual sizes at least b-3. -/
def Strong (T : SimpleGraph W) (G : SimpleGraph V) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (U : Finset V) (f : W → V) (y z : W) : Prop :=
  Uᶜ.card ≤ (options T G U f y).card+7 ∧ Uᶜ.card ≤ (options T G U f z).card+7 ∧
    Uᶜ.card ≤ (options T G U f y ∪ options T G U f z).card+5

/-- Install a strong pair on a fresh set of rows, preserving the already fixed K. -/
theorem install (ht : T.IsTree) {A C K : Finset W} {U : Finset V} {f : W → V}
    (ks : K ⊆ A) (fi : Set.InjOn f ↑A) (fu : A.image f = U)
    (large : Uᶜ.card ≤ 2*(A \ K).card) (sz : 5 ≤ Uᶜ.card)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ 4)
    {v : V} (common : ∀ u ∈ U, G.Adj u v)
    (many : (A \ K).card < 2*C.card) (sub : ∀ w ∈ C, T.neighborFinset w ⊆ A \ K)
    (deg : ∀ w ∈ C, T.degree w = 2) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧ (∀ t ∈ K, g t = f t) ∧
    ∃ y ∈ C, ∃ z ∈ C, y ≠ z ∧
      (T.neighborFinset y ∪ T.neighborFinset z).card = 3 ∧ Strong T G U g y z := by
  let D (u : V) := Uᶜ \ G.neighborFinset u
  let L := (A \ K).image f
  have lu : L ⊆ U := by rw [← fu]; exact image_mono f sdiff_subset
  have cl : L.card = (A \ K).card :=
    card_image_of_injOn (fi.mono (fun _ h => (mem_sdiff.mp h).1))
  let X := Uᶜ.erase v
  have nv : v ∉ U := fun h => (common v h).ne rfl
  have cx : X.card+1 = Uᶜ.card := card_erase_add_one (mem_compl.mpr nv)
  have sx (u) (hu : u ∈ L) : D u ⊆ X := by
    intro w hw
    obtain ⟨ho,no⟩ := mem_sdiff.mp hw
    exact mem_erase.mpr ⟨fun e => no ((G.mem_neighborFinset _ _).mpr (e.symm ▸ common _ (lu hu))),ho⟩
  obtain ⟨i,ui,j,uj,k,uk,ij,ik,jk,met1,met2,joint⟩ :=
    four_rows L X D (by omega) (by omega) (fun _ h => cap _ (lu h)) sx
  obtain ⟨y,hy,z,hz,yz,x,hx,p,hp,q,hq,xp,xq,pq,ny,nz⟩ := fork ht many sub deg
  obtain ⟨h,hi,hh,hx',hp',hq'⟩ := fit_three cl hx hp hq xp xq pq ui uj uk ij ik jk
  obtain ⟨g,gi,gu,gk,gh⟩ := patch ks fi fu hi hh
  refine ⟨g,gi,gu,gk,y,hy,z,hz,yz,?_,?_⟩
  · rw [ny,nz]
    have e : ({x,p} : Finset W) ∪ {x,q} = {x,p,q} := by ext; simp
    rw [e]
    exact card_eq_three.mpr ⟨x,p,q,xp,xq,pq,rfl⟩
  have sy : options T G U g y = Uᶜ \ (D i ∪ D j) := by
    simp [options,ny,D]
    rw [gh x hx,gh p hp,hx',hp']
  have sz' : options T G U g z = Uᶜ \ (D i ∪ D k) := by
    simp [options,nz,D]
    rw [gh x hx,gh q hq,hx',hq']
  unfold Strong
  rw [sy,sz']
  have e : Uᶜ \ (D i ∪ D j) ∪ Uᶜ \ (D i ∪ D k) =
      Uᶜ \ ((D i ∪ D j) ∩ (D i ∪ D k)) := by
    ext
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  rw [e]
  exact ⟨card_le_card_sdiff_add_card.trans (Nat.add_le_add_left met1 _),
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left met2 _),
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left joint _)⟩

/-- A large Hall obstruction must omit an endpoint of a strong pair,
and must omit both if its size is exactly b-3. -/
lemma forced {y z : W} {f : W → V} {U R : Finset V} {J : Finset W} {b : ℕ}
    (size : Uᶜ.card = b+4) (yz : y ≠ z) (p : Strong T G U f y z)
    (lt : J.card < b) (low : R.card < J.card) (le : ∀ t ∈ J, options T G U f t ⊆ R) :
    1 ≤ (({y,z} : Finset W) \ J).card ∧
      (J.card+3 ≤ b → 2 ≤ (({y,z} : Finset W) \ J).card) := by
  obtain ⟨a,c,e⟩ := p
  constructor
  · by_cases h : y ∈ J
    · have no : z ∉ J := by
        intro j
        have := card_le_card (union_subset (le _ h) (le _ j))
        omega
      exact card_pos.mpr ⟨z,mem_sdiff.mpr ⟨by simp,no⟩⟩
    exact card_pos.mpr ⟨y,mem_sdiff.mpr ⟨by simp,h⟩⟩
  intro near
  have ny : y ∉ J := fun h => by have := card_le_card (le _ h); omega
  have nz : z ∉ J := fun h => by have := card_le_card (le _ h); omega
  exact one_lt_card.mpr ⟨y,mem_sdiff.mpr ⟨by simp,ny⟩,z,mem_sdiff.mpr ⟨by simp,nz⟩,yz⟩

/-- With at most b-2 nonleaves one protected pair is sufficient.
In the tight case the opposite side has maximum degree two and a
second pair fits outside the three rows already used. -/
theorem protect (ht : T.IsTree) {A B M E : Finset W}
    (sm : A.card ≤ B.card) (large : 10 ≤ B.card)
    (mb : M.card < B.card) (em : E ⊆ M)
    (few : A.card < 2*E.card) (nearly : B.card ≤ A.card+2)
    (sub : ∀ t ∈ E, T.neighborFinset t ⊆ A)
    (deg : ∀ t ∈ E, T.degree t = 2)
    (path : B.card = M.card+1 → A.card = B.card ∧ E = M ∧ ∀ t ∈ A, T.degree t ≤ 2)
    {U : Finset V} {f : W → V} (fi : Set.InjOn f ↑A) (fu : A.image f = U)
    (size : Uᶜ.card = B.card+4) (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ 4)
    {v : V} (common : ∀ u ∈ U, G.Adj u v) :
    ∃ h : W → V, Set.InjOn h ↑A ∧ A.image h = U ∧
      ∀ J ⊆ M, ∀ R : Finset V, R.card < J.card → (∀ t ∈ J, options T G U h t ⊆ R) →
        J.card+4 ≤ B.card := by
  obtain ⟨g,gi,gu,_,y,ey,z,ez,yz,sz,strong⟩ :=
    install (G := G) ht (empty_subset A) fi fu (by rw [sdiff_empty]; omega)
      (by omega) cap common (by rw [sdiff_empty]; omega : (A \ ∅).card < 2*E.card)
      (by rw [sdiff_empty]; exact sub) deg
  have pm : ({y,z} : Finset W) ⊆ M := insert_subset_iff.mpr
    ⟨em ey,singleton_subset_iff.mpr (em ez)⟩
  by_cases one : B.card = M.card+1
  swap
  · refine ⟨g,gi,gu,?_⟩
    intro J jm R low le
    have cj := card_le_card jm
    obtain ⟨l,l'⟩ := forced size yz strong (by omega) low le
    have up := card_le_card (sdiff_subset_sdiff pm (Subset.refl J))
    have := card_sdiff_add_card_eq_card jm
    by_contra! short
    have := l' (by omega)
    omega
  obtain ⟨eq,ef,dx⟩ := path one
  let K := T.neighborFinset y ∪ T.neighborFinset z
  change K.card = 3 at sz
  have ks : K ⊆ A := union_subset (sub _ ey) (sub _ ez)
  let D := K.biUnion fun x => T.neighborFinset x
  have bd (x) (hx : x ∈ K) : (T.neighborFinset x).card ≤ 2 := by
    rw [card_neighborFinset_eq_degree]
    exact dx _ (ks hx)
  have cd : D.card < K.card*2 := by
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < (T.neighborFinset y).card by
      rw [card_neighborFinset_eq_degree,deg _ ey]; omega)
    have ik : i ∈ K := mem_union_left _ hi
    have jk : j ∈ K := mem_union_left _ hj
    apply saving_union K (fun t => T.neighborFinset t) 2 bd ik jk ij
    have := card_union_add_card_inter (T.neighborFinset i) (T.neighborFinset j)
    have ci := bd i ik
    have cj := bd j jk
    have pos : 0 < (T.neighborFinset i ∩ T.neighborFinset j).card := card_pos.mpr
      ⟨y,mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr ((T.mem_neighborFinset _ _).mp hi).symm,
        (T.mem_neighborFinset _ _).mpr ((T.mem_neighborFinset _ _).mp hj).symm⟩⟩
    omega
  let C := E \ D
  have cc : E.card ≤ C.card + D.card := card_le_card_sdiff_add_card
  have ac := card_sdiff_of_subset ks
  have sub' (w) (hw : w ∈ C) : T.neighborFinset w ⊆ A \ K := by
    intro t h
    obtain ⟨we,no⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨sub _ we h,fun k => no (mem_biUnion.mpr
      ⟨t,k,(T.mem_neighborFinset _ _).mpr ((T.mem_neighborFinset _ _).mp h).symm⟩)⟩
  have ce : C ⊆ E := sdiff_subset
  have em' : E.card = M.card := congrArg card ef
  obtain ⟨h,hi,hu,keep,i,ci,j,cj,ij,_,other⟩ := install ht ks gi gu (by omega) (by omega)
    cap common (show (A \ K).card < 2*C.card by omega) sub' (fun t ht => deg t (ce ht))
  have fixed (t) (tk : T.neighborFinset t ⊆ K) : options T G U h t = options T G U g t := by
    ext w
    rw [opt_iff,opt_iff]
    refine and_congr_right (fun _ => ⟨fun a x hx => ?_,fun a x hx => ?_⟩)
    · rw [← keep x (tk hx)]
      exact a x hx
    rw [keep x (tk hx)]
    exact a x hx
  have both : Strong T G U h y z := by
    unfold Strong
    rw [fixed y subset_union_left,fixed z subset_union_right]
    exact strong
  have outside (t) (tc : t ∈ C) : t ∉ ({y,z} : Finset W) := by
    intro ht
    have inside : T.neighborFinset t ⊆ K := by
      rcases mem_insert.mp ht with rfl|ht
      · exact subset_union_left
      rw [mem_singleton.mp ht]
      exact subset_union_right
    have hn : (T.neighborFinset t).Nonempty :=
      card_pos.mp (by rw [card_neighborFinset_eq_degree,deg _ (ce tc)]; omega)
    obtain ⟨x,hx⟩ := hn
    exact (mem_sdiff.mp (sub' t tc hx)).2 (inside hx)
  have dis : Disjoint ({y,z} : Finset W) {i,j} := by
    apply Finset.disjoint_left.mpr
    intro w hw wj
    rcases mem_insert.mp wj with rfl|a
    · exact outside _ ci hw
    exact outside _ cj (mem_singleton.mp a ▸ hw)
  have qm : ({i,j} : Finset W) ⊆ M := insert_subset_iff.mpr
    ⟨em (ce ci),singleton_subset_iff.mpr (em (ce cj))⟩
  refine ⟨h,hi,hu,?_⟩
  intro J jm R low le
  have jc := card_le_card jm
  obtain ⟨a,a'⟩ := forced size yz both (by omega) low le
  obtain ⟨c,c'⟩ := forced size ij other (by omega) low le
  have up := card_le_card (union_subset (sdiff_subset_sdiff pm (Subset.refl J))
    (sdiff_subset_sdiff qm (Subset.refl J)))
  rw [card_union_of_disjoint (dis.mono sdiff_subset sdiff_subset)] at up
  have := card_sdiff_add_card_eq_card jm
  have := a' (by omega)
  omega

end LKS.Patch

/-!
# Consecutive reservations of expensive lists

Research by @rafajero. The numerical sufficient condition uses d unused
vertices and any number of high-degree lists up to d.
-/
open SimpleGraph Finset
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Growing LKS.Patch
namespace LKS.Reserve
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

/-- At a step with r earlier reservations, t is the new degree minus
one, j the number of intersections, x the number of possible columns,
and y the number of unassigned rows. -/
def Room (b d m : ℕ) : Prop :=
  ∀ r t j x y : ℕ, r+2 ≤ m → 1 ≤ t → b+1 ≤ t*d+d → 2*t+1 ≤ b →
    j ≤ r → b+d ≤ x+j*d+r+1 → 2*t+1 ≤ y+r → (∀ l : ℕ, l*d ≤ b → 2*t+1+l*r ≤ b) →
    y*d < x*(y-(t-j))

theorem quadratic {b d : ℕ} (pos : 1 ≤ d) (big : d*d ≤ b) : Room b d d := by
  intro r t j x y room _ heavy bound overlap cx cy _
  have large : d ≤ t := by
    by_contra! h
    have u := Nat.mul_le_mul_right d (show t+1 ≤ d by omega)
    rw [Nat.add_mul,one_mul] at u
    omega
  let h := d-j-1
  have hp : 1 ≤ h := by unfold h; omega
  have eq : h+1+j = d := by unfold h; omega
  have xh : (h+1)*d ≤ x := by
    have z := congrArg (fun u => u*d) eq
    change (h+1+j)*d = d*d at z
    rw [Nat.add_mul] at z
    omega
  let u := y-(t-j)
  have uh : t-h+2 ≤ u := by unfold u h; omega
  have hu : t < h*u := by
    have q := Nat.mul_le_mul_left h uh
    rw [Nat.mul_add] at q
    have z := Nat.mul_le_mul_right (t-h) hp
    rw [one_mul] at z
    omega
  have l : y < (h+1)*u := by
    have e : y ≤ u+t := by unfold u; omega
    rw [Nat.add_mul,one_mul]
    omega
  have a := Nat.mul_lt_mul_of_pos_right l pos
  rw [Nat.mul_assoc,Nat.mul_comm u,← Nat.mul_assoc] at a
  exact a.trans_le (Nat.mul_le_mul_right _ xh)

theorem four {b : ℕ} (big : 12 ≤ b) : Room b 4 4 := by
  intro r t j x y room _ heavy bound overlap cx cy extra
  have e := extra 3 (by omega)
  have wp : 0 < y-(t-j) := by omega
  by_cases large : 8 ≤ x
  · have z := Nat.mul_le_mul_right (y-(t-j)) large
    by_cases hj : j = 0
    · have z' := Nat.mul_le_mul_right (y-(t-j)) (show 12 ≤ x by omega)
      omega
    omega
  by_cases six : 7 ≤ x
  · have z := Nat.mul_le_mul_right (y-(t-j)) six
    omega
  have z := Nat.mul_le_mul_right (y-(t-j)) (show 6 ≤ x by omega)
  omega

theorem two {b : ℕ} (big : 5 ≤ b) : Room b 4 2 := by
  intro r t j x y room _ _ _ overlap cx cy _
  have z := Nat.mul_le_mul_right (y-(t-j)) (show 8 ≤ x by omega)
  omega

theorem three {b : ℕ} (big : 8 ≤ b) : Room b 4 3 := by
  intro r t j x y room _ _ _ overlap cx cy extra
  have l := extra 2 (by omega)
  by_cases hj : j = 0
  · have z := Nat.mul_le_mul_right (y-(t-j)) (show 10 ≤ x by omega)
    omega
  by_cases hx : 8 ≤ x
  · have z := Nat.mul_le_mul_right (y-(t-j)) hx
    omega
  by_cases h : x = 7
  · rw [h]
    omega
  rw [show x = 6 by omega]
  omega

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Pivot away from L while preserving K. Count missing incidences in
the still available rectangle. -/
theorem flexible {A K S : Finset W} {U L : Finset V} {f : W → V} {b d r t m : ℕ}
    (ks : K ⊆ A) (ss : S ⊆ A) (inj : Set.InjOn f ↑A) (fu : A.image f = U)
    (v : V) (cv : Uᶜ.card = b+d) (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d)
    (cl : L.card ≤ r+1) (cs : S.card = t+1)
    (over : (S ∩ K).card ≤ r) (room : Room b d m)
    (few : r+2 ≤ m) (pos : 1 ≤ t) (heavy : b+1 ≤ t*d+d) (bound : 2*t+1 ≤ b)
    (cy : 2*t+1 ≤ (A \ K).card+r)
    (extra : (∀ l : ℕ, l*d ≤ b → 2*t+1+l*r ≤ b)) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧ (∀ a ∈ K, g a = f a) ∧
      ∃ w ∉ U, w ∉ L ∧ ∀ a ∈ S, G.Adj (g a) w := by
  let M := (S ∩ K).biUnion (fun t => Uᶜ \ G.neighborFinset (f t))
  let X := (Uᶜ \ M) \ L
  let Y := (A \ K).image f
  have eq : Y.card = (A \ K).card :=
    card_image_of_injOn (inj.mono (fun _ h => (mem_sdiff.mp h).1))
  have yu : Y ⊆ U := by rw [← fu]; exact image_mono f sdiff_subset
  have cx : b+d ≤ X.card+(S ∩ K).card*d+r+1 := by
    have h : M.card ≤ (S ∩ K).card*d := card_biUnion_le_card_mul _ _ _
      (fun a ha => cap _ (fu ▸ mem_image_of_mem f (ks (mem_inter.mp ha).2)))
    have h1 := card_le_card_sdiff_add_card (s := Uᶜ) (t := M)
    have h2 := card_le_card_sdiff_add_card (s := Uᶜ \ M) (t := L)
    unfold X
    omega
  have col : ∃ w ∈ X, (S \ K).card ≤ (Y.filter fun u => G.Adj u w).card := by
    by_contra! bad
    have cnt : X.card * (Y.card-(t-(S ∩ K).card)) ≤ Y.card*d := by
      apply card_mul_le_card_mul (fun w u => ¬G.Adj u w)
      · intro w hw
        have e : bipartiteAbove (fun w u => ¬G.Adj u w) Y w = Y.filter (fun u => ¬G.Adj u w) := rfl
        rw [e]
        have := card_filter_add_card_filter_not (s := Y) (fun u => G.Adj u w)
        have := card_sdiff_add_card_inter S K
        have := bad w hw
        omega
      intro u hu
      apply le_trans _ (cap u (yu hu))
      apply card_le_card
      intro w hw
      obtain ⟨wx,nw⟩ := mem_filter.mp hw
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp wx).1).1,
        fun h => nw ((G.mem_neighborFinset _ _).mp h)⟩
    rw [eq] at cnt
    exact (room r t _ _ _ few pos heavy bound over cx cy extra).not_ge cnt
  obtain ⟨w,hw,en⟩ := col
  obtain ⟨g,gi,gu,gk,gw⟩ := refit v ks ss inj fu (filter_subset _ Y) en
  obtain ⟨hw,wl⟩ := mem_sdiff.mp hw
  obtain ⟨wo,wm⟩ := mem_sdiff.mp hw
  refine ⟨g,gi,gu,gk,w,mem_compl.mp wo,wl,?_⟩
  intro a ha
  by_cases h : a ∈ K
  · rw [gk a h]
    by_contra he
    exact wm (mem_biUnion.mpr ⟨a,mem_inter.mpr ⟨ha,h⟩,
      mem_sdiff.mpr ⟨wo,fun e => he ((G.mem_neighborFinset _ _).mp e)⟩⟩)
  exact (mem_filter.mp (gw a (mem_sdiff.mpr ⟨ha,h⟩))).2

variable [Fintype W] {T : SimpleGraph W} [DecidableRel T.Adj]

/-- Sequentially secure all but a largest member of C. A common pivot
will later be used for the omitted member. -/
theorem sequence_of_pivots (ht : T.IsTree) {A B C : Finset W}
    (small : A.card ≤ B.card) (tot : (∑ t ∈ B, (T.degree t-1))+1 = A.card)
    (sub : ∀ t ∈ B, T.neighborFinset t ⊆ A) {d : ℕ}
    {m : ℕ} (room : Room B.card d m) (cb : C ⊆ B) (cc : C.card ≤ m)
    (pos : ∀ t ∈ C, 1 ≤ T.degree t-1)
    (heavy : ∀ t ∈ C, B.card+1 ≤ (T.degree t-1)*d+d)
    {w : W} (wc : w ∈ C) (mx : ∀ y ∈ C, T.degree y ≤ T.degree w)
    {U : Finset V} {f : W → V} (fi : Set.InjOn f ↑A) (fu : A.image f = U)
    (v : V) (cv : Uᶜ.card = B.card+d)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d) :
    ∀ I ⊆ C.erase w, ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      ∃ p : W → V, Set.InjOn p ↑I ∧ ∀ t ∈ I, p t ≠ v ∧ p t ∈ options T G U g t := by
  let e (t : W) := T.degree t-1
  change (∑ t ∈ B, e t)+1 = A.card at tot
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨f,fi,fu,f,fi.mono (by simp),by simp⟩
  | @insert y I yi ih =>
    intro ic
    obtain ⟨hy,is⟩ := insert_subset_iff.mp ic
    obtain ⟨yw,yc⟩ := mem_erase.mp hy
    obtain ⟨g,gi,gu,p,pi,po⟩ := ih is
    have ib : I ⊆ B := is.trans ((erase_subset _ _).trans cb)
    have few : I.card+2 ≤ m := by
      have u := card_le_card ic
      rw [card_insert_of_notMem yi,card_erase_of_mem wc] at u
      omega
    let K := I.biUnion fun t => T.neighborFinset t
    let S := T.neighborFinset y
    have ks : K ⊆ A := by
      intro x hx
      obtain ⟨t,ht,tx⟩ := mem_biUnion.mp hx
      exact sub t (ib ht) tx
    have ss : S ⊆ A := sub _ (cb yc)
    have overlap' : (S ∩ K).card ≤ I.card := by
      have h : S ∩ K ⊆ I.biUnion (fun a => S ∩ T.neighborFinset a) := by
        intro x hx
        obtain ⟨s,k⟩ := mem_inter.mp hx
        obtain ⟨t,ht,tx⟩ := mem_biUnion.mp k
        exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨s,tx⟩⟩
      have q := card_biUnion_le_card_mul I (fun a => S ∩ T.neighborFinset a) 1
        (fun a ha => overlap ht (show y ≠ a from fun h => yi (h.symm ▸ ha)))
      rw [mul_one] at q
      exact (card_le_card h).trans q
    have cost : (∑ t ∈ I, e t)+2*e y+1 ≤ A.card := by
      have full : insert w (insert y I) ⊆ B :=
        insert_subset_iff.mpr ⟨cb wc,insert_subset_iff.mpr ⟨cb yc,ib⟩⟩
      have u : (∑ t ∈ insert w (insert y I), e t) ≤ ∑ t ∈ B, e t :=
        sum_le_sum_of_subset full
      have nw : w ∉ insert y I := fun h => (mem_erase.mp (ic h)).1 rfl
      rw [sum_insert nw,sum_insert yi] at u
      have l : e y ≤ e w := Nat.sub_le_sub_right (mx _ yc) _
      omega
    have ck : K.card ≤ (∑ t ∈ I, e t)+I.card := by
      have h : K.card ≤ ∑ t ∈ I, (e t+1) := by
        refine card_biUnion_le.trans (sum_le_sum ?_)
        intro t _
        rw [card_neighborFinset_eq_degree]
        unfold e
        omega
      rwa [sum_add_distrib,sum_const_nat (m := 1) (fun _ _ => rfl),mul_one] at h
    have ex : ∀ l : ℕ, l*d ≤ B.card → 2*e y+1+l*I.card ≤ B.card := by
      intro l hl
      have z : (∑ _t ∈ I, l) ≤ ∑ t ∈ I, e t := by
        apply sum_le_sum
        intro a ha
        have lim := heavy _ (mem_erase.mp (is ha)).2
        change B.card+1 ≤ e a*d+d at lim
        by_contra! low
        have u := (Nat.mul_le_mul_right d (show e a + 1 ≤ l by omega)).trans hl
        rw [Nat.add_mul,one_mul] at u
        omega
      rw [sum_const_nat (m := l) (fun _ _ => rfl),Nat.mul_comm I.card] at z
      omega
    let L := insert v (I.image p)
    have cl : L.card ≤ I.card+1 := (card_insert_le _ _).trans
      (Nat.add_le_add_right card_image_le _)
    have cy : 2*e y+1 ≤ (A \ K).card+I.card := by
      rw [card_sdiff_of_subset ks]
      omega
    have ey := pos y yc
    have cs : S.card = e y+1 := by
      unfold S e
      rw [card_neighborFinset_eq_degree]
      omega
    obtain ⟨h,hi,hu,hg,z,nz,zl,hz⟩ := flexible ks ss gi gu v cv cap cl cs overlap' room
      few ey (heavy _ yc) (by omega) cy ex
    let q (u : W) := if u = y then z else p u
    have new (t) (it : t ∈ I) : q t = p t :=
      if_neg (fun a : t = y => yi (a ▸ it))
    have different (t) (it : t ∈ I) : q t ≠ q y := by
      rw [new _ it,show q y = z from if_pos rfl]
      exact fun e => zl (mem_insert_of_mem (mem_image.mpr ⟨t,it,e⟩))
    have qi : Set.InjOn q ↑(insert y I) := by
      intro a ha b hb eq
      rcases mem_insert.mp ha with rfl|ia <;> rcases mem_insert.mp hb with rfl|ib'
      · rfl
      · exact (different _ ib' eq.symm).elim
      · exact (different _ ia eq).elim
      rw [new _ ia,new _ ib'] at eq
      exact pi ia ib' eq
    refine ⟨h,hi,hu,q,qi,?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl|ia
    · rw [show q a = z from if_pos rfl]
      exact ⟨fun h => zl (h.symm ▸ mem_insert_self _ _),opt_iff.mpr ⟨nz,hz⟩⟩
    rw [new _ ia]
    obtain ⟨av,ap⟩ := po a ia
    obtain ⟨au,ag⟩ := opt_iff.mp ap
    refine ⟨av,opt_iff.mpr ⟨au,?_⟩⟩
    intro x ax
    rw [hg x (mem_biUnion.mpr ⟨a,ia,ax⟩)]
    exact ag x ax

/-- Secure Hall's condition for the entire family of expensive lists. -/
theorem reserve (ht : T.IsTree) {A B C : Finset W}
    (small : A.card ≤ B.card) (tot : (∑ t ∈ B, (T.degree t-1))+1 = A.card)
    (sub : ∀ t ∈ B, T.neighborFinset t ⊆ A) {d : ℕ}
    {m : ℕ} (room : Room B.card d m) (cb : C ⊆ B) (cc : C.card ≤ m)
    (pos : ∀ t ∈ C, 1 ≤ T.degree t-1)
    (heavy : ∀ t ∈ C, B.card+1 ≤ (T.degree t-1)*d+d)
    {U : Finset V} {f : W → V} (fi : Set.InjOn f ↑A) (fu : A.image f = U)
    (v : V) (cv : Uᶜ.card = B.card+d)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d)
    (common : ∀ u ∈ U, G.Adj u v) (ne : C.Nonempty) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      ∀ J ⊆ C, ∀ R : Finset V, (∀ t ∈ J, options T G U g t ⊆ R) → J.card ≤ R.card := by
  obtain ⟨w,wc,mx⟩ := exists_max_image C (fun a => T.degree a) ne
  obtain ⟨g,gi,gu,p,pi,po⟩ := sequence_of_pivots ht small tot sub room cb cc pos heavy wc mx fi fu v cv cap
    (C.erase w) (Subset.refl _)
  refine ⟨g,gi,gu,?_⟩
  intro J jc R le
  by_cases empty : J.card = 0
  · omega
  obtain ⟨a,ja⟩ := card_pos.mp (show 0 < J.card by omega)
  have vr : v ∈ R := le a ja (opt_iff.mpr ⟨fun h => (common v h).ne rfl,
    fun x hx => common _ (gu ▸ mem_image_of_mem g (sub _ (cb (jc ja)) hx))⟩)
  have je : J.erase w ⊆ C.erase w := fun t h =>
    mem_erase.mpr ⟨(mem_erase.mp h).1,jc (mem_erase.mp h).2⟩
  have h : (J.erase w).image p ⊆ R.erase v := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := po t (je ht)
    exact mem_erase.mpr ⟨a,le _ (mem_erase.mp ht).2 b⟩
  have c := card_le_card h
  rw [card_image_of_injOn (pi.mono (fun _ h => je h)),card_erase_of_mem vr] at c
  have := pred_card_le_card_erase (s := J) (a := w)
  have := card_pos.mpr (show R.Nonempty from ⟨_,vr⟩)
  omega

omit [Fintype W] [DecidableEq W] in
theorem critical_count {B C : Finset W} {e : W → ℕ} {d : ℕ}
    (cb : C ⊆ B) (tot : (∑ t ∈ B, e t)+1 ≤ B.card) (size : d*d ≤ B.card+d)
    (cost : ∀ t ∈ C, B.card+1 ≤ e t*d+d) : C.card ≤ d := by
  by_contra! no
  have u : (d+1)*(B.card+1-d) ≤ (B.card-1)*d := by
    calc
      _ ≤ C.card*(B.card+1-d) := Nat.mul_le_mul_right _ no
      _ = ∑ _t ∈ C, (B.card+1-d) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ t ∈ C, e t*d := sum_le_sum (fun t h => by have := cost _ h; omega)
      _ ≤ ∑ t ∈ B, e t*d := sum_le_sum_of_subset cb
      _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,one_mul,Nat.mul_sub,Nat.mul_add,mul_one,Nat.sub_mul,one_mul,
    Nat.mul_comm B.card] at u
  have h := Nat.mul_le_mul_left d (show 1 ≤ B.card by omega)
  rw [mul_one] at h
  have z := Nat.mul_le_mul_left d (show 1 ≤ d by omega)
  rw [mul_one] at z
  omega

end LKS.Reserve

/-!
# Loebl–Komlós–Sós, four spare vertices

Research by @rafajero. No diameter constraint. The near-spanning
results in the imported files use no open reduction hypotheses.
-/
open SimpleGraph Finset
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Growing LKS.Patch LKS.Reserve
namespace LKS.Five
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

omit [DecidableEq W] in
/-- Charge q on one set and a further r on an arbitrary second set. -/
lemma charge {B J C : Finset W} {e : W → ℕ} (jb : J ⊆ B) (cb : C ⊆ B)
    {q r : ℕ} (lo : ∀ t ∈ J, q ≤ e t) (hi : ∀ t ∈ C, q+r ≤ e t) :
    J.card*q+C.card*r ≤ ∑ t ∈ B, e t := by
  classical
  have h : (∑ t ∈ B, ((if t ∈ J then q else 0)+(if t ∈ C then r else 0))) ≤ ∑ t ∈ B, e t := by
    apply sum_le_sum
    intro t _
    split_ifs with tj tc tc
    · exact hi _ tc
    · simpa using lo _ tj
    · have := hi _ tc
      omega
    simp
  have jj : B.filter (fun t => t ∈ J) = J := by
    ext t
    exact mem_filter.trans ⟨fun a => a.2,fun a => ⟨jb a,a⟩⟩
  have cc : B.filter (fun t => t ∈ C) = C := by
    ext t
    exact mem_filter.trans ⟨fun a => a.2,fun a => ⟨cb a,a⟩⟩
  rw [sum_add_distrib,← sum_filter,← sum_filter,jj,cc,sum_const_nat (m := q) (fun _ _ => rfl),
    sum_const_nat (m := r) (fun _ _ => rfl)] at h
  exact h

omit [DecidableEq W] in
lemma bound {B J : Finset W} {e : W → ℕ} (jb : J ⊆ B)
    {q : ℕ} (lo : ∀ t ∈ J, q ≤ e t) : J.card*q ≤ ∑ t ∈ B, e t := by
  have h := charge jb jb lo (r := 0) (fun t ht => by simpa using lo t ht)
  simpa using h

omit [DecidableEq W] in
/-- All intermediate defects in the stated range are saturated at one
degree level. There is a vertex exactly at the threshold and every
potential intermediate defect contains it. -/
theorem middle {B J : Finset W} {e : W → ℕ} (jb : J ⊆ B)
    (tot : (∑ t ∈ B, e t)+1 ≤ B.card) (size : 12 ≤ B.card)
    (high : 5 ≤ J.card) (low : J.card+4 ≤ B.card)
    (cost : ∀ y ∈ J, B.card+1 ≤ e y*4+J.card) :
    let q := if B.card = 16 then 3 else 2
    (B.card+1 = q*4+J.card ∧ J = B.filter (fun t => q ≤ e t) ∧
    (B.filter fun t => B.card+1 ≤ e t*4+4).card ≤ 1 ∧
    (∃ y ∈ J, e y = q) ∧ 10 ≤ ∑ t ∈ B, e t) := by
  classical
  let q : ℕ := if B.card = 16 then 3 else 2
  have prod : J.card*(B.card+1-J.card) ≤ (B.card-1)*4 := by
    calc
      _ = ∑ _t ∈ J, (B.card+1-J.card) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ t ∈ J, e t*4 := sum_le_sum (fun t h => by have := cost t h; omega)
      _ ≤ ∑ t ∈ B, e t*4 := sum_le_sum_of_subset jb
      _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have b16 : B.card ≤ 16 := by
    have u := Nat.mul_le_mul_right (B.card-4-J.card) high
    rw [show B.card+1-J.card = B.card-4-J.card+5 by omega,Nat.mul_add] at prod
    omega
  have b2 := bound jb (q := 2) (e := e) (fun t ht => by have := cost t ht; omega)
  have b3 (s : J.card+8 < B.card+1) : J.card*3 ≤ ∑ t ∈ B, e t :=
    bound jb (fun t ht => by have := cost t ht; omega)
  have shape : B.card+1 = q*4+J.card ∧ J.card*q+2 > ∑ t ∈ B, e t ∧
      10 ≤ J.card*q ∧ 2 ≤ q := by
    unfold q
    split_ifs <;> omega
  obtain ⟨eq,thin,large,small⟩ := shape
  have ge : ∀ t ∈ J, q ≤ e t := fun t ht => by have := cost _ ht; omega
  let C := B.filter fun t => B.card+1 ≤ e t*4+4
  have cc : C.card ≤ 1 := by
    have h := charge jb (show C ⊆ B from filter_subset _ _) ge (r := 1)
      (fun t ht => by have := (mem_filter.mp ht).2; omega)
    omega
  have eqj : J = B.filter (fun t => q ≤ e t) := by
    apply eq_of_subset_of_card_le (fun t h => mem_filter.mpr ⟨jb h,ge t h⟩)
    have h := bound (show B.filter (fun t => q ≤ e t) ⊆ B from filter_subset _ _)
      (e := e) (q := q) (fun t h => (mem_filter.mp h).2)
    by_contra! bad
    have z := (Nat.mul_le_mul_right q (show J.card+1 ≤ _ from bad)).trans h
    rw [Nat.add_mul,one_mul] at z
    omega
  have hit : ∃ t ∈ J, e t = q := by
    by_contra! no
    have js : J ⊆ C := fun t h => mem_filter.mpr
      ⟨jb h,by have := no t h; have := ge t h; omega⟩
    have := card_le_card js
    omega
  exact ⟨eq,eqj,cc,hit,large.trans (bound jb ge)⟩


variable [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj]

theorem setup (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card) (big : 2 ≤ Aᶜ.card)
    {d : ℕ} (hs : Fintype.card V = Fintype.card W+d)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    (∀ t ∈ Aᶜ, T.neighborFinset t ⊆ A) ∧
    (∑ t ∈ Aᶜ, (T.degree t-1))+1 = A.card ∧
    ∃ (U : Finset V) (f : W → V) (v : V), Set.InjOn f ↑A ∧ A.image f = U ∧
      Uᶜ.card = Aᶜ.card+d ∧ (∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d) ∧
      ∀ u ∈ U, G.Adj u v := by
  let B := Aᶜ
  let e (t : W) := T.degree t-1
  change A.card ≤ B.card at small
  change 2 ≤ B.card at big
  have order : A.card+B.card = Fintype.card W := card_add_card_compl A
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have bi : T.IsBipartiteWith ↑B ↑A := by
    constructor
    · exact Set.disjoint_left.mpr (fun _ h1 h2 => mem_compl.mp h1 h2)
    intro x y h
    by_cases hx : x ∈ A
    · exact .inr ⟨hx,mem_compl.mpr ((part x y h).mp hx)⟩
    exact .inl ⟨mem_compl.mpr hx,(part y x h.symm).mpr hx⟩
  have sub : ∀ w ∈ B, T.neighborFinset w ⊆ A :=
    fun _ hw => isBipartiteWith_neighborFinset_subset bi hw
  have sum : (∑ y ∈ B, T.degree y) + 1 = A.card + B.card := by
    rw [isBipartiteWith_sum_degrees_eq_card_edges bi,ht.card_edgeFinset,order]
  have one (y : W) (_ : y ∈ B) : 1 ≤ T.degree y := by
    obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial y
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨u,(T.mem_neighborFinset _ _).mpr hu⟩
  have tot : ∑ y ∈ B, e y = A.card-1 := by
    unfold e
    rw [sum_tsub_distrib B one,sum_const_nat (m := 1) (fun _ _ => rfl),mul_one]
    omega
  let H := univ.filter fun x => Fintype.card W ≤ G.degree x + 1
  have hi : ∀ x ∈ H, Fintype.card W - 1 ≤ G.degree x := by
    intro x hx
    have h : Fintype.card W ≤ G.degree x + 1 := (mem_filter.mp hx).2
    omega
  obtain ⟨v,hv⟩ := common_pivot H A.card _ (by omega) med hi (by omega)
  obtain ⟨U,haveK,cU⟩ := exists_subset_card_eq hv
  have cV : Uᶜ.card = B.card + d := by have := card_add_card_compl U; omega
  let D (u : V) := Uᶜ \ G.neighborFinset u
  have cap (u : V) (hu : u ∈ U) : (D u).card ≤ d := by
    have h : Fintype.card W ≤ G.degree u + 1 :=
      (mem_filter.mp (mem_filter.mp (haveK hu)).1).2
    have bo := outside_bound (G := G) U u hu B.card (by omega)
    unfold D
    omega
  have common (u : V) (hu : u ∈ U) : G.Adj u v := (mem_filter.mp (haveK hu)).2
  have nv : v ∉ U := fun h => (common v h).ne rfl
  have positive : 1 ≤ A.card := by
    obtain ⟨t,h⟩ := card_pos.mp (show 0 < B.card by omega)
    have h1 := one _ h
    have h2 := card_le_card (sub _ h)
    rw [card_neighborFinset_eq_degree] at h2
    omega
  obtain ⟨g,gi,gu,_⟩ := place_block (A := A) (C := A) (U := U) (L := U)
    v (Subset.refl _) (Subset.refl _) cU cU.ge
  exact ⟨sub,show (∑ y ∈ B, e y)+1 = A.card by omega,U,g,v,gi,gu,cV,cap,common⟩

/-- Record the cost per list without discarding the actual witnesses. -/
theorem obstruction {A : Finset W} (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (fail : ¬ Nonempty (T.Copy G)) (sub : ∀ t ∈ Aᶜ, T.neighborFinset t ⊆ A)
    {d : ℕ} {U : Finset V} {v : V} (cv : Uᶜ.card = Aᶜ.card+d)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d)
    (common : ∀ u ∈ U, G.Adj u v) {f : W → V} (fi : Set.InjOn f ↑A) (fu : A.image f = U) :
    ∃ J ⊆ Aᶜ, ∃ R : Finset V, 2 ≤ J.card ∧ R.card < J.card ∧
      (∀ t ∈ J, options T G U f t ⊆ R) ∧
      (∀ t ∈ J, Aᶜ.card+1 ≤ (T.degree t-1)*d+J.card) ∧
      (∀ t ∈ J, 1 ≤ T.degree t-1) := by
  obtain ⟨J,sj,R,low,le⟩ := deficit part fail fi fu
  have mem (a) (ha : a ∈ A) : f a ∈ U := fu ▸ mem_image_of_mem f ha
  obtain ⟨t,h⟩ := card_pos.mp (show 0 < J.card by omega)
  have vr : v ∈ R := le t h (opt_iff.mpr ⟨fun h => (common v h).ne rfl,
    fun a ha => common _ (mem a (sub t (sj h) ha))⟩)
  have := card_pos.mpr (show R.Nonempty from ⟨_,vr⟩)
  have cost (y) (hy : y ∈ J) : Aᶜ.card+1 ≤ (T.degree y-1)*d+J.card := by
    have h1 := opt_bound (T := T) (G := G) (U := U) (f := f) (w := y) (d := d)
      (fun a ha => cap _ (mem a (sub y (sj hy) ha)))
    have h2 := card_le_card (le y hy)
    rw [Nat.sub_mul,one_mul]
    omega
  refine ⟨J,sj,R,by omega,low,le,cost,?_⟩
  intro a ha
  by_contra! bad
  have c := cost _ ha
  rw [show T.degree a-1 = 0 by omega,zero_mul] at c
  have := card_le_card sj
  omega

/-- Solve the four-spare incidence problem once the side of size b has
been chosen. In the balanced case put any branching on the free side. -/
theorem side (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card) (size : 12 ≤ Aᶜ.card)
    (orient : A.card = Aᶜ.card → (∀ y ∈ Aᶜ, T.degree y ≤ 2) → ∀ t ∈ A, T.degree t ≤ 2)
    (hs : Fintype.card V = Fintype.card W+4)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨sub,tot,U,f,v,fi,fu,cv,cap,common⟩ := setup ht part small (by omega) hs med
  let B := Aᶜ
  let e (t : W) := T.degree t-1
  let M := B.filter fun t => 1 ≤ e t
  let E := B.filter fun t => T.degree t = 2
  let C := B.filter fun t => B.card+1 ≤ e t*4+4
  change 12 ≤ B.card at size
  change (∑ t ∈ B, e t)+1 = A.card at tot
  change Uᶜ.card = B.card+4 at cv
  change A.card ≤ B.card at small
  have mb : M ⊆ B := filter_subset _ _
  have cb : C ⊆ B := filter_subset _ _
  have em : E ⊆ M := by
    intro t h
    obtain ⟨tb,eq⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨tb,by unfold e; omega⟩
  have me : ∀ t ∈ M, 1 ≤ e t := fun _ h => (mem_filter.mp h).2
  have mc := bound mb me
  have high : ∀ t ∈ C, 3 ≤ e t :=
    fun t h => by have := (mem_filter.mp h).2; omega
  have hsmall (J : Finset W) (jb : J ⊆ B) (c : ∀ t ∈ J, B.card+1 ≤ e t*4+J.card)
      (s : J.card ≤ 4) : J ⊆ C :=
    fun t h => mem_filter.mpr ⟨jb h,by have := c _ h; omega⟩
  have tg : (∑ t ∈ B, e t)+1 ≤ B.card := tot.trans_le small
  have obstruction' (g : W → V) (gi : Set.InjOn g ↑A) (gu : A.image g = U) :
      ∃ J ⊆ M, ∃ R : Finset V, 2 ≤ J.card ∧ R.card < J.card ∧
        (∀ t ∈ J, options T G U g t ⊆ R) ∧ (∀ t ∈ J, B.card+1 ≤ e t*4+J.card) := by
    obtain ⟨J,jb,R,tj,low,le,c,p⟩ := obstruction part fail sub cv cap common gi gu
    exact ⟨J,fun t h => mem_filter.mpr ⟨jb h,p t h⟩,R,tj,low,le,c⟩
  by_cases many : B.card ≤ M.card+3
  · have exceptional : M.card+(M \ E).card ≤ ∑ t ∈ B, e t := by
      have z := charge mb (show M \ E ⊆ B from sdiff_subset.trans mb) me (r := 1) (by
        intro t h
        obtain ⟨tm,no⟩ := mem_sdiff.mp h
        have ne : T.degree t ≠ 2 := fun eq => no (mem_filter.mpr ⟨mb tm,eq⟩)
        have u := me t tm
        unfold e at *
        omega)
      simpa using z
    have ec := card_sdiff_add_card_eq_card em
    have orient' (eq : B.card = M.card+1) :
        A.card = B.card ∧ E = M ∧ ∀ t ∈ A, T.degree t ≤ 2 := by
      have eq' : E = M := eq_of_subset_of_card_le em (by omega)
      refine ⟨by omega,eq',orient (by change A.card = B.card; omega) ?_⟩
      intro t h
      by_contra! no
      have mt : t ∈ M := mem_filter.mpr ⟨h,by unfold e; omega⟩
      exact no.not_ge (mem_filter.mp (show t ∈ E from eq'.symm ▸ mt)).2.le
    obtain ⟨g,gi,gu,ok⟩ := protect ht small (by omega : 10 ≤ B.card) (show M.card < B.card by omega) em
      (by omega) (by omega) (fun t h => sub _ (mb (em h))) (fun _ h => (mem_filter.mp h).2)
      orient' fi fu cv cap common
    obtain ⟨J,jm,R,tj,low,le,c⟩ := obstruction' g gi gu
    have hj := ok J jm R low le
    have je : J ⊆ M \ E := by
      intro t h
      refine mem_sdiff.mpr ⟨jm h,?_⟩
      intro te
      have tw := (mem_filter.mp te).2
      have z := c _ h
      unfold e at z
      omega
    have := card_le_card je
    have jc := hsmall J (jm.trans mb) c (by omega)
    have := card_le_card jc
    have := charge mb cb me (r := 2) high
    omega
  by_cases expensive : 2 ≤ C.card
  · have cc := critical_count cb tg (d := 4) (by omega) (fun _ h => (mem_filter.mp h).2)
    obtain ⟨g,gi,gu,ok⟩ := reserve ht small tot sub (four size) cb cc
      (fun t h => by have p := high _ h; exact le_trans (by decide : 1 ≤ 3) p)
      (fun _ h => (mem_filter.mp h).2) fi fu v cv cap common (card_pos.mp (by omega))
    obtain ⟨J,jm,R,tj,low,le,c⟩ := obstruction' g gi gu
    have jb := jm.trans mb
    have := card_le_card jm
    by_cases s : J.card ≤ 4
    · exact low.not_ge (ok J (hsmall J jb c s) R le)
    obtain ⟨_,_,cc',_⟩ := middle jb tg size (by omega) (by omega) c
    change C.card ≤ 1 at cc'
    omega
  let q : ℕ := if B.card = 16 then 3 else 2
  have structure' (J : Finset W) (jm : J ⊆ M) (tj : 2 ≤ J.card)
      (c : ∀ t ∈ J, B.card+1 ≤ e t*4+J.card) :
      B.card+1 = q*4+J.card ∧ J = B.filter (fun t => q ≤ e t) ∧
      (∃ y ∈ J, e y = q) ∧ 10 ≤ ∑ t ∈ B, e t := by
    have := card_le_card jm
    have big : 5 ≤ J.card := by
      by_contra! no
      have := card_le_card (hsmall J (jm.trans mb) c (by omega))
      omega
    obtain ⟨eq,j,_,hit,big⟩ := middle (jm.trans mb) tg size big (by omega) c
    exact ⟨eq,j,hit,big⟩
  obtain ⟨I,im,_,ti,_,_,ci⟩ := obstruction' f fi fu
  obtain ⟨eq,eqI,⟨y,iy,ey⟩,large⟩ := structure' I im ti ci
  let D (u : V) := Uᶜ \ G.neighborFinset u
  have save : (A.biUnion (fun t => D (f t))).card < A.card*4 := by
    have s : (A.biUnion (fun t => D (f t))) ⊆ Uᶜ := by
      intro w hw
      obtain ⟨t,_,h⟩ := mem_biUnion.mp hw
      exact (mem_sdiff.mp h).1
    have := card_le_card s
    have b : B.card = 12 ∨ B.card = 13 ∨ B.card = 16 := by
      have u := bound (im.trans mb) (q := q) (e := e) (fun t h =>
        by rw [eqI] at h; exact (mem_filter.mp h).2)
      unfold q at eq u
      split_ifs at eq u <;> omega
    omega
  have sy := sub y (mb (im iy))
  have ny : 1 < (T.neighborFinset y).card := by
    rw [card_neighborFinset_eq_degree]
    have h := me y (im iy)
    unfold e at h
    omega
  obtain ⟨g,gi,gu,hg⟩ := align sy ny f fi D 4 (fun a ha =>
    cap _ (fu ▸ mem_image_of_mem f ha)) save
  rw [fu] at gu
  obtain ⟨J,jm,R,tj,low,le,c⟩ := obstruction' g gi gu
  obtain ⟨eq',eqJ,_⟩ := structure' J jm tj c
  have jy : y ∈ J := (eqI.trans eqJ.symm) ▸ iy
  have h := card_le_card (le y jy)
  have cn := opt_count T G U g y
  unfold D at hg
  rw [card_neighborFinset_eq_degree] at hg
  unfold e at ey
  omega

/-- Swap the roles of the sides in a balanced tree if necessary. -/
theorem four_spare (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card) (size : 12 ≤ Aᶜ.card)
    (hs : Fintype.card V = Fintype.card W+4)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_cases o : A.card = Aᶜ.card → (∀ y ∈ Aᶜ, T.degree y ≤ 2) → ∀ t ∈ A, T.degree t ≤ 2
  · exact side ht part small size o hs med
  push Not at o
  obtain ⟨eq,h,_⟩ := o
  apply side ht (A := Aᶜ) _ _ _ _ hs med
  · intro x y xy
    simp only [mem_compl,part x y xy]
  · rw [compl_compl,eq]
  · rw [compl_compl,eq]; exact size
  exact fun _ _ => h

/-- Original target up to n = k+5, with at least 23 tree vertices in
the new case. The stronger bipartition bound is in four_spare. -/
theorem up_to_five (n k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k+5)
    (new : n = k+5 → 22 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  by_cases earlier : n ≤ k+4
  · exact up_to_four n k hn earlier G med T ht
  obtain ⟨A,sm,part⟩ := small_side ht
  apply four_spare ht part sm
  · have h := card_add_card_compl A
    rw [Fintype.card_fin] at h
    omega
  · simp only [Fintype.card_fin]
    omega
  · simpa only [Fintype.card_fin,Nat.succ_le_succ_iff] using med

end LKS.Five

/-!
# Reusable conditions on only the degree sequence, and a quadratic range

Research by @rafajero. All uses of the median condition are on the original
graph. The tests below refer to the larger class of the tree.
-/
open SimpleGraph Finset
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Growing LKS.Patch LKS.Reserve LKS.Five
namespace LKS.Bands
variable {W V : Type*} [DecidableEq W] [DecidableEq V]
variable [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- If all possible Hall defects have size at most m, the numerical
reservation condition for m suffices. No restriction on the tree diameter. -/
theorem short (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card) (size : 2 ≤ Aᶜ.card)
    {d m : ℕ} (lim : m ≤ d) (less : d ≤ Aᶜ.card)
    (room : Room Aᶜ.card d m)
    (ban : ∀ J ⊆ Aᶜ, 2 ≤ J.card →
      (∀ t ∈ J, Aᶜ.card+1 ≤ (T.degree t-1)*d+J.card) → J.card ≤ m)
    (hs : Fintype.card V = Fintype.card W+d)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨sub,tot,U,f,v,fi,fu,cv,cap,common⟩ := setup ht part small size hs med
  let C := Aᶜ.filter fun t => Aᶜ.card+1 ≤ (T.degree t-1)*d+m
  have cb : C ⊆ Aᶜ := filter_subset _ _
  have pos (t) (h : t ∈ C) : 1 ≤ T.degree t-1 := by
    have u := (mem_filter.mp h).2
    by_contra! z
    rw [show T.degree t-1 = 0 by omega,zero_mul] at u
    omega
  have heavy (t) (h : t ∈ C) : Aᶜ.card+1 ≤ (T.degree t-1)*d+d :=
    (mem_filter.mp h).2.trans (Nat.add_le_add_left lim _)
  have bad (g : W → V) (gi : Set.InjOn g ↑A) (gu : A.image g = U) :
      ∃ J ⊆ C, ∃ R : Finset V, 2 ≤ J.card ∧ R.card < J.card ∧ ∀ t ∈ J, options T G U g t ⊆ R := by
    obtain ⟨J,jb,R,tj,low,le,c,_⟩ := obstruction part fail sub cv cap common gi gu
    have l := ban J jb tj c
    exact ⟨J,fun t h => mem_filter.mpr ⟨jb h,(c t h).trans (Nat.add_le_add_left l _)⟩,R,tj,low,le⟩
  obtain ⟨I,ic,_,ti,_⟩ := bad f fi fu
  have two := ti.trans (card_le_card ic)
  have cc : C.card ≤ m := by
    by_contra! no
    have h := ban C cb two (fun t ht => (mem_filter.mp ht).2.trans (Nat.add_le_add_left no.le _))
    omega
  obtain ⟨g,gi,gu,ok⟩ := reserve ht small tot sub room cb cc pos heavy fi fu v cv cap common
    (card_pos.mp (by omega))
  obtain ⟨J,jc,R,_,lo,le⟩ := bad g gi gu
  exact lo.not_ge (ok J jc R le)

/-- Align a compulsory vertex at equality. This works for any d. -/
theorem save_one (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card) (size : 2 ≤ Aᶜ.card)
    {d : ℕ} (space : Aᶜ.card+d ≤ A.card*d)
    {y : W} (hy : y ∈ Aᶜ) (dy : 1 < T.degree y)
    (forced : ∀ J ⊆ Aᶜ, 2 ≤ J.card →
      (∀ t ∈ J, Aᶜ.card+1 ≤ (T.degree t-1)*d+J.card) →
      y ∈ J ∧ (T.degree y-1)*d+J.card ≤ Aᶜ.card+1)
    (hs : Fintype.card V = Fintype.card W+d)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨sub,_,U,f,v,fi,fu,cv,cap,common⟩ := setup ht part small size hs med
  let D (u : V) := Uᶜ \ G.neighborFinset u
  have sv : (A.biUnion fun x => D (f x)).card < A.card*d := by
    have nv : v ∉ U := fun h => (common v h).ne rfl
    have s : (A.biUnion fun x => D (f x)) ⊆ Uᶜ.erase v := by
      intro t h
      obtain ⟨x,hx,h⟩ := mem_biUnion.mp h
      obtain ⟨ho,no⟩ := mem_sdiff.mp h
      have adj := common _ (fu ▸ mem_image_of_mem f hx)
      exact mem_erase.mpr ⟨fun e => no ((G.mem_neighborFinset _ _).mpr (e.symm ▸ adj)),ho⟩
    have := card_le_card s
    have := card_erase_add_one (mem_compl.mpr nv)
    omega
  obtain ⟨g,gi,gu,s⟩ := align (sub _ hy) (by rwa [card_neighborFinset_eq_degree]) f fi D d
    (fun x h => cap _ (fu ▸ mem_image_of_mem f h)) sv
  rw [fu] at gu
  obtain ⟨J,jb,R,tj,lo,le,c,_⟩ := obstruction part fail sub cv cap common gi gu
  obtain ⟨jy,ey⟩ := forced J jb tj c
  have h := card_le_card (le _ jy)
  have := opt_count T G U g y
  unfold D at s
  rw [card_neighborFinset_eq_degree] at s
  rw [Nat.sub_mul,one_mul] at ey
  omega

/-- One adjacent pair suffices for a free side with exactly two leaves
and sufficiently many subdivisions. -/
theorem pair (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card) (size : 2 ≤ Aᶜ.card)
    (wide : Aᶜ.card+4 ≤ 2*A.card)
    (count : (Aᶜ.filter fun t => 1 ≤ T.degree t-1).card+2 = Aᶜ.card)
    (many : A.card < 2*(Aᶜ.filter fun t => T.degree t = 2).card)
    (hs : Fintype.card V = Fintype.card W+4)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨sub,tot,U,f,v,fi,fu,cv,cap,common⟩ := setup ht part small size hs med
  let M := Aᶜ.filter fun t => 1 ≤ T.degree t-1
  let E := Aᶜ.filter fun t => T.degree t = 2
  have eb : E ⊆ Aᶜ := filter_subset _ _
  have deg (t) (h : t ∈ E) : T.degree t = 2 := (mem_filter.mp h).2
  change M.card+2 = Aᶜ.card at count
  change A.card < 2*E.card at many
  obtain ⟨g,gi,gu,_,y,ey,z,ez,yz,_,strong⟩ :=
    install (G := G) ht (empty_subset A) fi fu (by rw [sdiff_empty]; omega)
      (by omega) cap common (by rw [sdiff_empty]; exact many : (A \ ∅).card < 2*E.card)
      (by rw [sdiff_empty]; exact fun t h => sub _ (eb h)) deg
  obtain ⟨J,jb,R,tj,lo,le,c,p⟩ := obstruction part fail sub cv cap common gi gu
  have jm : J ⊆ M := fun t h => mem_filter.mpr ⟨jb h,p t h⟩
  have em : E ⊆ M := fun t h => mem_filter.mpr ⟨eb h,by rw [deg _ h]⟩
  have pm : ({y,z} : Finset W) ⊆ M := insert_subset_iff.mpr
    ⟨em ey,singleton_subset_iff.mpr (em ez)⟩
  have j := card_le_card jm
  obtain ⟨one,two⟩ := LKS.Patch.forced cv yz strong (by omega) lo le
  have := card_le_card (sdiff_subset_sdiff pm (Subset.refl J))
  have := card_sdiff_add_card_eq_card jm
  have := two (by omega)
  have ge (t) (h : t ∈ J) : 1+1 ≤ T.degree t-1 := by have := c t h; omega
  have z := charge (show M ⊆ Aᶜ from filter_subset _ _) jb
    (e := fun t => T.degree t-1) (q := 1) (r := 1) (fun _ h => (mem_filter.mp h).2) ge
  omega

/-- A quadratic lower bound on b suffices, unless both the classes
are close and nearly all vertices of the larger class have degree two. -/
theorem quadratic_side (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card)
    {d : ℕ} (pos : 1 ≤ d) (big : d*d < Aᶜ.card)
    (exception : A.card+d ≤ Aᶜ.card+1 ∨
      (Aᶜ.filter fun t => T.degree t = 2).card+2*d < Aᶜ.card+3 ∨
      d ≤ (Aᶜ.filter fun t => T.degree t = 1).card)
    (hs : Fintype.card V = Fintype.card W+d)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  have h := Nat.mul_le_mul_left d pos
  rw [mul_one] at h
  have size : 2 ≤ Aᶜ.card := by omega
  obtain ⟨_,tot,_⟩ := setup ht part small size hs med
  let B := Aᶜ
  let E := B.filter fun t => T.degree t = 2
  let e (t : W) := T.degree t-1
  change (∑ y ∈ B, e y)+1 = A.card at tot
  apply short ht part small size (le_refl d) (by omega) (quadratic pos big.le) _ hs med
  intro J jb _ cost
  change ∀ t ∈ J, B.card+1 ≤ e t*d+J.card at cost
  change J ⊆ B at jb
  change A.card ≤ B.card at small
  change d*d < B.card at big
  let F := B.filter fun t => T.degree t = 1
  change A.card+d ≤ B.card+1 ∨ E.card+2*d < B.card+3 ∨ d ≤ F.card at exception
  have le := card_le_card jb
  have all (t) (jt : t ∈ J) : 1 ≤ e t := by
    have z := cost _ jt
    by_contra! no
    rw [show e t = 0 by omega,zero_mul] at z
    omega
  have more (t) (jt : t ∈ J \ E) : 1+1 ≤ e t := by
    obtain ⟨j,ne⟩ := mem_sdiff.mp jt
    have u := all _ j
    have n : T.degree t ≠ 2 := fun eq => ne (mem_filter.mpr ⟨jb j,eq⟩)
    unfold e at *
    omega
  have mass := charge jb (sdiff_subset.trans jb) all more
  have e' := card_le_card_sdiff_add_card (s := J) (t := E)
  have dis : Disjoint J F := Finset.disjoint_left.mpr (fun t jt ft => by
    have p := all _ jt
    have q := (mem_filter.mp ft).2
    unfold e at p
    omega)
  have leaves := card_le_card (union_subset jb (show F ⊆ B from filter_subset _ _))
  rw [card_union_of_disjoint dis] at leaves
  have middle : J.card+d ≤ B.card := by omega
  by_contra! many
  have prod : J.card*(B.card+1-J.card) ≤ (B.card-1)*d := by
    calc
      _ = ∑ _t ∈ J, (B.card+1-J.card) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ t ∈ J, e t*d := sum_le_sum (fun t z => by have := cost t z; omega)
      _ ≤ ∑ t ∈ B, e t*d := sum_le_sum_of_subset jb
      _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have z := Nat.mul_le_mul_right (B.card-d-J.card) (show d+1 ≤ J.card from many)
  rw [show B.card+1-J.card = (B.card-d-J.card)+(d+1) by omega,Nat.mul_add,
    Nat.mul_add J.card d,mul_one,Nat.mul_comm J.card d,Nat.sub_mul,one_mul,Nat.mul_comm B.card d] at prod
  rw [Nat.add_mul,one_mul,Nat.mul_sub,Nat.mul_sub] at z
  have u := Nat.mul_le_mul_left d (show 1 ≤ B.card by omega)
  rw [mul_one] at u
  omega

end LKS.Bands

/-!
# Two list improvements on the same placement

Research by @rafajero. Preserve an already secured neighbourhood and
gain at least one additional option on another. The two lists may meet.
-/
open SimpleGraph Finset
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Growing LKS.Patch LKS.Four LKS.Five
namespace LKS.Twin
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

/-- Fit three rows whose union loses at most ten columns. -/
lemma fit {A S : Finset W} {U X : Finset V} (D : V → Finset V)
    (v : V) (ss : S ⊆ A) (sz : S.card = 3) (eq : U.card = A.card)
    (large : 2*U.card > X.card) (wide : 4 ≤ X.card)
    (cap : ∀ u ∈ U, (D u).card ≤ 4) (sub : ∀ u ∈ U, D u ⊆ X) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      (S.biUnion fun t => D (g t)).card ≤ 10 := by
  have aug : ∀ u : V, ∃ F : Finset V, u ∈ U → D u ⊆ F ∧ F ⊆ X ∧ F.card = 4 := by
    intro u
    by_cases h : u ∈ U
    · obtain ⟨F,a,b,c⟩ := exists_subsuperset_card_eq (sub u h) (cap u h) (by omega)
      exact ⟨F,fun _ => ⟨a,b,c⟩⟩
    exact ⟨∅,fun hu => (h hu).elim⟩
  choose F cov using aug
  have many : ∃ w ∈ X, 2 < (U.filter fun u => w ∈ F u).card := by
    by_contra! bad
    have e : U.card * 4 ≤ X.card * 2 := by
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
  obtain ⟨g,gi,gu,gw⟩ := place_block v ss (filter_subset (fun u => w ∈ F u) U) eq (by omega)
  have b : (S.biUnion fun t => (F (g t)).erase w).card ≤ S.card*3 := by
    apply card_biUnion_le_card_mul
    intro t ht
    obtain ⟨tu,tw⟩ := mem_filter.mp (gw _ ht)
    rw [card_erase_of_mem tw,(cov _ tu).2.2]
  have s : (S.biUnion fun t => D (g t)) ⊆ insert w (S.biUnion fun t => (F (g t)).erase w) := by
    intro x hx
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp hx
    by_cases e : x = w
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨t,ht,mem_erase.mpr
      ⟨e,(cov _ (mem_filter.mp (gw t ht)).1).1 xt⟩⟩)
  refine ⟨g,gi,gu,?_⟩
  rw [sz] at b
  exact (card_le_card s).trans ((card_insert_le _ _).trans (Nat.add_le_add_right b 1))

/-- An independent saving from the rows outside K. -/
lemma preserve {A K S : Finset W} {U X : Finset V} (D : V → Finset V)
    (d : ℕ) (ks : K ⊆ A) (ss : S ⊆ A) (two : 1 < (S \ K).card)
    {f : W → V} (fi : Set.InjOn f ↑A) (fu : A.image f = U)
    (cap : ∀ u ∈ U, (D u).card ≤ d) (sub : ∀ u ∈ U, D u ⊆ X)
    (space : X.card < (A.card-K.card)*d) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧ (∀ t ∈ K, g t = f t) ∧
      (S.biUnion fun t => D (g t)).card < S.card*d := by
  have ms : S \ K ⊆ A \ K := sdiff_subset_sdiff ss (Subset.refl _)
  have good (t) (h : t ∈ A \ K) : f t ∈ U :=
    fu ▸ mem_image_of_mem f (mem_sdiff.mp h).1
  have save : ((A \ K).biUnion fun t => D (f t)).card < (A \ K).card*d := by
    rw [card_sdiff_of_subset ks]
    apply lt_of_le_of_lt _ space
    apply card_le_card
    intro x hx
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp hx
    exact sub _ (good _ ht) xt
  obtain ⟨h,hi,hu,sh⟩ := align ms two f (fi.mono (fun _ h => (mem_sdiff.mp h).1))
    D d (fun _ ht => cap _ (good _ ht)) save
  obtain ⟨g,gi,gu,gk,gh⟩ := patch ks fi fu hi hu
  have bound (t) (ht : t ∈ S) : (D (g t)).card ≤ d :=
    cap _ (gu ▸ mem_image_of_mem g (ss ht))
  have smaller : ((S \ K).biUnion fun t => D (g t)).card < (S \ K).card*d := by
    have eq : ((S \ K).biUnion fun t => D (g t)) = (S \ K).biUnion fun t => D (h t) := by
      ext x
      simp only [mem_biUnion]
      exact exists_congr (fun t => and_congr_right (fun ht => by rw [gh t (ms ht)]))
    rw [eq]
    exact sh
  obtain ⟨x,hx,z,hz,xz,p⟩ := saving_pair (S \ K) (fun t => D (g t)) d two
    (fun _ h => bound _ (mem_sdiff.mp h).1) smaller
  exact ⟨g,gi,gu,gk,saving_union S (fun t => D (g t)) d bound
    (mem_sdiff.mp hx).1 (mem_sdiff.mp hz).1 xz p⟩

variable [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj]

/-- One list has either a second pivot or a two-unit saving at degree
three. A second list saves one more position on the remaining rows. -/
theorem double (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card) (size : 5 ≤ Aᶜ.card)
    {y z : W} (hy : y ∈ Aᶜ) (hz : z ∈ Aᶜ)
    (outside : 1 < (T.neighborFinset z \ T.neighborFinset y).card)
    (space : Aᶜ.card+4 ≤ (A.card-T.degree y)*4) {p : ℕ}
    (first : (1 < T.degree y ∧ 2*T.degree y ≤ A.card+1 ∧ p ≤ 2) ∨
      (T.degree y = 3 ∧ Aᶜ.card+3 < 2*A.card ∧ p+6 ≤ Aᶜ.card))
    (ban : ∀ J ⊆ Aᶜ, 2 ≤ J.card →
      (∀ t ∈ J, Aᶜ.card+1 ≤ (T.degree t-1)*4+J.card) →
      (y ∈ J ∧ J.card ≤ p) ∨ (z ∈ J ∧ (T.degree z-1)*4+J.card ≤ Aᶜ.card+1))
    (hs : Fintype.card V = Fintype.card W+4)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_contra fail
  obtain ⟨sub,_,U,f,fi,inj,fu,cv,cap,common⟩ := setup ht part small (by omega) hs med
  let D (u : V) := Uᶜ \ G.neighborFinset u
  let X := Uᶜ.erase fi
  have eq : U.card = A.card := fu ▸ card_image_of_injOn inj
  have nv : fi ∉ U := fun h => (common fi h).ne rfl
  have cx : X.card+1 = Aᶜ.card+4 := (card_erase_add_one (mem_compl.mpr nv)).trans cv
  have sx (u) (hu : u ∈ U) : D u ⊆ X := by
    intro w hw
    obtain ⟨ho,no⟩ := mem_sdiff.mp hw
    exact mem_erase.mpr ⟨fun e => no ((G.mem_neighborFinset _ _).mpr (e.symm ▸ common _ hu)),ho⟩
  have enough : ∃ h : W → V, Set.InjOn h ↑A ∧ A.image h = U ∧
      p ≤ (options T G U h y).card := by
    rcases first with ⟨dy,lo,cp⟩|⟨dy,lo,cp⟩
    · obtain ⟨h,hi,hu,q⟩ := second_pivot (G := G) A _ (sub y hy)
        (by rwa [card_neighborFinset_eq_degree]) (by rwa [card_neighborFinset_eq_degree])
        U eq fi nv Aᶜ.card 4 (by omega) size cv cap common
      have := opt_count T G U h y
      exact ⟨h,hi,hu,by omega⟩
    obtain ⟨h,hi,hu,q⟩ := fit D fi (sub y hy) (by rwa [card_neighborFinset_eq_degree])
      eq (by omega : 2*U.card > X.card) (by omega) cap sx
    have := opt_count T G U h y
    unfold D at q
    exact ⟨h,hi,hu,by omega⟩
  obtain ⟨h,hi,hu,q⟩ := enough
  obtain ⟨g,gi,gu,gk,sh⟩ := preserve D 4 (sub y hy) (sub z hz) outside hi hu cap sx
    (by rw [card_neighborFinset_eq_degree]; omega)
  have keep : options T G U g y = options T G U h y := by
    ext w
    rw [opt_iff,opt_iff]
    refine and_congr_right (fun _ => ⟨fun a x hx => ?_,fun a x hx => ?_⟩)
    · rw [← gk x hx]
      exact a x hx
    rw [gk x hx]
    exact a x hx
  obtain ⟨J,jb,R,tj,lo,le,c,_⟩ := obstruction part fail sub cv cap common gi gu
  rcases ban J jb tj c with ⟨yj,jp⟩|⟨zj,jp⟩
  · have := card_le_card (le y yj)
    rw [keep] at this
    omega
  have := card_le_card (le z zj)
  have := opt_count T G U g z
  unfold D at sh
  rw [card_neighborFinset_eq_degree] at sh
  omega

end LKS.Twin

/-!
# The two remaining class sizes ten and eleven

Research by @rafajero. Strengthen the general four-spare bound.
-/
open SimpleGraph Finset
open OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1.Cut
open LKS.Four LKS.Growing LKS.Patch LKS.Reserve
open LKS.Five LKS.Bands LKS.Twin
namespace LKS.Ten
variable {W V : Type*} [DecidableEq W] [DecidableEq V]
variable [Fintype W] [Fintype V] {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj]

theorem side (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card) (size : 10 ≤ Aᶜ.card)
    (orient : A.card = Aᶜ.card → (∀ y ∈ Aᶜ, T.degree y ≤ 2) → ∀ t ∈ A, T.degree t ≤ 2)
    (hs : Fintype.card V = Fintype.card W+4)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_cases big : 12 ≤ Aᶜ.card
  · exact Five.side ht part small big orient hs med
  by_contra fail
  obtain ⟨sub,tot,U,f,v,fi,fu,cv,cap,common⟩ := setup ht part small (by omega) hs med
  let B := Aᶜ
  let e (t : W) := T.degree t-1
  let M := B.filter fun t => 1 ≤ e t
  let E := B.filter fun t => T.degree t = 2
  let C := B.filter fun t => 2 ≤ e t
  let D := B.filter fun t => 3 ≤ e t
  change ¬12 ≤ B.card at big
  change 10 ≤ B.card at size
  change (∑ t ∈ B, e t)+1 = A.card at tot
  change Uᶜ.card = B.card+4 at cv
  change A.card ≤ B.card at small
  have mb : M ⊆ B := filter_subset _ _
  have cb : C ⊆ B := filter_subset _ _
  have em : E ⊆ M := by
    intro t h
    obtain ⟨tb,eq⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨tb,by unfold e; omega⟩
  have me : ∀ t ∈ M, 1 ≤ e t := fun _ h => (mem_filter.mp h).2
  have mc := bound mb me
  have tg : (∑ t ∈ B, e t)+1 ≤ B.card := tot.trans_le small
  have obstruction' (g : W → V) (gi : Set.InjOn g ↑A) (gu : A.image g = U) :
      ∃ J ⊆ M, ∃ R : Finset V, 2 ≤ J.card ∧ R.card < J.card ∧
        (∀ t ∈ J, options T G U g t ⊆ R) ∧ (∀ t ∈ J, B.card+1 ≤ e t*4+J.card) := by
    obtain ⟨J,jb,R,tj,low,le,c,p⟩ := obstruction part fail sub cv cap common gi gu
    exact ⟨J,fun t h => mem_filter.mpr ⟨jb h,p t h⟩,R,tj,low,le,c⟩
  by_cases many : B.card ≤ M.card+2
  · have exceptional : M.card+(M \ E).card ≤ ∑ t ∈ B, e t := by
      have z := charge mb (show M \ E ⊆ B from sdiff_subset.trans mb) me (r := 1) (by
        intro t h
        obtain ⟨tm,no⟩ := mem_sdiff.mp h
        have ne : T.degree t ≠ 2 := fun eq => no (mem_filter.mpr ⟨mb tm,eq⟩)
        have u := me t tm
        unfold e at *
        omega)
      simpa using z
    have ec := card_sdiff_add_card_eq_card em
    have orient' (eq : B.card = M.card+1) :
        A.card = B.card ∧ E = M ∧ ∀ t ∈ A, T.degree t ≤ 2 := by
      have eq' : E = M := eq_of_subset_of_card_le em (by omega)
      refine ⟨by omega,eq',orient (by change A.card = B.card; omega) ?_⟩
      intro t h
      by_contra! no
      have mt : t ∈ M := mem_filter.mpr ⟨h,by unfold e; omega⟩
      exact no.not_ge (mem_filter.mp (show t ∈ E from eq'.symm ▸ mt)).2.le
    obtain ⟨g,gi,gu,ok⟩ := protect ht small (by omega : 10 ≤ B.card) (show M.card < B.card by omega) em
      (by omega) (by omega) (fun t h => sub _ (mb (em h))) (fun _ h => (mem_filter.mp h).2)
      orient' fi fu cv cap common
    obtain ⟨J,jm,R,tj,low,le,c⟩ := obstruction' g gi gu
    have hj := ok J jm R low le
    have je : J ⊆ M \ E := by
      intro t h
      refine mem_sdiff.mpr ⟨jm h,?_⟩
      intro te
      have tw := (mem_filter.mp te).2
      have z := c _ h
      unfold e at z
      omega
    have := card_le_card je
    omega
  have loC : ∀ t ∈ C, 2 ≤ e t := fun t h => (mem_filter.mp h).2
  have db : D ⊆ B := filter_subset _ _
  have loD : ∀ t ∈ D, 3 ≤ e t := fun t h => (mem_filter.mp h).2
  have cost := charge cb db loC (r := 1) loD
  have cost' := charge mb cb me (r := 1) loC
  have cost'' := charge mb db me (r := 2) loD
  have criterion (J : Finset W) (jb : J ⊆ B) (c : ∀ t ∈ J, B.card+1 ≤ e t*4+J.card) :
      J ⊆ M ∧ (J.card+4 ≤ B.card → J ⊆ C) ∧ (J.card+8 ≤ B.card → J ⊆ D) := by
    have := card_le_card jb
    exact ⟨fun t h => mem_filter.mpr ⟨jb h,by have := c t h; omega⟩,
      fun _ t h => mem_filter.mpr ⟨jb h,by have := c t h; omega⟩,
      fun _ t h => mem_filter.mpr ⟨jb h,by have := c t h; omega⟩⟩
  by_cases tight : M.card+3 = B.card
  · have ec : M \ C ⊆ E := by
      intro t h
      obtain ⟨tm,no⟩ := mem_sdiff.mp h
      have u := me t tm
      have hi : ¬ 2 ≤ e t := fun a => no (mem_filter.mpr ⟨mb tm,a⟩)
      unfold e at *
      exact mem_filter.mpr ⟨mb tm,by omega⟩
    have := card_le_card ec
    have : M.card ≤ (M \ C).card + C.card := card_le_card_sdiff_add_card
    obtain ⟨y,ey⟩ := card_pos.mp (show 0 < E.card by omega)
    have dy := (mem_filter.mp ey).2
    refine fail (save_one ht part small (by omega : 2 ≤ B.card)
      (by omega : B.card+4 ≤ A.card*4) (mb (em ey)) (by omega) ?_ hs med)
    intro J jb tj c
    obtain ⟨jm,jc,jd⟩ := criterion J jb c
    have l := card_le_card jm
    have eq : J = M := by
      apply eq_of_subset_of_card_le jm
      by_contra! bad
      have := card_le_card (jc (by omega))
      have := card_le_card (jd (by omega))
      omega
    rw [eq,dy]
    exact ⟨em ey,by change (2-1)*4+M.card ≤ B.card+1; omega⟩
  have test (J : Finset W) (jb : J ⊆ B) (c : ∀ t ∈ J, B.card+1 ≤ e t*4+J.card) :
      J ⊆ C ∧ (J.card+8 ≤ B.card → J ⊆ D) := by
    obtain ⟨jm,jc,jd⟩ := criterion J jb c
    have := card_le_card jm
    exact ⟨jc (by omega),jd⟩
  by_cases few : C.card ≤ 3
  · refine fail (short ht part small (by omega : 2 ≤ B.card) (by decide : 3 ≤ 4)
      (by omega : 4 ≤ B.card) (three (by omega : 8 ≤ B.card)) ?_ hs med)
    intro J jb _ c
    exact (card_le_card (test J jb c).1).trans few
  have dc : D ⊆ C := fun t h => mem_filter.mpr ⟨db h,by have := loD t h; omega⟩
  have cd := card_sdiff_add_card_eq_card dc
  have abundant : 1 < (C \ D).card := by omega
  have pick : ∃ y ∈ C, (C.card+6 = B.card → e y = 2) ∧
      (C.card+6 ≠ B.card → D.Nonempty → y ∈ D) := by
    by_cases external : C.card+6 ≠ B.card ∧ D.Nonempty
    · obtain ⟨q,y,hy⟩ := external
      exact ⟨y,dc hy,fun h => (q h).elim,fun _ _ => hy⟩
    obtain ⟨y,h⟩ := card_pos.mp (show 0 < (C \ D).card by omega)
    obtain ⟨yc,nd⟩ := mem_sdiff.mp h
    have lt : ¬3 ≤ e y := fun a => nd (mem_filter.mpr ⟨cb yc,a⟩)
    exact ⟨y,yc,fun _ => by have := loC y yc; omega,fun ne nh => (external ⟨ne,nh⟩).elim⟩
  obtain ⟨y,yc,fy,gd⟩ := pick
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((C \ D).erase y).card by
    have := pred_card_le_card_erase (s := C \ D) (a := y)
    omega)
  obtain ⟨zy,zh⟩ := mem_erase.mp hz
  obtain ⟨zc,zd⟩ := mem_sdiff.mp zh
  have vz : ¬3 ≤ e z := fun a => zd (mem_filter.mpr ⟨cb zc,a⟩)
  have vy := loC y yc
  have vz' := loC z zc
  have ub := charge cb (singleton_subset_iff.mpr (cb yc)) loC (r := e y - 2) (by
    intro t ht
    rw [mem_singleton.mp ht]
    omega)
  rw [card_singleton,one_mul] at ub
  have vy' : e y = T.degree y-1 := rfl
  have ez : T.degree z = 3 := by unfold e at vz vz'; omega
  have out : 1 < (T.neighborFinset z \ T.neighborFinset y).card := by
    have u := card_sdiff_add_card_inter (T.neighborFinset z) (T.neighborFinset y)
    rw [card_neighborFinset_eq_degree,ez] at u
    have := overlap ht zy
    omega
  let p := if C.card+6 = B.card then B.card-6 else 2
  refine fail (LKS.Twin.double ht part small (by omega : 5 ≤ B.card) (cb yc) (cb zc) out
    (by omega : B.card+4 ≤ (A.card-T.degree y)*4) (p := p) ?_ ?_ hs med)
  · unfold p
    change (1 < _ ∧ _ ∧ _) ∨ (T.degree y = 3 ∧ B.card+3 < 2*A.card ∧ _+6 ≤ B.card)
    split
    next eq => right; have := fy eq; omega
    next ne => left; omega
  intro J jb tj c
  obtain ⟨jc,jd⟩ := test J jb c
  have cc := card_le_card jc
  have diff := card_sdiff_add_card_eq_card jc
  have full : J.card+8 ≤ B.card → J = D := by
    intro small'
    exact eq_of_subset_of_card_le (jd small') (by omega)
  change (y ∈ J ∧ J.card ≤ p) ∨ (z ∈ J ∧ (T.degree z-1)*4+J.card ≤ B.card+1)
  rw [ez]
  by_cases eq : C.card+6 = B.card
  · have l : B.card < J.card+8 := by
      by_contra! bad
      have := card_le_card (jd bad)
      omega
    by_cases yj : y ∈ J
    · exact .inl ⟨yj,by unfold p; rw [if_pos eq]; omega⟩
    have yout := mem_sdiff.mpr ⟨yc,yj⟩
    have hh := card_pos.mpr (show (C \ J).Nonempty from ⟨y,yout⟩)
    right
    refine ⟨?_,by omega⟩
    by_contra no
    have : 1 < (C \ J).card := one_lt_card.mpr ⟨z,mem_sdiff.mpr ⟨zc,no⟩,y,yout,zy⟩
    omega
  by_cases little : J.card+8 ≤ B.card
  · have u := full little
    have eq' := congrArg card u
    left
    exact ⟨u.symm ▸ gd eq (card_pos.mp (by omega)),by unfold p; rw [if_neg eq]; omega⟩
  have q : J = C := eq_of_subset_of_card_le jc (by omega)
  right
  exact ⟨q.symm ▸ zc,by omega⟩

/-- Swap the roles of the sides in a balanced tree if necessary. -/
theorem four_spare (ht : T.IsTree) {A : Finset W}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card) (size : 10 ≤ Aᶜ.card)
    (hs : Fintype.card V = Fintype.card W+4)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  by_cases o : A.card = Aᶜ.card → (∀ y ∈ Aᶜ, T.degree y ≤ 2) → ∀ t ∈ A, T.degree t ≤ 2
  · exact LKS.Ten.side ht part small size o hs med
  push Not at o
  obtain ⟨eq,h,_⟩ := o
  apply LKS.Ten.side ht (A := Aᶜ) _ _ _ _ hs med
  · intro x y xy
    simp only [mem_compl,part x y xy]
  · rw [compl_compl,eq]
  · rw [compl_compl,eq]; exact size
  exact fun _ _ => h

/-- Original target up to n = k+5, with at least 19 tree vertices in
the new case. The stronger bipartition bound is in four_spare. -/
theorem up_to_five (n k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k+5)
    (new : n = k+5 → 18 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  by_cases earlier : n ≤ k+4
  · exact up_to_four n k hn earlier G med T ht
  obtain ⟨A,sm,part⟩ := small_side ht
  apply LKS.Ten.four_spare ht part sm
  · have h := card_add_card_compl A
    rw [Fintype.card_fin] at h
    omega
  · simp only [Fintype.card_fin]
    omega
  · simpa only [Fintype.card_fin,Nat.succ_le_succ_iff] using med

end LKS.Ten
