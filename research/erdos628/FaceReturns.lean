import AllTurns
/- P74. Four-clique incidences for the (6,3) branch. -/
namespace E628.AllTurns
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Sieve E628.Saturate
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K R Y D A B T Q H X L Z : Finset V} {u v x y z a b : V}
variable {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable [Fintype V]

noncomputable def majority (Q : Finset V) (b : V) := by
  classical
  exact Q.filter fun y => ∃ z ∈ Q, z ≠ y ∧ (G.Adj b y ↔ G.Adj b z)

omit [Fintype V] in
theorem majPair (m : Q = {x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (same : G.Adj b y ↔ G.Adj b z) (diff : G.Adj b x ↔ ¬ G.Adj b y) :
    majority G Q b = {y,z} := by
  classical
  ext w
  unfold majority
  rw [mem_filter,m]
  constructor
  · rintro ⟨i,v,j,n,h⟩
    rcases mem_insert.mp i with rfl|l
    · rcases mem_insert.mp j with e|l
      · exact (n e).elim
      rcases mem_insert.mp l with rfl|l
      · tauto
      rw [mem_singleton.mp l] at h
      tauto
    exact l
  intro i
  refine ⟨mem_insert_of_mem i,?_⟩
  rcases mem_insert.mp i with rfl|l
  · exact ⟨z,by simp,yz.symm,same⟩
  rw [mem_singleton.mp l]
  exact ⟨y,by simp,yz,same.symm⟩

omit [Fintype V] in
theorem countEnabled (m : Q = {x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (same : G.Adj b y ↔ G.Adj b z) (diff : G.Adj b x ↔ ¬ G.Adj b y)
    (H : Finset V) :
    (majority G Q b ∩ H).card + (if x ∈ H then 1 else 0) = (Q ∩ H).card := by
  classical
  rw [majPair G m xy xz yz same diff,m]
  have d : x ∉ ({y,z} : Finset V) := by simp [xy,xz]
  by_cases i : x ∈ H
  · rw [if_pos i,insert_inter_of_mem i,card_insert_of_notMem (fun k => d (mem_inter.mp k).1)]
  rw [if_neg i,insert_inter_of_notMem i,Nat.add_zero]

noncomputable def options (W D : Finset V) (a y z : V) := by
  classical
  exact (W \ D).filter fun b => G.Adj a b ∧ majority G (D.erase a) b = {y,z}

theorem sixOptions (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (sys : System G W 5 3 P B₀) (d : Target G W 4 D)
    (i : y ∈ D) (j : z ∈ D) (yz : y ≠ z) (aa : a ∈ D \ {y,z}) :
    6 ≤ (options G W D a y z).card := by
  classical
  obtain ⟨ad,an'⟩ := mem_sdiff.mp aa
  have ya : y ≠ a := fun e => an' (by rw [← e];simp)
  have za : z ≠ a := fun e => an' (by rw [← e];simp)
  have sub : ({a,y,z} : Finset V) ⊆ D :=
    insert_subset ad (insert_subset i (singleton_subset_iff.mpr j))
  have sz : ({a,y,z} : Finset V).card = 3 := by simp [ya.symm,za.symm,yz]
  obtain ⟨x,m⟩ := sdiff_nonempty_of_card_lt_card (show ({a,y,z} : Finset V).card < D.card by rw [sz,d.2.2];decide)
  obtain ⟨xd,xn⟩ := mem_sdiff.mp m
  simp only [mem_insert,mem_singleton,not_or] at xn
  obtain ⟨xa,xy,xz⟩ : x ≠ a ∧ x ≠ y ∧ x ≠ z := xn
  have eq : D = {x,a,y,z} := (eq_of_subset_of_card_le (insert_subset xd sub)
    (by simp [d.2.2,xa,xy,xz,ya.symm,za.symm,yz])).symm
  have q : D.erase a = {x,y,z} := by ext w;rw [eq];simp only [mem_erase,mem_insert,mem_singleton];grind
  let R := common G W {a,x}
  have kt : ({a,x} : Finset V) ⊆ D := insert_subset ad (singleton_subset_iff.mpr xd)
  have inside (t) (l : t ∈ D) (n : t ≠ a) (p : t ≠ x) : t ∈ R := by
    apply (commonMem G).mpr
    refine ⟨mem_sdiff.mpr ⟨d.1 l,by simp [n,p]⟩,?_⟩
    intro v k
    exact d.2.1 l (kt k) (fun e => by subst v;simp [n,p] at k)
  have yr := inside y i ya xy.symm
  have zr := inside z j za xz.symm
  obtain ⟨_,h,t,_⟩ := minimumLink G rank ns cap (kt.trans d.1)
    (EdgeHull.pair G (d.2.1 ad xd xa.symm)) (card_pair xa.symm) yr
  let U := R \ (nb G R z ∪ nb G R y)
  have lu : 2 ≤ U.card := twoOutside G h t yr zr (d.2.1 i j yz)
  let J := B₀ (D.erase x) \ D
  obtain ⟨f,_,lj,no⟩ := facet G sys cap d xd
  have extJ (b) (k : b ∈ J) : b ∈ common G W (D.erase x) \ D :=
    mem_sdiff.mpr ⟨sys.inside _ f (mem_sdiff.mp k).1,(mem_sdiff.mp k).2⟩
  have sep : Disjoint U J := disjoint_left.mpr fun b u k =>
    no b (extJ b k) (((commonMem G).mp (mem_sdiff.mp u).1).2 x (by simp)).symm
  have s : U ∪ J ⊆ options G W D a y z := by
    intro b l
    apply mem_filter.mpr
    rcases mem_union.mp l with u|k
    · obtain ⟨r,w⟩ := mem_sdiff.mp u
      have by' : ¬ G.Adj b y := fun e => w (mem_union_right _ ((nbMem G).mpr ⟨r,e.symm⟩))
      have bz : ¬ G.Adj b z := fun e => w (mem_union_left _ ((nbMem G).mpr ⟨r,e.symm⟩))
      obtain ⟨o,g⟩ := (commonMem G).mp r
      have bx := g x (by simp)
      have ba := g a (by simp)
      have ny : b ≠ y := fun e => bz (e.symm ▸ d.2.1 i j yz)
      have nz : b ≠ z := fun e => by' (e.symm ▸ d.2.1 j i yz.symm)
      exact ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp o).1,by rw [eq];simp [bx.ne,ba.ne,ny,nz]⟩,
        ba.symm,majPair G q xy xz yz (by tauto) (by tauto)⟩
    have l' := extJ b k
    obtain ⟨o,g⟩ := (commonMem G).mp (mem_sdiff.mp l').1
    have by' := g y (mem_erase.mpr ⟨xy.symm,i⟩)
    have bz := g z (mem_erase.mpr ⟨xz.symm,j⟩)
    have bx : ¬ G.Adj b x := fun e => no b l' e.symm
    exact ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp o).1,(mem_sdiff.mp k).2⟩,
      (g a (mem_erase.mpr ⟨xa.symm,ad⟩)).symm,majPair G q xy xz yz (by tauto) (by tauto)⟩
  have w := card_le_card s
  rw [card_union_of_disjoint sep] at w
  change 4 ≤ J.card at lj
  omega

noncomputable def units (W D H : Finset V) := by
  classical
  exact (D ×ˢ (W \ D)).filter fun p => G.Adj p.1 p.2 ∧
    (majority G (D.erase p.1) p.2 ∩ H).card = 1 ∧ (majority G (D.erase p.1) p.2).card = 2

noncomputable def bundle (W D : Finset V) (p : V × V) :=
  (D \ {p.1,p.2}).biUnion fun a => ({a} : Finset V) ×ˢ options G W D a p.1 p.2

omit [Fintype V] in
theorem bundleMem {p q : V × V} :
    q ∈ bundle G W D p ↔ q.1 ∈ D \ {p.1,p.2} ∧ q.2 ∈ W \ D ∧
    G.Adj q.1 q.2 ∧ majority G (D.erase q.1) q.2 = {p.1,p.2} := by
  classical
  simp only [bundle,options,mem_biUnion,mem_product,mem_singleton,mem_filter]
  constructor
  · rintro ⟨a,i,e,j,k,h⟩
    rw [e]
    exact ⟨i,j,k,h⟩
  exact fun h => ⟨q.1,h.1,rfl,h.2⟩

theorem twelve (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (sys : System G W 5 3 P B₀) (d : Target G W 4 D)
    (i : y ∈ D) (j : z ∈ D) (yz : y ≠ z) :
    12 ≤ (bundle G W D (y,z)).card := by
  let F := fun a => ({a} : Finset V) ×ˢ options G W D a y z
  have sep : Set.PairwiseDisjoint (↑(D \ {y,z}) : Set V) F := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun p l m => ne
      ((mem_singleton.mp (mem_product.mp l).1).symm.trans (mem_singleton.mp (mem_product.mp m).1))
  have h := sum_le_sum (s:=D \ {y,z}) (fun a l =>
    show 6 ≤ (F a).card by
      unfold F;rw [card_product,card_singleton,one_mul]
      exact sixOptions G rank ns cap sys d i j yz l)
  have sub : ({y,z} : Finset V) ⊆ D := insert_subset i (singleton_subset_iff.mpr j)
  rw [← card_biUnion sep,sum_const,smul_eq_mul,card_sdiff_of_subset sub,d.2.2,card_pair yz] at h
  exact h

theorem unitBound (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (sys : System G W 5 3 P B₀) (d : Target G W 4 D) (hd : H ⊆ D) :
    12 * (H.card * (4-H.card)) ≤ (units G W D H).card := by
  classical
  let J := H ×ˢ (D \ H)
  have sep : Set.PairwiseDisjoint (↑J : Set (V × V)) (bundle G W D) := by
    rintro ⟨y,z⟩ i ⟨v,w⟩ j ne
    apply disjoint_left.mpr
    intro p l m
    have e : ({y,z} : Finset V) = {v,w} :=
      ((bundleMem G).mp l).2.2.2.symm.trans ((bundleMem G).mp m).2.2.2
    have yv : y = v := (mem_insert.mp (show y ∈ ({v,w} : Finset V) by rw [← e];simp)).resolve_right
      fun h => (mem_sdiff.mp (mem_product.mp j).2).2 ((mem_singleton.mp h) ▸ (mem_product.mp i).1)
    have zw : z = w := mem_singleton.mp ((mem_insert.mp
      (show z ∈ ({v,w} : Finset V) by rw [← e];simp)).resolve_left (fun h =>
        (mem_sdiff.mp (mem_product.mp i).2).2 (h.symm ▸ (mem_product.mp j).1)))
    exact ne (Prod.ext yv zw)
  have sub : J.biUnion (bundle G W D) ⊆ units G W D H := by
    intro p k
    obtain ⟨⟨y,z⟩,i,j⟩ := mem_biUnion.mp k
    obtain ⟨m,n,o,e⟩ := (bundleMem G).mp j
    have yh : y ∈ H := (mem_product.mp i).1
    have zh : z ∉ H := (mem_sdiff.mp (mem_product.mp i).2).2
    have yz : y ≠ z := fun h => zh (h ▸ yh)
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨(mem_sdiff.mp m).1,n⟩,o,?_⟩
    change majority G (D.erase p.1) p.2 = {y,z} at e
    have t : ({y,z} : Finset V) ∩ H = {y} := by
      ext r
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
    rw [e,t,card_singleton,card_pair yz];exact ⟨rfl,rfl⟩
  have row (p) (i : p ∈ J) : 12 ≤ (bundle G W D p).card := by
    obtain ⟨a,b⟩ := mem_product.mp i
    exact twelve G rank ns cap sys d (hd a) (mem_sdiff.mp b).1
      (fun e => (mem_sdiff.mp b).2 (e ▸ a))
  have h := sum_le_sum row
  rw [← card_biUnion sep,sum_const,smul_eq_mul,mul_comm] at h
  have e : J.card = H.card * (4-H.card) := by
    unfold J;rw [card_product,card_sdiff_of_subset hd,d.2.2]
  rw [← e]
  exact h.trans (card_le_card sub)

theorem globalSingles (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (sys : System G W 5 3 P B₀) :
    12 * ∑ D ∈ fours G W, ((marked B₀ D).card * (4-(marked B₀ D).card)) ≤
      ∑ D ∈ fours G W, (units G W D (marked B₀ D)).card := by
  rw [mul_sum]
  exact sum_le_sum fun D i => unitBound G rank ns cap sys ((fourMem G).mp i) (filter_subset _ _)

open E628.Global E628.Shared
variable {M : Finset (Finset V)}

theorem back (q : Target G W 3 Q) (i : (a,b) ∈ outlets G W Q B₀) :
    Return G W {a,b} B₀ Q := by
  obtain ⟨⟨ac,bm⟩,ab,x,xq,bx,y,yq,n,z,m,e⟩ := (outletMem G).mp i
  change a ∈ common G W Q at ac
  change b ∈ mixed G W Q at bm
  have az := (commonMem G).mp ac
  have sub : Q ⊆ W \ {a,b} := by
    intro t j
    refine mem_sdiff.mpr ⟨q.1 j,?_⟩
    rcases eq_or_ne t a with rfl|ta
    · exact ((mem_sdiff.mp az.1).2 j).elim
    have tb : t ≠ b := fun h => (mem_sdiff.mp ((splitMem G).mp bm).1).2 (h ▸ j)
    simp [ta,tb]
  have xr : x ∈ common G W {a,b} := by
    refine (commonMem G).mpr ⟨sub xq,?_⟩
    rintro t j
    rcases mem_insert.mp j with rfl|l
    · exact (az.2 _ xq).symm
    rw [mem_singleton.mp l];exact bx.symm
  have yn : y ∉ common G W {a,b} :=
    fun l => n (((commonMem G).mp l).2 b (by simp)).symm
  have no : b ∉ common G W Q := fun l => n (((commonMem G).mp l).2 y yq)
  refine ⟨sub,x,mem_inter.mpr ⟨xq,xr⟩,y,mem_sdiff.mpr ⟨yq,yn⟩,a,by simp,?_,z,m,e⟩
  ext w
  simp only [mem_inter,mem_insert,mem_singleton]
  grind

theorem exactReturn (q : Target G W 3 Q)
    (bases : ∀ K ∈ M, Target G W 2 K) :
    ((outlets G W Q B₀).filter fun p => ({p.1,p.2} : Finset V) ∈ M).card =
      (M.filter fun K => Q ∈ pool G W K B₀).card := by
  classical
  apply card_bij (fun p _ => ({p.1,p.2} : Finset V))
  · rintro ⟨a,b⟩ i
    obtain ⟨l,m⟩ := mem_filter.mp i
    exact mem_filter.mpr ⟨m,mem_filter.mpr ⟨(triangleMem G).mpr q,back G q l⟩⟩
  · rintro ⟨a,b⟩ i ⟨c,d⟩ j eq
    change ({a,b} : Finset V) = {c,d} at eq
    obtain ⟨⟨l,_⟩,m,_,_,_,y,yq,n,_⟩ := (outletMem G).mp (mem_filter.mp i).1
    obtain ⟨⟨r,_⟩,s,_,_,_,z,zq,k,_⟩ := (outletMem G).mp (mem_filter.mp j).1
    have ad : a ≠ d := fun e => k (e ▸ ((commonMem G).mp l).2 _ zq)
    have bc : b ≠ c := fun e => n (e.symm ▸ ((commonMem G).mp r).2 _ yq)
    have ac : a = c := (mem_insert.mp (show a ∈ ({c,d} : Finset V) by rw [← eq];simp)).resolve_right
      (fun h => ad (mem_singleton.mp h))
    have bd : b = d := mem_singleton.mp ((mem_insert.mp
      (show b ∈ ({c,d} : Finset V) by rw [← eq];simp)).resolve_left bc)
    exact Prod.ext ac bd
  · intro K k
    obtain ⟨j,r⟩ := mem_filter.mp k
    obtain ⟨p,o,e⟩ := recoverBase G (bases K j) (mem_filter.mp r).2
    exact ⟨p,mem_filter.mpr ⟨o,e.symm ▸ j⟩,e⟩

theorem conservation (bases : ∀ K ∈ M, Target G W 2 K) (F : Finset V → Finset V) :
    (∑ Q ∈ triangles G W,
      ((outlets G W Q F).filter fun p => ({p.1,p.2} : Finset V) ∈ M).card) =
    ∑ K ∈ M, (pool G W K F).card := by
  classical
  rw [sum_congr rfl (fun Q i => exactReturn G (B₀:=F) ((triangleMem G).mp i) bases)]
  have row (Q) (_ : Q ∈ triangles G W) :
      (M.filter fun K => Q ∈ pool G W K F).card =
      ∑ K ∈ M, if Q ∈ pool G W K F then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [sum_congr rfl row,sum_comm]
  apply sum_congr rfl
  intro K _
  have sub : pool G W K F ⊆ triangles G W := filter_subset _ _
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul,mul_one]

theorem origin (kw : K ⊆ W) (q : Target G W 3 Q) (sub : Q ⊆ (W \ K).erase u)
    (ak : a ∈ K) (ac : a ∈ common G W Q) (e : Q = {z,x,y})
    (xr : x ∈ common G W K) (yn : y ∉ common G W K) :
    (⟨{x,y,a},z⟩ : Σ _ : Finset V,V) ∈
      (flags (contacts G W K u) (common G W) u).filter (fun p => Turn.project K p = Q) := by
  classical
  have xq : x ∈ Q := by rw [e];simp
  have yq : y ∈ Q := by rw [e];simp
  have zq : z ∈ Q := by rw [e];simp
  have sz := q.2.2
  rw [e] at sz
  have xy : x ≠ y := fun h => yn (h ▸ xr)
  have zx : z ≠ x := by rintro rfl;simp [xy] at sz
  have zy : z ≠ y := by rintro rfl;simp [xy,xy.symm] at sz
  have adj := ((commonMem G).mp ac).2
  have xa := (adj x xq).symm
  have ya := (adj y yq).symm
  have za := (adj z zq).symm
  have ht : Target G W 3 {x,y,a} := by
    refine ⟨insert_subset (q.1 xq) (insert_subset (q.1 yq) (singleton_subset_iff.mpr (kw ak))),?_,?_⟩
    · rw [coe_insert]
      apply (EdgeHull.pair G ya).insert
      intro w i _
      rcases mem_insert.mp i with rfl|m
      · exact q.2.1 xq yq xy
      rw [mem_singleton.mp m];exact xa
    simp [xy,xa.ne,ya.ne]
  have h : Hit G W K u {x,y,a} :=
    ⟨ht,x,mem_erase.mpr ⟨(mem_erase.mp (sub xq)).1,xr⟩,y,
      mem_sdiff.mpr ⟨(mem_erase.mp (sub yq)).2,yn⟩,a,ak,q.2.1 xq yq xy,xa,ya,rfl⟩
  have zt : z ∈ common G W {x,y,a} := by
    refine (commonMem G).mpr ⟨mem_sdiff.mpr ⟨q.1 zq,by simp [zx,zy,za.ne]⟩,?_⟩
    simp [q.2.1 zq xq zx,q.2.1 zq yq zy,za]
  apply mem_filter.mpr
  refine ⟨mem_sigma.mpr ⟨(hits G).mpr h,mem_erase.mpr ⟨(mem_erase.mp (sub zq)).1,zt⟩⟩,?_⟩
  change insert z (({x,y,a} : Finset V) \ K) = Q
  have xk := (mem_sdiff.mp (mem_erase.mp (sub xq)).2).2
  have yk := (mem_sdiff.mp (mem_erase.mp (sub yq)).2).2
  rw [e]
  ext w
  simp only [mem_insert,mem_singleton,mem_sdiff]
  grind

theorem exactTwo (kw : K ⊆ W) (two : K.card = 2) (ur : u ∈ common G W K)
    (i : Q ∈ (flags (contacts G W K u) (common G W) u).image (Turn.project K)) :
    ((flags (contacts G W K u) (common G W) u).filter fun p => Turn.project K p = Q).card = 2 := by
  classical
  have all : ∀ T ∈ contacts G W K u, Hit G W K u T := fun _ l => (hits G).mp l
  apply le_antisymm (geoTwo G two ur all i)
  obtain ⟨p,l,rfl⟩ := mem_image.mp i
  obtain ⟨q,sub,x,xm,y,ym,a,ak,o,h,e,n⟩ := geoFrame G two ur all l
  have ac : a ∈ common G W (Turn.project K p) :=
    (mem_inter.mp (show a ∈ common G W (Turn.project K p) ∩ K by rw [o];simp)).1
  have alt (v w z : V) (eq : Turn.project K p = {z,v,w}) (vr : v ∈ common G W K)
      (wn : w ∉ common G W K) (m : z ∈ p.1) :
      1 < ((flags (contacts G W K u) (common G W) u).filter fun t =>
        Turn.project K t = Turn.project K p).card := by
    refine one_lt_card.mpr ⟨p,mem_filter.mpr ⟨l,rfl⟩,_,origin G kw q sub ak ac eq vr wn,?_⟩
    intro r
    have ez : p.2 = z := congrArg (fun t : Σ _ : Finset V, V => t.2) r
    exact n (ez.symm ▸ m)
  by_cases j : p.2 ∈ common G W K
  · exact alt p.2 y x (by rw [e];ext;simp only [mem_insert,mem_singleton];tauto)
      j (mem_sdiff.mp ym).2 (by rw [h];simp)
  exact alt x p.2 y (by rw [e];ext;simp only [mem_insert,mem_singleton];tauto)
    (mem_inter.mp xm).2 j (by rw [h];simp)

theorem tipMultiplicity (kw : K ⊆ W) (two : K.card = 2) (ur : u ∈ common G W K) :
    let X := flags (contacts G W K u) (common G W) u
    X.card = 2*(X.image (Turn.project K)).card := by
  classical
  intro X
  conv => lhs;rw [card_eq_sum_card_image (Turn.project K)]
  rw [sum_congr (s₁:=X.image (Turn.project K)) rfl (fun _ i => exactTwo G kw two ur i),
    sum_const,smul_eq_mul,mul_comm]

theorem tipChoices (K : Finset V) :
    ((common G W K).filter fun u => u ∉ Q).card +
      (Q ∩ common G W K).card = (common G W K).card := by
  rw [← sdiff_eq_filter,inter_comm,card_sdiff_add_card_inter]

theorem exchange (p q : ℕ) (hp : 1 ≤ p) (hu : p ≤ 4) (hq : q ≤ 3)
    (opt : (p-1)*(4-(p-1))+(q+1)*(4-(q+1)) ≤ p*(4-p)+q*(4-q)) :
    3 ≤ 4-p+q := by
  have t : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  have u : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases t with rfl|rfl|rfl|rfl <;> rcases u with rfl|rfl|rfl|rfl <;>
    first | decide | exact False.elim ((by decide : ¬ _) opt)

theorem exchangeSum {α β : Type} [DecidableEq β] (I : Finset α) (Ds : Finset β)
    (s m : α → β) (t : β → ℕ)
    (is : ∀ i ∈ I, s i ∈ Ds) (im : ∀ i ∈ I, m i ∈ Ds)
    (bs : ∀ D ∈ Ds, (I.filter fun i => s i = D).card ≤ t D)
    (bm : ∀ D ∈ Ds, (I.filter fun i => m i = D).card ≤ 4-t D)
    (opt : ∀ i ∈ I, 3 ≤ 4-t (s i)+t (m i)) :
    3*I.card ≤ 2*∑ D ∈ Ds, t D*(4-t D) := by
  have aux (f : α → β) (h : ∀ i ∈ I, f i ∈ Ds) (g : β → ℕ) :
      ∑ i ∈ I, g (f i) = ∑ D ∈ Ds, (I.filter fun i => f i = D).card * g D := by
    simp_rw [← smul_eq_mul,← sum_const,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i j => by simp [h i j]
  have v := sum_le_sum opt
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,aux s is (fun d => 4-t d),aux m im t,
    ← sum_add_distrib] at v
  rw [mul_sum]
  refine v.trans (sum_le_sum fun d i => ?_)
  rw [two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (bs d i))
    ((Nat.mul_le_mul_right _ (bm d i)).trans_eq (Nat.mul_comm _ _))
#print axioms majPair
#print axioms countEnabled
#print axioms sixOptions
#print axioms bundleMem
#print axioms twelve
#print axioms unitBound
#print axioms globalSingles
#print axioms back
#print axioms exactReturn
#print axioms conservation
#print axioms origin
#print axioms exactTwo
#print axioms tipMultiplicity
#print axioms tipChoices
#print axioms exchange
#print axioms exchangeSum
end E628.AllTurns
