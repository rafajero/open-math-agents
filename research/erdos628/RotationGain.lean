import FibreCuts
/- Erdős 628 P73. Rafael Jerônimo (@rafajero) with Codex.
   Adaptations of SyncSide, TurnSides, TurnMass, TrioHits, TurnFlags, TurnWindows,
   SieveEnd, CommonCovers and FibreCuts in the partial (6,3) branch. -/
namespace E628.Saturate
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Sieve
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K R Y D A B T Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

noncomputable def clean (W K : Finset V) (u x : V) := by
  classical
  exact (aligned G K (far G W K) x).filter fun y => ¬ (G.Adj u x ∧ G.Adj u y)

theorem cleanMem : y ∈ clean G W K u x ↔
    y ∈ aligned G K (far G W K) x ∧ ¬ (G.Adj u x ∧ G.Adj u y) := by
  classical
  simp only [clean,mem_filter]

omit [Fintype V] in
theorem twoOutside (rich : Rich G R 6) (thin : Thin G R)
    (ur : u ∈ R) (br : b ∈ R) (_ub : G.Adj u b) :
    2 ≤ (R \ (nb G R b ∪ nb G R u)).card := by
  let O := R \ (nb G R b ∪ nb G R u)
  have out {x y : V} (xr : x ∈ R) (yr : y ∈ R) (ux : G.Adj u x)
      (xy : G.Adj x y) (n : ¬ G.Adj b y) : y ∈ O :=
    mem_sdiff.mpr ⟨yr,fun i => (mem_union.mp i).elim (fun j => n ((nbMem G).mp j).2)
      (fun j => thin u ur x xr y yr ux ((nbMem G).mp j).2 xy)⟩
  obtain ⟨x,xr,ux,xb⟩ := anotherNeighbor G (by decide : 3 ≤ 6) rich ur b
  obtain ⟨y,yi,by'⟩ := (rich x xr).2 b br xb.symm
  obtain ⟨yr,xy⟩ := (nbMem G).mp yi
  have yo := out xr yr ux xy by'
  have m : 1 < ((nb G R x).erase y).card := by
    rw [card_erase_of_mem yi]
    have := (rich x xr).1
    omega
  obtain ⟨z,zi,zu⟩ := exists_mem_ne m u
  obtain ⟨zy,zj⟩ := mem_erase.mp zi
  obtain ⟨zr,xz⟩ := (nbMem G).mp zj
  have p : ∃ w ∈ O, w ≠ y := by
    by_cases bz : G.Adj b z
    · obtain ⟨w,i,n⟩ := (rich z zr).2 u ur zu.symm
      obtain ⟨wr,zw⟩ := (nbMem G).mp i
      refine ⟨w,mem_sdiff.mpr ⟨wr,fun j => (mem_union.mp j).elim
        (fun k => thin b br z zr w wr bz ((nbMem G).mp k).2 zw)
        (fun k => n ((nbMem G).mp k).2)⟩,?_⟩
      intro e
      subst w
      exact thin x xr y yr z zr xy xz zw.symm
    exact ⟨z,out xr zr ux xz bz,zy⟩
  obtain ⟨w,i,n⟩ := p
  exact one_lt_card.mpr ⟨w,i,y,yo,n⟩

theorem oneBank (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (aw : a ∈ W) (bw : b ∈ W) (ab : G.Adj a b)
    (xr : x ∈ common G W {a,b}) (ur : u ∈ common G W {a,b}) (ux : G.Adj u x) :
    max 2 (8 - (nb G (common G W {a,b}) x).card) ≤
      (nb G (clean G W {a,b} u x) a).card := by
  obtain ⟨xj,xk⟩ := (commonMem G).mp xr
  have xw := (mem_sdiff.mp xj).1
  have ax := (xk a (by simp)).symm
  have bx := (xk b (by simp)).symm
  have hx : x ∈ ActiveLayer.active G W a :=
    (ActiveLayer.mem G).mpr ⟨xw,ax,b,bw,ab,bx⟩
  have dat := Link.edgeInfo G rank ns cap aw hx
  rw [Link.atEdge G hx] at dat
  let L := common G W {a,x}
  have bl : b ∈ L := by
    apply (commonMem G).mpr
    refine ⟨mem_sdiff.mpr ⟨bw,by simp [ab.ne.symm,bx.ne]⟩,?_⟩
    intro c i
    rcases mem_insert.mp i with rfl|h
    · exact ab.symm
    rwa [mem_singleton.mp h]
  have link : nb G L b ⊆ nb G (common G W {a,b}) x := by
    intro y i
    obtain ⟨yl,by'⟩ := (nbMem G).mp i
    obtain ⟨p,q⟩ := (commonMem G).mp yl
    have ya := q a (by simp)
    refine (nbMem G).mpr ⟨(commonMem G).mpr ⟨mem_sdiff.mpr
      ⟨(mem_sdiff.mp p).1,by simp [ya.ne,by'.ne.symm]⟩,?_⟩,(q x (by simp)).symm⟩
    intro t m
    rcases mem_insert.mp m with rfl|z
    · exact ya
    rw [mem_singleton.mp z];exact by'.symm
  have ul : u ∈ L := by
    have k := (commonMem G).mp ur
    have au := k.2 a (by simp)
    rw [commonMem]
    refine ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp k.1).1,by simp [au.ne,ux.ne]⟩,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro c (rfl|rfl)
    · exact au
    · exact ux
  have ub := ((commonMem G).mp ur).2 b (by simp)
  let O := L \ (nb G L b ∪ nb G L u)
  have sub : O ⊆ nb G (clean G W {a,b} u x) a := by
    intro y i
    obtain ⟨yl,n⟩ := mem_sdiff.mp i
    have m : ¬ G.Adj b y := fun e => n (mem_union_left _ ((nbMem G).mpr ⟨yl,e⟩))
    have k : ¬ G.Adj u y := fun e => n (mem_union_right _ ((nbMem G).mpr ⟨yl,e⟩))
    have yb : y ≠ b := fun e => k (e.symm ▸ ub)
    obtain ⟨p,q⟩ := (commonMem G).mp yl
    have ya := q a (by simp)
    have out : y ∈ far G W {a,b} := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,by simp [ya.ne,yb]⟩,fun r =>
       m (((commonMem G).mp r).2 b (by simp)).symm⟩
    exact (nbMem G).mpr ⟨(cleanMem G).mpr ⟨(entry G).mpr
      ⟨out,(q x (by simp)).symm,a,by simp,ax.symm,ya⟩,fun e => k e.2⟩,ya.symm⟩
  have p : (nb G L u).card + 8 ≤ L.card := eight G dat.2.1 dat.2.2.1 ul dat.1
  apply max_le ((twoOutside G dat.2.1 dat.2.2.1 ul bl ub).trans (card_le_card sub))
  have t := card_le_card sub
  have i := card_le_card link
  have j := card_union_le (nb G L b) (nb G L u)
  have w := card_sdiff_of_subset (union_subset (included G) (included G) : nb G L b ∪ nb G L u ⊆ L)
  unfold O at t
  rw [w] at t
  omega

theorem twoBanks (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (xr : x ∈ common G W K)
    (ur : u ∈ common G W K) (ux : G.Adj u x) :
    2 * max 2 (8 - (nb G (common G W K) x).card) ≤ (clean G W K u x).card := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
  have ma : a ∈ ({a,b} : Finset V) := by simp
  have mb : b ∈ ({a,b} : Finset V) := by simp
  have ab := ck ma mb ne
  have left := oneBank G rank ns cap (kw ma) (kw mb) ab xr ur ux
  have right := oneBank G rank ns cap (kw mb) (kw ma) ab.symm (x:=x)
    (by rw [pair_comm];exact xr) (by rw [pair_comm];exact ur) ux
  rw [pair_comm b a] at right
  let D := clean G W {a,b} u x
  have dis : Disjoint (nb G D a) (nb G D b) := by
    apply disjoint_left.mpr
    intro y i j
    obtain ⟨d,ay⟩ := (nbMem G).mp i
    have by' := ((nbMem G).mp j).2
    have ty := ((entry G).mp ((cleanMem G).mp d).1).1
    apply (mem_sdiff.mp ty).2
    apply (commonMem G).mpr
    refine ⟨(mem_sdiff.mp ty).1,?_⟩
    intro q h
    rcases mem_insert.mp h with rfl|m
    · exact ay.symm
    rw [mem_singleton.mp m];exact by'.symm
  have inc : nb G D a ∪ nb G D b ⊆ D := union_subset (included G) (included G)
  have k := card_le_card inc
  rw [card_union_of_disjoint dis] at k
  rw [two_mul]
  exact (Nat.add_le_add left right).trans k

theorem gatherClean (kw : K ⊆ W) (u : V) :
    ∃ M : Finset (Finset V),
      (∑ x ∈ (common G W K).erase u, (clean G W K u x).card) = M.card ∧
      ∀ T ∈ M, Hit G W K u T ∧ u ∉ common G W T := by
  let D := far G W K
  have dy : D ⊆ far G W K := Subset.refl _
  classical
  let R := common G W K
  have per : ∀ x, ∀ z ∈ clean G W K u x, ∃ a ∈ K, G.Adj x a ∧ G.Adj z a :=
    fun _ _ i => ((entry G).mp ((cleanMem G).mp i).1).2.2
  choose! a ak adj using per
  let Z := fun x z => ({x,z,a x z} : Finset V)
  let E := fun x => (clean G W K u x).image (Z x)
  have off (z) (i : z ∈ D) : z ∉ K := (mem_sdiff.mp (mem_sdiff.mp (dy i)).1).2
  have unique (x) (_ : x ∈ R.erase u) (z) (j : z ∈ clean G W K u x)
      (p) (q : p ∈ R) (u : p ∈ Z x z) : p = x := by
    have d := (entry G).mp ((cleanMem G).mp j).1
    rcases mem_insert.mp u with e|l
    · exact e
    rcases mem_insert.mp l with rfl|h
    · exact False.elim ((mem_sdiff.mp (dy d.1)).2 q)
    exact False.elim ((mem_sdiff.mp ((commonMem G).mp q).1).2
      ((mem_singleton.mp h).symm ▸ ak x z j))
  have count (x) (_ : x ∈ R.erase u) : (clean G W K u x).card = (E x).card := by
    symm
    apply card_image_of_injOn
    intro z i w j e
    have m : z ∈ Z x w := by rw [← e]; exact mem_insert_of_mem (mem_insert_self _ _)
    have n := (entry G).mp ((cleanMem G).mp i).1
    have b := (mem_insert.mp m).resolve_left n.2.1.ne.symm
    exact (mem_insert.mp b).resolve_right fun l => off z n.1
      ((mem_singleton.mp l).symm ▸ ak x w j)
  have sep : Set.PairwiseDisjoint (↑(R.erase u) : Set V) E := by
    intro x i y j ne
    apply disjoint_left.mpr
    intro t it jt
    obtain ⟨z,b,ez⟩ := mem_image.mp it
    obtain ⟨w,c,ew⟩ := mem_image.mp jt
    exact ne (unique y j w c x (mem_erase.mp i).2 (by rw [ew,← ez];exact mem_insert_self _ _))
  rw [sum_congr rfl count,← card_biUnion sep]
  refine ⟨_,rfl,?_⟩
  intro T ht
  obtain ⟨x,i,m⟩ := mem_biUnion.mp ht
  obtain ⟨z,j,rfl⟩ := mem_image.mp m
  have xr := (mem_erase.mp i).2
  obtain ⟨xw,xk⟩ := mem_sdiff.mp ((commonMem G).mp xr).1
  obtain ⟨zd,xz,_⟩ := (entry G).mp ((cleanMem G).mp j).1
  have zw := (mem_sdiff.mp (mem_sdiff.mp (dy zd)).1).1
  have k := ak x z j
  obtain ⟨xa',za⟩ := adj x z j
  have h : Target G W 3 (Z x z) := by
    refine ⟨insert_subset xw (insert_subset zw (singleton_subset_iff.mpr (kw k))),?_,?_⟩
    · change G.IsClique (↑(insert x ({z,a x z} : Finset V)) : Set V)
      rw [coe_insert]
      apply (EdgeHull.pair G za).insert
      intro v hv _
      rcases mem_insert.mp hv with hu|l
      · rwa [hu]
      rwa [mem_singleton.mp l]
    simp [Z,xz.ne,xa'.ne,za.ne]
  refine ⟨⟨h,x,i,z,zd,a x z,k,xz,xa',za,rfl⟩,?_⟩
  intro c
  have r := ((commonMem G).mp c).2
  exact ((cleanMem G).mp j).2 ⟨r x (by simp [Z]),r z (by simp [Z])⟩


theorem freeRow (no : ¬ G.Adj u x) :
    clean G W K u x = aligned G K (far G W K) x := by
  ext y
  simp [cleanMem,no]

noncomputable def safeCount (W K : Finset V) (u : V) :=
  ∑ x ∈ (common G W K).erase u, (clean G W K u x).card

theorem formula (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) :
    let R := common G W K
    let A := nb G R u
    14*(R.card-1-A.card) + 2*(∑ x ∈ A, max 2 (8-(nb G R x).card)) ≤
      safeCount G W K u := by
  intro R A
  have sub : A ⊆ R.erase u := fun _ i => mem_erase.mpr
    ⟨((nbMem G).mp i).2.ne.symm,included G i⟩
  have l (x) (i : x ∈ R.erase u \ A) : 14 ≤ (clean G W K u x).card := by
    obtain ⟨j,m⟩ := mem_sdiff.mp i
    have xr := (mem_erase.mp j).2
    rw [freeRow G (fun e => m ((nbMem G).mpr ⟨xr,e⟩))]
    exact bothFourteen G rank ns cap kw ck two xr
  have z := sum_le_sum l
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,card_erase_of_mem ur,mul_comm] at z
  have h := sum_le_sum (s:=A) fun _ i =>
    twoBanks G rank ns cap kw ck two (included G i) ur ((nbMem G).mp i).2
  rw [← mul_sum] at h
  have k := Nat.add_le_add z h
  rw [sum_sdiff sub] at k
  exact k

theorem numbers (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) :
    let R := common G W K
    let C := vol G K (R.erase u) (far G W K)
    let N := safeCount G W K u
    192 ≤ C ∧ 126 ≤ N ∧ 910 ≤ 4*C+N ∧
      (R.card = 14 → 134 ≤ N) ∧ (R.card = 15 → 196 ≤ C) ∧
      (16 ≤ R.card → 210 ≤ C ∧ 130 ≤ N) := by
  classical
  intro R C N
  obtain ⟨sz,rich,thin,paint⟩ := minimumLink G rank ns cap kw ck two ur
  change 14 ≤ R.card at sz
  have d := eight G rich thin ur sz
  let A := nb G R u
  change A.card + 8 ≤ R.card at d
  have sub : A ⊆ R.erase u := fun _ i => mem_erase.mpr
    ⟨((nbMem G).mp i).2.ne.symm,included G i⟩
  have basic : 14*(R.card-1) ≤ C := by
    have n := sum_le_sum (s:=R.erase u) (fun _ m =>
      bothFourteen G rank ns cap kw ck two (mem_erase.mp m).2)
    rw [sum_const,smul_eq_mul,mul_comm,card_erase_of_mem ur] at n
    exact n
  have lower : 14*(R.card-1-A.card) + 4*A.card ≤ N := by
    have p := sum_le_sum (s:=A) fun x _ => le_max_left 2 (8-(nb G R x).card)
    rw [sum_const,smul_eq_mul] at p
    have r := formula G rank ns cap kw ck two ur
    change 14*(R.card-1-A.card) + 2*(∑ x ∈ A, max 2 (8-(nb G R x).card)) ≤ N at r
    omega
  by_cases eq : R.card = 14
  · let L := lows G R
    have big : 6 ≤ L.card := sixLow G rich thin paint eq
    have left : 5 ≤ (L.erase u).card ∧  A.card ≤ (L.erase u).card := by
      by_cases i : u ∈ L
      · have dx : A.card = 5 := (mem_filter.mp i).2
        rw [card_erase_of_mem i];omega
      rw [erase_eq_of_notMem i];omega
    have idL : L.erase u = (R.erase u).filter (fun x => x ∈ L) := by
      ext x
      simp only [L,lows,mem_erase,mem_filter]
      tauto
    have row (x) (i : x ∈ R.erase u) :
        14 + (if x ∈ L then 2 else 0) ≤ (aligned G K (far G W K) x).card := by
      split
      · rename_i m
        exact bothSixteen G rank ns cap kw ck two (mem_erase.mp i).2 (mem_filter.mp m).2
      exact bothFourteen G rank ns cap kw ck two (mem_erase.mp i).2
    have more (x) (i : x ∈ R.erase u) :
        14 + (if x ∈ L then 2 else 0) ≤
          (clean G W K u x).card + (if x ∈ A then 10 else 0) := by
      by_cases h : x ∈ A
      · rw [if_pos h]
        have z := twoBanks G rank ns cap kw ck two (included G h) ur ((nbMem G).mp h).2
        split
        · rename_i m
          rw [show (nb G (common G W K) x).card = 5 from (mem_filter.mp m).2] at z
          omega
        omega
      rw [if_neg h,Nat.add_zero,freeRow G (fun e => h ((nbMem G).mpr ⟨(mem_erase.mp i).2,e⟩))]
      exact row x i
    have c := sum_le_sum row
    have m := sum_le_sum more
    rw [sum_add_distrib,← sum_filter,← idL,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      card_erase_of_mem ur] at c m
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
      sum_const,smul_eq_mul] at m
    change (R.card-1)*14+(L.erase u).card*2 ≤ C at c
    change (R.card-1)*14+(L.erase u).card*2 ≤ N + A.card * 10 at m
    omega
  omega

theorem flagBound (sys : System G W 5 3 P B₀)
    (all : ∀ T ∈ M, Hit G W K u T)
    {N : Finset (Finset V)} (sub : N ⊆ M)
    (off : ∀ T ∈ N, u ∉ common G W T) :
    4*M.card + N.card ≤ (flags M B₀ u).card := by
  classical
  have row T (i : T ∈ M) : 4 + (if T ∈ N then 1 else 0) ≤ ((B₀ T).erase u).card := by
    have n := sys.count T (all T i).1
    split
    · rename_i t
      have e : u ∉ B₀ T := fun m => off T t (sys.inside T (all T i).1 m)
      rw [erase_eq_of_notMem e,n]
    by_cases j : u ∈ B₀ T
    · rw [card_erase_of_mem j,n]
    rw [erase_eq_of_notMem j,n];decide
  have h := sum_le_sum row
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  unfold flags
  rw [card_sigma]
  omega

theorem rotateMany (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (sys : System G W 5 3 P B₀) :
    ∃ F : Finset (Finset V), 455 ≤ F.card ∧
      ∀ Q ∈ F, Target G W 3 Q ∧ Q ⊆ (W \ K).erase u ∧ ∃ a ∈ K, common G W Q ∩ K = {a} := by
  classical
  obtain ⟨C,w,v⟩ := Trio.gather G kw u
  obtain ⟨N,l,o⟩ := gatherClean G kw u
  let M := C ∪ N
  have m : ∀ T ∈ M, Hit G W K u T := fun T i =>
    (mem_union.mp i).elim (v T) (fun j => (o T j).1)
  have h := (numbers G rank ns cap kw ck two ur).2.2.1
  unfold vol safeCount at h
  rw [w,l] at h
  have t := card_le_card (show C ⊆ M from subset_union_left)
  have z : 910 ≤ (flags M B₀ u).card :=
    le_trans (by omega : 910 ≤ 4*M.card + N.card)
      (flagBound G sys m subset_union_right (fun T i => (o T i).2))
  let F := (flags M B₀ u).image (project K)
  have d := sum_le_sum (s:=F) fun _ i => atMostTwo G sys two ur m i
  rw [sum_const,smul_eq_mul] at d
  rw [card_eq_sum_card_image (project K)] at z
  have h := z.trans d
  refine ⟨F,by omega,?_⟩
  intro Q i
  obtain ⟨q,j,rfl⟩ := mem_image.mp i
  obtain ⟨t,s,_,_,_,_,a,k,e,_⟩ := frame G sys two ur m j
  exact ⟨t,s,a,k,e⟩

theorem window46 (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    {F : Finset (Finset V)} (many : 455 ≤ F.card)
    (all : ∀ Q ∈ F, Target G W 3 Q ∧ Q ⊆ (W \ K).erase u ∧
      ∃ a ∈ K, common G W Q ∩ K = {a}) :
    ∃ S : Finset (Fin 5), S.card = 3 ∧ ∃ M : Finset (Finset V), 46 ≤ M.card ∧
      ∀ Q ∈ M, Target G W 3 Q ∧ Q ⊆ strip W K u f S ∧
        ∃ a ∈ K, common G W Q ∩ K = {a} := by
  classical
  let L := powersetCard 3 (univ : Finset (Fin 5))
  have eq : L.card = 10 := by
    unfold L
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    decide
  have into : (↑F : Set (Finset V)).MapsTo (fun Q => Q.image f) L :=
    fun _ i => mem_powersetCard.mpr ⟨subset_univ _,(bandOf G hf (all _ i).1 (all _ i).2.1).1⟩
  have big : ∃ S ∈ L, 46 ≤ (F.filter fun Q => Q.image f = S).card := by
    by_contra! bad
    have n := sum_le_sum (s:=L) fun _ i => Nat.le_of_lt_succ (bad _ i)
    rw [← card_eq_sum_card_fiberwise into,sum_const,smul_eq_mul,eq] at n
    omega
  obtain ⟨S,j,r⟩ := big
  refine ⟨S,(mem_powersetCard.mp j).2,_,r,?_⟩
  intro Q i
  obtain ⟨m,e⟩ := mem_filter.mp i
  obtain ⟨t,p,l⟩ := all Q m
  exact ⟨t,by rw [← e];exact (bandOf G hf t p).2,l⟩

/-- The rank-three and rank-five domains are complementary. -/
theorem sameSide (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (sys : System G W 5 3 P B₀) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ S : Finset (Fin 5), S.card = 3 ∧ ∃ a ∈ K, ∃ M : Finset (Finset V),
      23 ≤ M.card ∧ Side G W K u f S a M := by
  classical
  obtain ⟨F,m,j⟩ := rotateMany G rank ns cap kw ck two ur sys
  obtain ⟨S,n,M,b,p⟩ := window46 G hf m j
  have : Nonempty V := ⟨u⟩
  choose! h d e using fun Q (m : Q ∈ M) => (p Q m).2.2
  have into : (↑M : Set (Finset V)).MapsTo h K := fun _ m => d _ m
  have large : ∃ a ∈ K, 23 ≤ (M.filter fun Q => h Q = a).card := by
    by_contra! bad
    have l := sum_le_sum (s:=K) fun _ i => Nat.le_of_lt_succ (bad _ i)
    rw [← card_eq_sum_card_fiberwise into,sum_const,smul_eq_mul,two] at l
    omega
  obtain ⟨a,i,m⟩ := large
  refine ⟨S,n,a,i,_,m,?_⟩
  intro Q j
  obtain ⟨z,v⟩ := mem_filter.mp j
  exact ⟨(p Q z).1,(p Q z).2.1,by rw [e Q z,v]⟩


open E628.Spread E628.Coherent E628.Plateau E628.Mixed E628.Global E628.Shared E628.Fibre
section Costs
variable {L J : Finset (Finset V)} {h : V}
variable (d : Scene G W h b u f S L)
include d in
theorem scaled (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (fl : Floor G W (common G W {h,b}).card) (big : 22 ≤ L.card)
    (j : J ⊆ L) (tr : ∀ Q ∈ J, Boost G W h b u f S L Q) :
    504 ≤ subtotal G W {h,b} u f ∧ subtotal G W {h,b} u f ≤ score G W {h,b} u f ∧
    4*L.card + 3 * J.card ≤ total G W h L ∧
    3*L.card + 2 * J.card ≤ reserve G W h b u f S L ∧
    3*L.card + 2 * J.card ≤ reserve G W h u b f S L ∧
    2*L.card + J.card ≤ refuge G W h b u f S L ∧
    ∀ I ⊆ L, ∀ p : ℤ, 1 ≤ p →
      need I + (multiple G W h I).card ≤ top I (domain G W h b u f S L I) 4 p := by
  obtain ⟨x,y,_⟩ := Mixed.simultaneous G d rank ns fl big
  obtain ⟨P,F,w⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  have ok := ready G d rank (fun Q i => ⟨_, truePass G w d.cap (d.sd Q i).1⟩)
  obtain ⟨_,_,_,z⟩ := coherent G d ok
  obtain ⟨t,a,b,c⟩ := stronger G d ok
  have k := card_le_card (show J ⊆ multiple G W h L from fun Q q => mem_filter.mpr ⟨j q,more G d rank ok (j q) (tr Q q)⟩)
  exact ⟨x,y,by omega,by omega,by omega,by omega,z⟩



include d in
theorem blocked (rank : rk G W = 8) (j : J ⊆ L)
    (tr : ∀ Q ∈ J, Boost G W h b u f S L Q)
    (low : ceilingSum G W h b u f S L (powersetCard 3 (region G W h L)) < 4*L.card + 3*J.card ∨
      ceilingSum G W h b u f S L (quiet G W h b u f S L) < 3*L.card + 2*J.card ∨
      ceilingSum G W h b u f S L
        (quiet G W h b u f S L ∩ quiet G W h u b f S L) < 2*L.card + J.card) :
    ∃ Q ∈ L, ¬ (feasible G W Q).Nonempty := by
  by_contra! ok
  have r := ready G d rank ok
  obtain ⟨t,a₁,_,c⟩ := stronger G d r
  have k := card_le_card (show J ⊆ multiple G W h L from fun Q q =>
    mem_filter.mpr ⟨j q,more G d rank r (j q) (tr Q q)⟩)
  have v : quiet G W h b u f S L ⊆ powersetCard 3 (region G W h L) := filter_subset _ _
  rcases low with a|a|a
  · exact (not_lt_of_ge (show 4*L.card + 3*J.card ≤ total G W h L by omega))
      (lt_of_le_of_lt (Mixed.upper G d (Subset.refl _)) a)
  · exact (not_lt_of_ge (show 3*L.card + 2*J.card ≤ reserve G W h b u f S L by omega))
      (lt_of_le_of_lt (Mixed.upper G d v) a)
  exact (not_lt_of_ge (show 2*L.card + J.card ≤ refuge G W h b u f S L by omega))
    (lt_of_le_of_lt (Mixed.upper G d (inter_subset_left.trans v)) a)
end Costs

theorem fullFrame (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (ur : u ∈ K) (all : ∀ T ∈ M, Hit G W K u T)
    {l : Σ _ : Finset V, V} (i : l ∈ flags M B₀ u) :
    let Q := Turn.project K l
    Target G W 3 Q ∧ Q ⊆ (W \ K).erase u ∧
    ∃ x ∈ Q ∩ common G W K, ∃ y ∈ Q \ common G W K, ∃ a ∈ K,
      common G W Q ∩ K = {a} ∧ l.1 = {x,y,a} ∧ Q = {l.2,x,y} ∧ l.2 ∉ l.1 := by
  obtain ⟨t,k⟩ := mem_sigma.mp i
  obtain ⟨zu,zb⟩ := mem_erase.mp k
  have h := all l.1 t
  obtain ⟨x,m,y,yy,a,ak,_,_,_,e⟩ := h.2
  have at' : a ∈ l.1 := by rw [e];simp
  have zt := sys.inside l.1 h.1 zb
  have zn := (mem_sdiff.mp ((commonMem G).mp zt).1).2
  obtain ⟨_,q,o,_⟩ := Turn.switched G two h zt at' ak
  obtain ⟨xu,xr⟩ := mem_erase.mp m
  have xj := ((commonMem G).mp xr).1
  have yj : y ∈ (W \ K).erase u := mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp (mem_sdiff.mp yy).1).2 (e.symm ▸ ur),(mem_sdiff.mp yy).1⟩
  have xk := (mem_sdiff.mp xj).2
  have yk := (mem_sdiff.mp (mem_erase.mp yj).2).2
  have d : l.1 \ K = {x,y} := by
    ext w
    rw [e]
    simp only [mem_sdiff,mem_insert,mem_singleton]
    constructor
    · exact fun r => (r.1).imp_right fun z => z.resolve_right (fun v => r.2 (v.symm ▸ ak))
    rintro (rfl|rfl) <;> simp [xk,yk]
  have eq : Turn.project K l = {l.2,x,y} := by rw [Turn.project,rotate,d]
  refine ⟨q,?_,x,mem_inter.mpr ⟨?_,xr⟩,y,mem_sdiff.mpr ⟨?_,(mem_sdiff.mp yy).2⟩,a,ak,o,e,eq,zn⟩
  · rw [eq]
    exact insert_subset (mem_erase.mpr ⟨zu,offBase G h two zt⟩)
      (insert_subset (mem_erase.mpr ⟨xu,xj⟩) (singleton_subset_iff.mpr yj))
  · rw [eq];simp
  rw [eq];simp

theorem fullTwo (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (ur : u ∈ K) (all : ∀ T ∈ M, Hit G W K u T)
    (hit : Q ∈ (flags M B₀ u).image (Turn.project K)) :
    ((flags M B₀ u).filter fun l => Turn.project K l = Q).card ≤ 2 := by
  classical
  obtain ⟨o,i,q⟩ := mem_image.mp hit
  have sz := (fullFrame G sys two ur all i).1.2.2
  rw [q] at sz
  let R := common G W K
  let F := (flags M B₀ u).filter fun l => Turn.project K l = Q
  have one : ∀ l ∈ F, ∃ p ∈ (Q ∩ R) ×ˢ (Q \ R),
      ∃ a, common G W Q ∩ K = {a} ∧ l.1 = {p.1,p.2,a} ∧
        Q = {l.2,p.1,p.2} ∧ l.2 ∉ l.1 := by
    intro l m
    obtain ⟨j,e⟩ := mem_filter.mp m
    have h := (fullFrame G sys two ur all j).2.2
    rw [e] at h
    obtain ⟨x,xq,y,yq,a,_,v⟩ := h
    exact ⟨(x,y),mem_product.mpr ⟨xq,yq⟩,a,v⟩
  have : Nonempty V := ⟨o.2⟩
  choose! p mp h using one
  apply le_trans _ (crossPairs Q R sz)
  apply card_le_card_of_injOn p
  · exact mp
  intro l m t j eq
  obtain ⟨a,c,r,d,n⟩ := h l m
  obtain ⟨b,w,v,g,_⟩ := h t j
  have ab : a = b := singleton_inj.mp (c.symm.trans w)
  have e : l.1 = t.1 := by rw [r,v,eq,ab]
  have k : l.2 ∈ Q := by rw [d];simp
  rw [g,← eq] at k
  have b' : l.2 = t.2 := (mem_insert.mp k).resolve_right (fun i => n
    (by rw [r];simp only [mem_insert,mem_singleton] at i ⊢;tauto))
  exact Sigma.ext e (heq_of_eq b')


theorem wholeMass (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) :
    208 ≤ vol G K (common G W K) (far G W K) := by
  classical
  let R := common G W K
  let L := lows G R
  obtain ⟨sz,h,t,p⟩ := minimumLink G rank ns cap kw ck two ur
  change 14 ≤ R.card at sz
  have d : L = R.filter (fun x => x ∈ L) := by
    ext x
    simp only [L,lows,mem_filter]
    tauto
  have row (x) (i : x ∈ R) :
      14 + (if x ∈ L then 2 else 0) ≤ (aligned G K (far G W K) x).card := by
    split
    · rename_i m
      exact bothSixteen G rank ns cap kw ck two i (mem_filter.mp m).2
    exact bothFourteen G rank ns cap kw ck two i
  have total := sum_le_sum row
  rw [sum_add_distrib,← sum_filter,← d,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at total
  change 208 ≤ vol G K R (far G W K)
  unfold vol
  by_cases eq : R.card = 14
  · have big : 6 ≤ L.card := sixLow G h t p eq
    omega
  omega

def Return (W K : Finset V) (F : Finset V → Finset V) (Q : Finset V) : Prop :=
  Q ⊆ W \ K ∧ ∃ x ∈ Q ∩ common G W K, ∃ y ∈ Q \ common G W K,
    ∃ a ∈ K, common G W Q ∩ K = {a} ∧ ∃ z ∈ F {x,y,a}, Q = {z,x,y}

noncomputable def pool (W K : Finset V) (F : Finset V → Finset V) := by
  classical
  exact (triangles G W).filter (Return G W K F)

theorem whole (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (sys : System G W 5 3 P B₀) :
    520 ≤ (pool G W K B₀).card := by
  classical
  obtain ⟨v,vk⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨M,j,m⟩ := Trio.gather G kw v
  rw [erase_eq_of_notMem (fun i => (mem_sdiff.mp ((commonMem G).mp i).1).2 vk)] at j
  have b := wholeMass G rank ns cap kw ck two ur
  unfold vol at b
  rw [j] at b
  have n := flagBound G sys m (Subset.refl M) (fun _ i l =>
    (mem_sdiff.mp (offBase G (m _ i) two l)).2 vk)
  let F := (flags M B₀ v).image (Turn.project K)
  have d := sum_le_sum (s:=F) fun _ i => fullTwo G sys two vk m i
  rw [sum_const,smul_eq_mul] at d
  rw [card_eq_sum_card_image (Turn.project K)] at n
  have h := n.trans d
  have sub : F ⊆ pool G W K B₀ := by
    intro Q i
    obtain ⟨l,k,rfl⟩ := mem_image.mp i
    obtain ⟨t,s,x,o,y,c,a,ak,e,eq,r,_⟩ := fullFrame G sys two vk m k
    apply mem_filter.mpr
    refine ⟨(triangleMem G).mpr t,s.trans (erase_subset _ _),x,o,y,c,a,ak,e,l.2,?_,r⟩
    rw [← eq]
    exact (mem_erase.mp (mem_sigma.mp k).2).2
  exact le_trans (by omega : 520 ≤ F.card) (card_le_card sub)

theorem simultaneousPools (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (bases : ∀ K ∈ M, Target G W 2 K ∧ (common G W K).Nonempty)
    (sys : System G W 5 3 P B₀) :
    520*M.card ≤ ∑ Q ∈ triangles G W, (M.filter fun K => Q ∈ pool G W K B₀).card := by
  classical
  have row (K) (i : K ∈ M) :
      520 ≤ ∑ Q ∈ triangles G W, if Q ∈ pool G W K B₀ then 1 else 0 := by
    obtain ⟨⟨kw,ck,two⟩,u,ur⟩ := bases K i
    have sub : pool G W K B₀ ⊆ triangles G W := filter_subset _ _
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul,mul_one]
    exact whole G rank ns cap kw ck two ur sys
  have tot := sum_le_sum row
  rw [sum_const,smul_eq_mul,mul_comm,sum_comm] at tot
  apply tot.trans
  exact sum_le_sum fun Q _ => by rw [← sum_filter,sum_const,smul_eq_mul,mul_one]

noncomputable def outlets (W Q : Finset V) (F : Finset V → Finset V) := by
  classical
  exact (common G W Q ×ˢ mixed G W Q).filter fun p =>
    G.Adj p.1 p.2 ∧ ∃ x ∈ Q, G.Adj p.2 x ∧ ∃ y ∈ Q, ¬ G.Adj p.2 y ∧
      ∃ z ∈ F {x,y,p.1}, Q = {z,x,y}

theorem outletMem {p : V × V} :
    p ∈ outlets G W Q B₀ ↔ (p.1 ∈ common G W Q ∧ p.2 ∈ mixed G W Q) ∧
    G.Adj p.1 p.2 ∧ ∃ x ∈ Q, G.Adj p.2 x ∧ ∃ y ∈ Q, ¬ G.Adj p.2 y ∧
      ∃ z ∈ B₀ {x,y,p.1}, Q = {z,x,y} := by
  classical
  simp only [outlets,mem_filter,mem_product]

theorem recoverBase (base : Target G W 2 K) (r : Return G W K B₀ Q) :
    ∃ p ∈ outlets G W Q B₀, ({p.1,p.2} : Finset V) = K := by
  classical
  obtain ⟨qw,x,i,y,j,a,ak,e,z,m,eq⟩ := r
  obtain ⟨xq,xr⟩ := mem_inter.mp i
  obtain ⟨yq,yn⟩ := mem_sdiff.mp j
  have aq : a ∈ common G W Q := (mem_inter.mp (show a ∈ common G W Q ∩ K by simp [e])).1
  have pair : ∃ b, a ≠ b ∧ K = {a,b} := by
    obtain ⟨l,h,n,d⟩ := card_eq_two.mp base.2.2
    rw [d] at ak ⊢
    rcases mem_insert.mp ak with rfl|j'
    · exact ⟨h,n,rfl⟩
    rw [mem_singleton.mp j']
    exact ⟨l,n.symm,pair_comm _ _⟩
  obtain ⟨b,ne,k⟩ := pair
  have bk : b ∈ K := by rw [k];simp
  have bx := (((commonMem G).mp xr).2 b bk).symm
  have by' : ¬ G.Adj b y := by
    intro ad
    apply yn
    refine (commonMem G).mpr ⟨qw yq,?_⟩
    rw [k]
    intro t l
    rcases mem_insert.mp l with rfl|l'
    · exact (((commonMem G).mp aq).2 y yq).symm
    rw [mem_singleton.mp l'];exact ad.symm
  have bm : b ∈ mixed G W Q := (Shared.splitMem G).mpr ⟨mem_sdiff.mpr
    ⟨base.1 bk,fun l => (mem_sdiff.mp (qw l)).2 bk⟩,⟨x,xq,bx⟩,y,yq,by'⟩
  exact ⟨(a,b),(outletMem G).mpr ⟨⟨aq,bm⟩,base.2.1 ak bk ne,
    x,xq,bx,y,yq,by',z,m,eq⟩,k.symm⟩

theorem capacity (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (bases : ∀ K ∈ M, Target G W 2 K ∧ (common G W K).Nonempty)
    (sys : System G W 5 3 P B₀) :
    520*M.card ≤ ∑ Q ∈ triangles G W,
      ((outlets G W Q B₀).filter fun p => ({p.1,p.2} : Finset V) ∈ M).card := by
  classical
  apply (simultaneousPools G rank ns cap bases sys).trans
  apply sum_le_sum
  intro Q _
  let D := (outlets G W Q B₀).filter fun p => ({p.1,p.2} : Finset V) ∈ M
  apply le_trans _ (card_image_le (s:=D) (f:=fun p => ({p.1,p.2} : Finset V)))
  apply card_le_card
  intro K i
  obtain ⟨km,r⟩ := mem_filter.mp i
  obtain ⟨p,v,e⟩ := recoverBase G (bases K km).1 (mem_filter.mp r).2
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨v,e.symm ▸ km⟩,e⟩

theorem saturated (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (sys : System G W 5 3 P B₀) (q : Target G W 3 Q) :
    Stable G (common G W Q) ∧ B₀ Q ∈ feasible G W Q ∧ TraceOK G W Q (B₀ Q) ∧
    common G W (B₀ Q) = Q ∧ Distances G W Q (B₀ Q) ∧
    (∀ T, Target G W 3 T → (T \ Q).card ≤ (B₀ Q \ B₀ T).card) ∧
    (∀ x ∈ B₀ Q, ∀ y ∈ B₀ Q, y ≠ x →
      Fibre.Link G W Q (fibre G W Q x (P Q)) (fibre G W Q y (P Q))) ∧
    ∀ z ∈ common G W Q, let D := insert z Q
      (∀ x ∈ D, Target G W 3 (D.erase x) ∧ 4 ≤ (B₀ (D.erase x) \ D).card) ∧
      ∀ x y : V, x ≠ y → Disjoint (common G W (D.erase x) \ D)
        (common G W (D.erase y) \ D) := by
  have tr : TraceOK G W Q (B₀ Q) := fun _ i => traceCost G sys q i
  refine ⟨Ink.stable G q.1 q.2.1 q.2.2 cap,truePass G sys cap q,tr,
    (Sync.simultaneous G sys q q).1,costDistances G tr (sys.count Q q),
    fun _ t => (Sync.simultaneous G sys q t).2,?_,?_⟩
  · intro x i y j ne
    exact pairLink G rank q cap ⟨sys.proper _ q,(sys.size _ q).le⟩
      (sys.inside _ q i) (sys.inside _ q j) (fun e => ne (Sync.inject G sys q j i e))
  intro z i D
  have t := Turn.complete G q i
  exact ⟨fun _ m => ⟨(facet G sys cap t m).1,(facet G sys cap t m).2.2.1⟩,
    fun _ _ n => Turn.apart G t n cap⟩

theorem jointSide (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (base : Target G W 2 K) (ur : u ∈ common G W K)
    (fl : Floor G W (common G W K).card) (sys : System G W 5 3 P B₀)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    504 ≤ subtotal G W K u f ∧ subtotal G W K u f ≤ score G W K u f ∧
    ∃ S : Finset (Fin 5), ∃ a b : V, K = {a,b} ∧ ∃ L : Finset (Finset V),
      23 ≤ L.card ∧ Scene G W a b u f S L := by
  obtain ⟨l,r⟩ := filtered504 G rank ns cap base fl ur hf
  obtain ⟨S,n,a,ak,L,m,v⟩ := sameSide G rank ns cap base.1 base.2.1 base.2.2 ur sys hf
  obtain ⟨p,q,_,e⟩ := card_eq_two.mp base.2.2
  have alt : ∃ b, K = {a,b} := by
    rw [e] at ak ⊢
    rcases mem_insert.mp ak with rfl|h'
    · exact ⟨q,rfl⟩
    rw [mem_singleton.mp h']
    exact ⟨p,pair_comm _ _⟩
  obtain ⟨b,eq⟩ := alt
  refine ⟨l,r,S,a,b,eq,L,m,?_⟩
  rw [eq] at base ur hf v
  exact ⟨cap,base,ur,hf,v,n⟩

theorem switchEdge (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (sys : System G W 5 3 P B₀)
    (a : x ∈ W) (c : y ∈ W) (e : G.Adj x y) (i : z ∈ W)
    (m : G.Adj x z) (n : G.Adj y z) :
    520 ≤ (pool G W {x,y} B₀).card ∧
      ∃ F : Finset (Finset V), 455 ≤ F.card ∧
      ∀ Q ∈ F, Target G W 3 Q ∧ Q ⊆ (W \ {x,y}).erase z ∧
        ∃ t ∈ ({x,y} : Finset V), common G W Q ∩ {x,y} = {t} := by
  have kw : ({x,y} : Finset V) ⊆ W := insert_subset a (singleton_subset_iff.mpr c)
  have ck := EdgeHull.pair G e
  have two := card_pair e.ne
  have k : z ∈ common G W {x,y} := by
    rw [commonMem]
    refine ⟨mem_sdiff.mpr ⟨i,by simp [m.ne.symm,n.ne.symm]⟩,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro v (rfl|rfl)
    · exact m.symm
    · exact n.symm
  exact ⟨whole G rank ns cap kw ck two k sys,rotateMany G rank ns cap kw ck two k sys⟩
#print axioms cleanMem
#print axioms twoOutside
#print axioms oneBank
#print axioms twoBanks
#print axioms gatherClean
#print axioms freeRow
#print axioms formula
#print axioms numbers
#print axioms flagBound
#print axioms rotateMany
#print axioms window46
#print axioms sameSide
#print axioms scaled
#print axioms blocked
#print axioms fullFrame
#print axioms fullTwo
#print axioms wholeMass
#print axioms whole
#print axioms simultaneousPools
#print axioms outletMem
#print axioms recoverBase
#print axioms capacity
#print axioms saturated
#print axioms jointSide
#print axioms switchEdge
end E628.Saturate
