import RotationGain
/- Erdős 628 P74. Rafael Jerônimo (@rafajero) with Codex.
   Adaptations of SyncSide, TurnSides, TurnMass, TrioHits, TurnFlags, TurnWindows,
   SieveEnd, CommonCovers and FibreCuts in the partial (6,3) branch. -/
namespace E628.AllTurns
open E628.Saturate
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Sieve
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K R Y D A B T Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

omit [Fintype V] in
theorem seven (n : B.card = 7) (pos : ∀ y ∈ B, 1 ≤ (nb G B y).card)
    (pair : ∀ y ∈ B, ∀ z ∈ B, G.Adj y z → 4 ≤ (nb G B y).card + (nb G B z).card) :
    12 ≤ ∑ y ∈ B, (nb G B y).card := by
  classical
  obtain ⟨k,e⟩ := parity G B
  by_contra! low
  have one : ∃ y ∈ B, (nb G B y).card < 2 := by
    by_contra! h
    have t := sum_le_sum h
    rw [sum_const,smul_eq_mul] at t
    omega
  obtain ⟨y,i,p⟩ := one
  obtain ⟨x,m⟩ := card_pos.mp (pos y i)
  obtain ⟨j,yx⟩ := (nbMem G).mp m
  have big := pair y i x j yx
  let D := B.erase x
  have size : D.card = 6 := by unfold D;rw [card_erase_of_mem j,n]
  have tot := sum_erase_add _ (fun z => (nb G B z).card) j
  change (∑ z ∈ D, (nb G B z).card) + _ = _ at tot
  have small (z) (l : z ∈ D) : (nb G B z).card ≤ 2 := by
    have t := sum_le_sum (s:=D.erase z) fun w r =>
      pos w (mem_erase.mp (mem_erase.mp r).2).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem l] at t
    have := sum_erase_add _ (fun w => (nb G B w).card) l
    omega
  have row (z) (l : z ∈ D) :
      2 ≤ (nb G B z).card + if z ∈ nb G B x then 1 else 0 := by
    have r := (mem_erase.mp l).2
    have o := pos z r
    split
    · omega
    rename_i a
    obtain ⟨w,mw⟩ := card_pos.mp o
    obtain ⟨wr,zw⟩ := (nbMem G).mp mw
    have wx : w ≠ x := by
      rintro rfl
      exact a ((nbMem G).mpr ⟨r,zw.symm⟩)
    have := small w (mem_erase.mpr ⟨wx,wr⟩)
    have := pair z r w wr zw
    omega
  have s : nb G B x ⊆ D := fun _ i => mem_erase.mpr
    ⟨((nbMem G).mp i).2.ne.symm,included G i⟩
  have h := sum_le_sum row
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr s,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  omega

noncomputable def bank (Z : Finset V) (b : V) := (Z \ nb G Z b).erase b

omit [Fintype V] in
theorem bankMem : y ∈ bank G Z b ↔ y ≠ b ∧ y ∈ Z ∧ ¬ G.Adj b y := by
  simp only [bank,mem_erase,mem_sdiff,nbMem]
  tauto

omit [Fintype V] in
theorem bankSize (i : b ∈ Z) :
    (bank G Z b).card + (nb G Z b).card + 1 = Z.card := by
  have t : b ∈ Z \ nb G Z b := mem_sdiff.mpr ⟨i,fun h => ((nbMem G).mp h).2.ne rfl⟩
  have j := card_pos.mpr ⟨b,t⟩
  unfold bank
  rw [card_erase_of_mem t,card_sdiff_of_subset (included G)]
  rw [card_sdiff_of_subset (included G)] at j
  omega

omit [Fintype V] in
theorem bankEdges (rich : Rich G Z 6) (thin : Thin G Z) (bz : b ∈ Z)
    (n : Z.card = 14) (d : (nb G Z b).card = 6) :
    12 ≤ ∑ y ∈ bank G Z b, (nb G (bank G Z b) y).card := by
  let B := bank G Z b
  let A := nb G Z b
  have size := bankSize G bz
  apply seven G (by omega)
  · intro y i
    obtain ⟨ne,r,_⟩ := (bankMem G).mp i
    obtain ⟨z,j,k⟩ := (rich y r).2 b bz ne.symm
    obtain ⟨zr,yz⟩ := (nbMem G).mp j
    exact card_pos.mpr ⟨z,(nbMem G).mpr ⟨(bankMem G).mpr
      ⟨fun e => ((bankMem G).mp i).2.2 (e ▸ yz.symm),zr,k⟩,yz⟩⟩
  have row (y) (i : y ∈ B) : 5 ≤ (nb G A y).card + (nb G B y).card := by
    have sub : nb G Z y ⊆ nb G A y ∪ nb G B y := by
      intro z m
      obtain ⟨r,yz⟩ := (nbMem G).mp m
      by_cases a : G.Adj b z
      · exact mem_union_left _ ((nbMem G).mpr ⟨(nbMem G).mpr ⟨r,a⟩,yz⟩)
      exact mem_union_right _ ((nbMem G).mpr ⟨(bankMem G).mpr
        ⟨fun e => ((bankMem G).mp i).2.2 (e ▸ yz.symm),r,a⟩,yz⟩)
    exact le_trans (rich y ((bankMem G).mp i).2.1).1
      ((card_le_card sub).trans (card_union_le _ _))
  intro y i z j yz
  have sep : Disjoint (nb G A y) (nb G A z) := disjoint_left.mpr fun t u v =>
    thin y ((bankMem G).mp i).2.1 z ((bankMem G).mp j).2.1 t (included G (included G u))
      yz ((nbMem G).mp u).2 ((nbMem G).mp v).2
  have h := card_le_card (union_subset (included G) (included G) : nb G A y ∪ nb G A z ⊆ A)
  rw [card_union_of_disjoint sep] at h
  have := row y i
  have := row z j
  change A.card = 6 at d
  change 4 ≤ (nb G B y).card + (nb G B z).card
  omega

omit [Fintype V] in
theorem balance (thin : Thin G Z) (bz : b ∈ Z) :
    (∑ y ∈ Z, (nb G Z y).card) + (∑ y ∈ bank G Z b, (nb G (bank G Z b) y).card) =
    2*(∑ y ∈ bank G Z b, (nb G Z y).card) + 2*(nb G Z b).card := by
  let A := nb G Z b
  let D := Z \ A
  have sub : A ⊆ Z := included G
  have i : b ∈ D := mem_sdiff.mpr ⟨bz,fun j => ((nbMem G).mp j).2.ne rfl⟩
  have split (y) : (nb G Z y).card = (nb G D y).card + (nb G A y).card := by
    have eq : nb G D y = nb G Z y \ nb G A y := by
      ext z
      simp only [D,nbMem,mem_sdiff];tauto
    have s : nb G A y ⊆ nb G Z y := fun _ j => (nbMem G).mpr
      ⟨sub (included G j),((nbMem G).mp j).2⟩
    rw [eq,card_sdiff_of_subset s];have := card_le_card s;omega
  have a (y) (j : y ∈ A) : (nb G Z y).card = (nb G D y).card := by
    have e : nb G A y = ∅ := eq_empty_iff_forall_notMem.mpr fun _ m =>
      disjoint_left.mp (ShortSide.apart G thin bz (sub j) ((nbMem G).mp j).2)
        (included G m) ((nbMem G).mpr ⟨sub (included G m),((nbMem G).mp m).2⟩)
    rw [split,e,card_empty,Nat.add_zero]
  have z := sum_sdiff sub (f:=fun y => (nb G Z y).card)
  have p := sum_congr (s₁:=D) rfl fun y _ => split y
  rw [sum_add_distrib,Link.incidences G D A] at p
  rw [sum_congr rfl a] at z
  have e : nb G D b = ∅ := eq_empty_iff_forall_notMem.mpr fun _ j =>
    (mem_sdiff.mp (included G j)).2 ((nbMem G).mpr
      ⟨(mem_sdiff.mp (included G j)).1,((nbMem G).mp j).2⟩)
  have r := sum_erase_add _ (fun y => (nb G Z y).card) i
  have t := sum_erase_add _ (fun y => (nb G D y).card) i
  rw [e,card_empty] at t
  have same (y) (j : y ∈ D.erase b) : nb G (D.erase b) y = nb G D y := by
    ext x
    have by' := ((bankMem G).mp j).2.2
    simp only [nbMem,mem_erase]
    exact ⟨fun k => ⟨k.1.2,k.2⟩,fun k => ⟨⟨fun eq => by' (eq ▸ k.2.symm),k.1⟩,k.2⟩⟩
  change (∑ y ∈ Z, (nb G Z y).card) + (∑ y ∈ D.erase b, (nb G (D.erase b) y).card) =
    2*(∑ y ∈ D.erase b, (nb G Z y).card) + 2*(nb G Z b).card
  rw [sum_congr rfl (fun y j => congrArg Finset.card (same y j))]
  unfold D at *
  omega

omit [Fintype V] in
theorem credit (rich : Rich G Z 6) (thin : Thin G Z) (bz : b ∈ Z)
    (n : Z.card = 14) (d : (nb G Z b).card = 6) :
    14 ≤ (lows G Z).card + 2 * ∑ y ∈ bank G Z b, ((nb G Z y).card-5) := by
  classical
  have e := bankEdges G rich thin bz n d
  have t := balance G thin bz
  have p := bankSize G bz
  have a := sum_congr (s₁:=Z) rfl (fun y (i : y ∈ Z) =>
    show (nb G Z y).card + (if (nb G Z y).card = 5 then 1 else 0) = 6 by
      have := (rich y i).1
      have := Sync.eight G rich thin i n.ge
      split <;> omega)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at a
  have r := sum_congr (s₁:=bank G Z b) rfl fun y (i : y ∈ bank G Z b) =>
    Nat.sub_add_cancel (show 5 ≤ (nb G Z y).card from (rich y ((bankMem G).mp i).2.1).1)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at r
  unfold lows
  omega

def Best (W K : Finset V) := Base G W K ∧ Floor G W (common G W K).card ∧
  ∀ J, Base G W J → (common G W K).card = (common G W J).card →
    (lows G (common G W J)).card ≤ (lows G (common G W K)).card

theorem best (b : Base G W K) : ∃ L, Best G W L := by
  classical
  obtain ⟨T,h,f⟩ := Trio.pivot G b
  let S := W.powerset.filter fun J => Base G W J ∧ (common G W T).card = (common G W J).card
  have i : T ∈ S := mem_filter.mpr ⟨mem_powerset.mpr h.1.1,h,rfl⟩
  obtain ⟨L,m,g⟩ := exists_max_image S (fun J => (lows G (common G W J)).card) ⟨T,i⟩
  obtain ⟨a,e⟩ := (mem_filter.mp m).2
  exact ⟨L,a,e ▸ f,fun J j u => g J (mem_filter.mpr ⟨mem_powerset.mpr j.1.1,j,e.trans u⟩)⟩

def price (r l d : ℕ) : ℕ :=
  if r = 14 then (70-l) + (if d=5 then l-6 else 0)
  else if r = 15 then (if l ≤ 3 then 64 else 56 + (if d=5 then 16 else 0))
  else 56

noncomputable def mass (Z : Finset V) (b : V) :=
  ∑ y ∈ bank G Z b, (4 + ((nb G Z y).card - 5))

omit [Fintype V] in
theorem value (rich : Rich G Z 6) (thin : Thin G Z) (bz : b ∈ Z)
    {r l : ℕ} (_n : 14 ≤ r) (_le : l ≤ r) (ord : r ≤ Z.card)
    (tie : r = Z.card → (lows G Z).card ≤ l) (lo : r = 14 → 6 ≤ l)
    (d : (nb G Z b).card + 8 ≤ r) :
    price r l (nb G Z b).card ≤ 2 * mass G Z b := by
  classical
  have z := bankSize G bz
  have m := (rich b bz).1
  unfold price mass
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  by_cases a : r = 14
  · rw [if_pos a]
    have := lo a
    by_cases h : (nb G Z b).card = 5
    · rw [if_pos h];omega
    rw [if_neg h]
    by_cases eq : r = Z.card
    · have := tie eq
      have := credit G rich thin bz (by omega) (by omega)
      omega
    omega
  rw [if_neg a]
  by_cases k : r = 15
  · rw [if_pos k]
    by_cases few : l ≤ 3
    · rw [if_pos few]
      by_cases eq : r = Z.card
      · have c := tie eq
        let B := bank G Z b
        let L := lows G Z
        have row (y) (i : y ∈ B) :
            1 ≤ ((nb G Z y).card-5) + if y ∈ L then 1 else 0 := by
          have r' := ((bankMem G).mp i).2.1
          have := (rich y r').1
          split
          · omega
          rename_i bad
          have : (nb G Z y).card ≠ 5 := fun e => bad (mem_filter.mpr ⟨r',e⟩)
          omega
        have v := sum_le_sum row
        rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,
          smul_eq_mul,smul_eq_mul] at v
        have u := card_le_card (inter_subset_right (s₁:=B) (s₂:=L))
        unfold L B at *
        omega
      omega
    rw [if_neg few]
    split <;> omega
  rw [if_neg k];omega

noncomputable def cost (W T : Finset V) := 4 + ((common G W T).card - 5)

theorem nbPair :
    nb G (common G W {a,x}) b = nb G (common G W {a,b}) x := by
  ext y
  simp only [nbMem,commonMem,mem_sdiff,mem_insert,mem_singleton,not_or]
  constructor
  · rintro ⟨⟨⟨yw,ya,_⟩,q⟩,by'⟩
    exact ⟨⟨⟨yw,ya,by'.ne.symm⟩,by simp [q a (by simp),by'.symm]⟩,(q x (by simp)).symm⟩
  rintro ⟨⟨⟨yw,ya,_⟩,q⟩,xy⟩
  exact ⟨⟨⟨yw,ya,xy.ne.symm⟩,by simp [q a (by simp),xy.symm]⟩,(q b (by simp)).symm⟩

theorem triNb : common G W {x,y,a} = nb G (common G W {a,x}) y := by
  ext z
  simp only [nbMem,commonMem,mem_sdiff,mem_insert,mem_singleton,not_or]
  constructor
  · rintro ⟨⟨zw,xn,yn,an'⟩,q⟩
    exact ⟨⟨⟨zw,an',xn⟩,fun t i => q t (by tauto)⟩,(q y (by simp)).symm⟩
  rintro ⟨⟨⟨zw,an',xn⟩,q⟩,e⟩
  refine ⟨⟨zw,xn,e.ne.symm,an'⟩,?_⟩
  rintro t (rfl|rfl|rfl)
  · exact q _ (by simp)
  · exact e.symm
  exact q _ (by simp)
theorem sideValue (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (aw : a ∈ W) (bw : b ∈ W) (ab : G.Adj a b)
    (xr : x ∈ common G W {a,b}) (h : Best G W {a,b}) :
    let R := common G W {a,b}
    price R.card (lows G R).card (nb G R x).card ≤
      2*mass G (common G W {a,x}) b := by
  intro R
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
  obtain ⟨sz,rich,thin,paint⟩ := minimumLink G rank ns cap h.1.1.1 h.1.1.2.1 h.1.1.2.2 xr
  have ord := h.2.1 a aw x hx
  rw [Link.atEdge G hx] at ord
  have alt : Base G W {a,x} :=
    ⟨⟨insert_subset aw (singleton_subset_iff.mpr xw),EdgeHull.pair G ax,card_pair ax.ne⟩,b,bl⟩
  unfold R
  rw [← nbPair G]
  exact value G dat.2.1 dat.2.2.1 bl sz (card_le_card (filter_subset _ _))
    ord (h.2.2 _ alt) (sixLow G rich thin paint)
    (by rw [nbPair G];exact eight G rich thin xr sz)

theorem enter (ax : G.Adj a x) (i : y ∈ bank G (common G W {a,x}) b) :
    y ∈ aligned G {a,b} (far G W {a,b}) x ∧ ¬ G.Adj y b := by
  obtain ⟨ne,m,n⟩ := (bankMem G).mp i
  obtain ⟨j,k⟩ := (commonMem G).mp m
  have ya := k a (by simp)
  exact ⟨(entry G).mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨(mem_sdiff.mp j).1,by simp [ya.ne,ne]⟩,fun q =>
    n (((commonMem G).mp q).2 b (by simp)).symm⟩,(k x (by simp)).symm,
    a,by simp,ax.symm,ya⟩,fun e => n e.symm⟩

theorem rowValue (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (h : Best G W K) (xr : x ∈ common G W K) (c : V → V)
    (ok : ∀ y ∈ aligned G K (far G W K) x, c y ∈ K ∧ G.Adj y (c y)) :
    let R := common G W K
    price R.card (lows G R).card (nb G R x).card ≤
      ∑ y ∈ aligned G K (far G W K) x, cost G W {x,y,c y} := by
  intro R
  unfold R
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp h.1.1.2.2
  have aw := h.1.1.1 (show a ∈ ({a,b}:Finset V) by simp)
  have bw := h.1.1.1 (show b ∈ ({a,b}:Finset V) by simp)
  have ab := h.1.1.2.1 (by simp) (by simp) ne
  have m := sideValue G rank ns cap aw bw ab xr h
  have l := sideValue G rank ns cap bw aw ab.symm (x:=x) (by rwa [pair_comm]) (by rwa [pair_comm])
  rw [pair_comm b a] at l
  let A := bank G (common G W {a,x}) b
  let B := bank G (common G W {b,x}) a
  let Y := aligned G {a,b} (far G W {a,b}) x
  have ax := (((commonMem G).mp xr).2 a (by simp)).symm
  have bx := (((commonMem G).mp xr).2 b (by simp)).symm
  have sa : A ⊆ Y := fun _ i => (enter G ax i).1
  have sb : B ⊆ Y := by unfold Y;rw [pair_comm];exact fun _ i => (enter G bx i).1
  have first (y) (i : y ∈ A) : c y = a :=
    (mem_insert.mp (ok y (sa i)).1).resolve_right fun t =>
      (enter G ax i).2 ((mem_singleton.mp t) ▸ (ok y (sa i)).2)
  have second (y) (i : y ∈ B) : c y = b :=
    mem_singleton.mp ((mem_insert.mp (ok y (sb i)).1).resolve_left fun t =>
      (enter G bx i).2 (t ▸ (ok y (sb i)).2))
  have sep : Disjoint A B := disjoint_left.mpr fun y i j => ne ((first y i).symm.trans (second y j))
  have t := sum_le_sum_of_subset (f:=fun y => cost G W {x,y,c y}) (union_subset sa sb)
  rw [sum_union sep,sum_congr rfl (fun y i => show cost G W {x,y,c y} =
    4 + ((nb G (common G W {a,x}) y).card-5) by rw [first y i,cost,triNb]),
    sum_congr (s₁:=B) rfl (fun y i => show cost G W {x,y,c y} =
    4 + ((nb G (common G W {b,x}) y).card-5) by rw [second y i,cost,triNb])] at t
  change mass G (common G W {a,x}) b + mass G (common G W {b,x}) a ≤ _ at t
  unfold Y at t
  omega

theorem paid (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (h : Best G W K) (u : V) :
  
    ∃ M : Finset (Finset V),
      (∑ x ∈ (common G W K).erase u, price (common G W K).card (lows G (common G W K)).card (nb G (common G W K) x).card) ≤
      ∑ T ∈ M, cost G W T ∧ ∀ T ∈ M, Hit G W K u T := by
  let R := common G W K
  have kw := h.1.1.1
  let D := far G W K
  have dy : D ⊆ far G W K := Subset.refl _
  classical

  have per : ∀ x, ∀ z ∈ aligned G K D x, ∃ a ∈ K, G.Adj x a ∧ G.Adj z a :=
    fun _ _ i => ((entry G).mp i).2.2
  choose! a ak adj using per
  let Z := fun x z => ({x,z,a x z} : Finset V)
  let E := fun x => (aligned G K D x).image (Z x)
  have off (z) (i : z ∈ D) : z ∉ K := (mem_sdiff.mp (mem_sdiff.mp (dy i)).1).2
  have unique (x) (_ : x ∈ R.erase u) (z) (j : z ∈ aligned G K D x)
      (p) (q : p ∈ R) (u : p ∈ Z x z) : p = x := by
    have d := (entry G).mp j
    rcases mem_insert.mp u with e|l
    · exact e
    rcases mem_insert.mp l with rfl|h
    · exact False.elim ((mem_sdiff.mp (dy d.1)).2 q)
    exact False.elim ((mem_sdiff.mp ((commonMem G).mp q).1).2
      ((mem_singleton.mp h).symm ▸ ak x z j))
  have count (x) (j : x ∈ R.erase u) :
      price R.card (lows G R).card (nb G R x).card ≤ ∑ T ∈ E x, cost G W T := by
    unfold E
    rw [sum_image]
    · exact rowValue G rank ns cap h (mem_erase.mp j).2 (a x)
        (fun y i => ⟨ak x y i,(adj x y i).2⟩)
    intro z i w j e
    have m : z ∈ Z x w := by rw [← e]; exact mem_insert_of_mem (mem_insert_self _ _)
    have n := (entry G).mp i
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
  refine ⟨_,(sum_le_sum count).trans (sum_biUnion sep).ge,?_⟩
  intro T ht
  obtain ⟨x,i,m⟩ := mem_biUnion.mp ht
  obtain ⟨z,j,rfl⟩ := mem_image.mp m
  have xr := (mem_erase.mp i).2
  obtain ⟨xw,xk⟩ := mem_sdiff.mp ((commonMem G).mp xr).1
  obtain ⟨zd,xz,_⟩ := (entry G).mp j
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
  exact ⟨h,x,i,z,zd,a x z,k,xz,xa',za,rfl⟩


omit [Fintype V] in
theorem evenLow (h : Rich G R 6) (thin : Thin G R) (n : R.card = 14) :
    ∃ k, (lows G R).card = 2*k := by
  classical
  obtain ⟨k,e⟩ := parity G R
  have step : ∀ t ∈ R, (nb G R t).card + (if (nb G R t).card = 5 then 1 else 0) = 6 := by
    intro t i
    have u := (h t i).1
    have b := Sync.eight G h thin i n.ge
    split <;> omega
  have d := sum_congr (s₁:=R) rfl step
  rw [sum_add_distrib,e,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,n] at d
  unfold lows at *
  exact ⟨42-k,by omega⟩


theorem minimumPrice (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (h : Best G W K) :
    let R := common G W K
    ∃ u ∈ R, 966 ≤
      (∑ x ∈ R.erase u, price R.card (lows G R).card (nb G R x).card) + safeCount G W K u := by
  classical
  intro R
  obtain ⟨⟨kw,ck,two⟩,v,vr⟩ := h.1
  obtain ⟨sz,rich,thin,paint⟩ := minimumLink G rank ns cap kw ck two vr
  change 14 ≤ R.card at sz
  let L := lows G R
  have less : L ⊆ R := filter_subset _ _
  have pick : ∃ u ∈ R, (0 < L.card → u ∈ L) := by
    by_cases e : 0 < L.card
    · obtain ⟨u,i⟩ := card_pos.mp e
      exact ⟨u,less i,fun _ => i⟩
    exact ⟨v,vr,fun i => False.elim (e i)⟩
  obtain ⟨u,ur,pr⟩ := pick
  refine ⟨u,ur,?_⟩
  let N := safeCount G W K u
  let A := nb G R u
  have d : A.card + 8 ≤ R.card := eight G rich thin ur sz
  have sub : A ⊆ R.erase u := fun _ i => mem_erase.mpr
    ⟨((nbMem G).mp i).2.ne.symm,included G i⟩
  have low : (R.card-1)*14+(L.erase u).card*2 ≤ N + A.card * 10 := by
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
    have m := sum_le_sum more
    rw [sum_add_distrib,← sum_filter,← idL,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      card_erase_of_mem ur] at m
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
      sum_const,smul_eq_mul] at m
    exact m
  have idL : L.erase u = (R.erase u).filter (fun x => (nb G R x).card = 5) := by
    ext x
    simp only [L,lows,mem_erase,mem_filter]
    tauto
  have du (i : 0 < L.card) : A.card = 5 := (mem_filter.mp (pr i)).2
  have le := card_le_card less
  unfold price
  change 966 ≤ _ + N
  by_cases eq : R.card = 14
  · have big : 6 ≤ L.card := sixLow G rich thin paint eq
    obtain ⟨k,hk⟩ := evenLow G rich thin eq
    change L.card = 2*k at hk
    have i : 0 < L.card := by omega
    have q := du i
    simp only [if_pos eq]
    rw [sum_add_distrib,← sum_filter,← idL,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      card_erase_of_mem ur,card_erase_of_mem (pr i)]
    rw [card_erase_of_mem (pr i)] at low
    change 966 ≤ (R.card-1)*(70-L.card)+(L.card-1)*(L.card-6)+N
    have t : L.card = 6 ∨ L.card = 8 ∨ L.card = 10 ∨ L.card = 12 ∨ L.card = 14 := by omega
    rcases t with t|t|t|t|t <;> rw [t,eq] <;> omega
  simp only [if_neg eq]
  by_cases m : R.card = 15
  · simp only [if_pos m]
    by_cases e : L.card ≤ 3
    · simp only [show (lows G R).card ≤ 3 from e,if_true]
      rw [sum_const,smul_eq_mul,card_erase_of_mem ur];omega
    have i : 0 < L.card := by omega
    have q := du i
    simp only [if_neg (show ¬ (lows G R).card ≤ 3 from e)]
    rw [sum_add_distrib,← sum_filter,← idL,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      card_erase_of_mem ur,card_erase_of_mem (pr i)]
    rw [card_erase_of_mem (pr i)] at low
    omega
  simp only [if_neg m]
  rw [sum_const,smul_eq_mul,card_erase_of_mem ur]
  omega

theorem identity (sys : System G W 5 3 P B₀) (all : ∀ T ∈ M, Target G W 3 T) (u : V) :
    (flags M (common G W) u).card = 4*M.card +
      (M.filter fun T => u ∉ common G W T).card +
      ∑ T ∈ M, ((common G W T).card-5) := by
  classical
  have row (T) (i : T ∈ M) : ((common G W T).erase u).card =
      4 + (if u ∉ common G W T then 1 else 0) + ((common G W T).card-5) := by
    have t := card_le_card (sys.inside T (all T i))
    rw [sys.count T (all T i)] at t
    by_cases e : u ∈ common G W T
    · rw [card_erase_of_mem e,if_neg (not_not.mpr e)];omega
    rw [erase_eq_of_notMem e,if_pos e];omega
  unfold flags
  rw [card_sigma,sum_congr rfl row,sum_add_distrib,sum_add_distrib,← sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm M.card]

open E628.Global
noncomputable def contacts (W K : Finset V) (u : V) := by
  classical
  exact (triangles G W).filter (Hit G W K u)

theorem hits : T ∈ contacts G W K u ↔ Hit G W K u T := by
  classical
  exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(triangleMem G).mpr h.1,h⟩⟩

theorem manyFlags (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (h : Best G W K) (sys : System G W 5 3 P B₀) :
    ∃ u ∈ common G W K, 966 ≤ (flags (contacts G W K u) (common G W) u).card := by
  classical
  obtain ⟨u,i,big⟩ := minimumPrice G rank ns cap h
  obtain ⟨M,m,k⟩ := paid G rank ns cap h u
  obtain ⟨D,j,p⟩ := gatherClean G h.1.1.1 u
  let C := contacts G W K u
  have t : M ⊆ C := fun T l => (hits G).mpr (k T l)
  have d : D ⊆ C.filter (fun T => u ∉ common G W T) := fun T l =>
    mem_filter.mpr ⟨(hits G).mpr (p T l).1,(p T l).2⟩
  have z := m.trans (sum_le_sum_of_subset t)
  have y : safeCount G W K u ≤ _ := j.le.trans (card_le_card d)
  unfold cost at z
  rw [sum_add_distrib,sum_const,smul_eq_mul] at z
  refine ⟨u,i,?_⟩
  rw [identity G sys (fun _ l => ((hits G).mp l).1)]
  unfold C at *
  omega
theorem geoFrame (two : K.card = 2)
    (ur : u ∈ common G W K) (all : ∀ T ∈ M, Hit G W K u T)
    {l : Σ _ : Finset V, V} (i : l ∈ flags M (common G W) u) :
    let Q := Turn.project K l
    Target G W 3 Q ∧ Q ⊆ (W \ K).erase u ∧
    ∃ x ∈ Q ∩ common G W K, ∃ y ∈ Q \ common G W K, ∃ a ∈ K,
      common G W Q ∩ K = {a} ∧ l.1 = {x,y,a} ∧ Q = {l.2,x,y} ∧ l.2 ∉ l.1 := by
  obtain ⟨t,k⟩ := mem_sigma.mp i
  obtain ⟨zu,zb⟩ := mem_erase.mp k
  have h := all l.1 t
  obtain ⟨x,m,y,yy,a,ak,_,_,_,e⟩ := h.2
  have at' : a ∈ l.1 := by rw [e];simp
  have zt := zb
  have zn := (mem_sdiff.mp ((commonMem G).mp zt).1).2
  obtain ⟨_,q,o,_⟩ := Turn.switched G two h zt at' ak
  obtain ⟨xu,xr⟩ := mem_erase.mp m
  have xj := ((commonMem G).mp xr).1
  have yj := farSub G ur yy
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

theorem geoTwo (two : K.card = 2)
    (ur : u ∈ common G W K) (all : ∀ T ∈ M, Hit G W K u T)
    (hit : Q ∈ (flags M (common G W) u).image (Turn.project K)) :
    ((flags M (common G W) u).filter fun l => Turn.project K l = Q).card ≤ 2 := by
  classical
  obtain ⟨o,i,q⟩ := mem_image.mp hit
  have sz := (geoFrame G two ur all i).1.2.2
  rw [q] at sz
  let R := common G W K
  let F := (flags M (common G W) u).filter fun l => Turn.project K l = Q
  have one : ∀ l ∈ F, ∃ p ∈ (Q ∩ R) ×ˢ (Q \ R),
      ∃ a, common G W Q ∩ K = {a} ∧ l.1 = {p.1,p.2,a} ∧
        Q = {l.2,p.1,p.2} ∧ l.2 ∉ l.1 := by
    intro l m
    obtain ⟨j,e⟩ := mem_filter.mp m
    have h := (geoFrame G two ur all j).2.2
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



theorem projected (two : K.card = 2) (ur : u ∈ common G W K)
    (z : 966 ≤ (flags (contacts G W K u) (common G W) u).card) :
    ∃ F : Finset (Finset V), 483 ≤ F.card ∧
      ∀ Q ∈ F, Target G W 3 Q ∧ Q ⊆ (W \ K).erase u ∧ ∃ a ∈ K, common G W Q ∩ K = {a} := by
  classical
  let M := contacts G W K u
  have m : ∀ T ∈ M, Hit G W K u T := fun _ i => (hits G).mp i
  let F := (flags M (common G W) u).image (project K)
  have d := sum_le_sum (s:=F) fun _ i => geoTwo G two ur m i
  rw [sum_const,smul_eq_mul] at d
  rw [card_eq_sum_card_image (project K)] at z
  have h := z.trans d
  refine ⟨F,by omega,?_⟩
  intro Q i
  obtain ⟨q,j,rfl⟩ := mem_image.mp i
  obtain ⟨t,s,_,_,_,_,a,k,e,_⟩ := geoFrame G two ur m j
  exact ⟨t,s,a,k,e⟩

theorem window49 (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    {F : Finset (Finset V)} (many : 483 ≤ F.card)
    (all : ∀ Q ∈ F, Target G W 3 Q ∧ Q ⊆ (W \ K).erase u ∧
      ∃ a ∈ K, common G W Q ∩ K = {a}) :
    ∃ S : Finset (Fin 5), S.card = 3 ∧ ∃ M : Finset (Finset V), 49 ≤ M.card ∧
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
  have big : ∃ S ∈ L, 49 ≤ (F.filter fun Q => Q.image f = S).card := by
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
theorem side25 (two : K.card = 2) (ur : u ∈ common G W K)
    (bound : 966 ≤ (flags (contacts G W K u) (common G W) u).card) (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    ∃ S : Finset (Fin 5), S.card = 3 ∧ ∃ a ∈ K, ∃ M : Finset (Finset V),
      25 ≤ M.card ∧ Side G W K u f S a M := by
  classical
  obtain ⟨F,m,j⟩ := projected G two ur bound
  obtain ⟨S,n,M,b,p⟩ := window49 G hf m j
  have : Nonempty V := ⟨u⟩
  choose! h d e using fun Q (m : Q ∈ M) => (p Q m).2.2
  have into : (↑M : Set (Finset V)).MapsTo h K := fun _ m => d _ m
  have large : ∃ a ∈ K, 25 ≤ (M.filter fun Q => h Q = a).card := by
    by_contra! bad
    have l := sum_le_sum (s:=K) fun _ i => Nat.le_of_lt_succ (bad _ i)
    rw [← card_eq_sum_card_fiberwise into,sum_const,smul_eq_mul,two] at l
    omega
  obtain ⟨a,i,m⟩ := large
  refine ⟨S,n,a,i,_,m,?_⟩
  intro Q j
  obtain ⟨z,v⟩ := mem_filter.mp j
  exact ⟨(p Q z).1,(p Q z).2.1,by rw [e Q z,v]⟩


open E628.Spread E628.Coherent E628.Plateau E628.Mixed E628.Shared E628.Fibre
theorem joint25 (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (base : Target G W 2 K) (ur : u ∈ common G W K)
    (fl : Floor G W (common G W K).card) (bound : 966 ≤ (flags (contacts G W K u) (common G W) u).card)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f) :
    504 ≤ subtotal G W K u f ∧ subtotal G W K u f ≤ score G W K u f ∧
    ∃ S : Finset (Fin 5), ∃ a b : V, K = {a,b} ∧ ∃ L : Finset (Finset V),
      25 ≤ L.card ∧ Scene G W a b u f S L := by
  obtain ⟨l,r⟩ := filtered504 G rank ns cap base fl ur hf
  obtain ⟨S,n,a,ak,L,m,v⟩ := side25 G base.2.2 ur bound hf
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


theorem scene25 (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4) (b : Base G W K) :
    ∃ J, Best G W J ∧ ∃ v ∈ common G W J,
      (∃ g : V → Fin 5, TihanySeparator.Proper G ((W \ J).erase v) g) ∧
      ∀ g : V → Fin 5, TihanySeparator.Proper G ((W \ J).erase v) g →
      504 ≤ subtotal G W J v g ∧ subtotal G W J v g ≤ score G W J v g ∧
      ∃ S : Finset (Fin 5), ∃ a b : V, J = {a,b} ∧ ∃ L : Finset (Finset V),
        25 ≤ L.card ∧ Scene G W a b v g S L := by
  obtain ⟨J,h⟩ := best G b
  obtain ⟨p,m,sys⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  obtain ⟨v,i,n⟩ := manyFlags G rank ns cap h sys
  obtain ⟨c,d⟩ := PinnedEdge.prepare G rank ns h.1.1.1 h.1.1.2.1 h.1.1.2.2
  exact ⟨J,h,v,i,⟨c v,d v i⟩,fun _ hf => joint25 G rank ns cap h.1.1 i h.2.1 n hf⟩

theorem extraChoices (rank : rk G W = 8)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (sys : System G W 5 3 P B₀) (q : Target G W 3 Q) (i : x ∈ common G W Q)
    (j : x ∉ B₀ Q) :
    1 < (feasible G W Q).card ∧
    ∀ a ∈ B₀ Q, P Q x ≠ P Q a → 1 < (pins G W Q a).card := by
  have r := truePass G sys cap q
  obtain ⟨C,_,m,l⟩ := repin G rank cap q i (sys.proper Q q) (sys.size Q q).le
  refine ⟨one_lt_card.mpr ⟨C,l,B₀ Q,r,fun e => j (e ▸ m)⟩,?_⟩
  intro a p ne
  have z : B₀ Q ∈ pins G W Q a := mem_filter.mpr ⟨r,p⟩
  by_contra! low
  have e : pins G W Q a = {B₀ Q} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr z) (by rw [card_singleton];exact low)).symm
  exact ne ((fixed G rank cap q e _ ⟨sys.proper _ q,(sys.size _ q).le⟩).2 x i j)

noncomputable def fours (W : Finset V) := by
  classical
  exact W.powerset.filter (Target G W 4)

omit [DecidableEq V] [Fintype V] in
theorem fourMem : D ∈ fours G W ↔ Target G W 4 D := by
  classical
  exact mem_filter.trans ⟨fun p => p.2,fun p => ⟨mem_powerset.mpr p.1,p⟩⟩

def marked (F : Finset V → Finset V) (D : Finset V) := D.filter fun v => v ∈ F (D.erase v)

theorem countFaces (F : Finset V → Finset V)
    (inc : ∀ T, Target G W 3 T → F T ⊆ common G W T) :
    ∑ D ∈ fours G W, (marked F D).card = ∑ T ∈ triangles G W, (F T).card := by
  classical
  rw [← card_sigma,← card_sigma]
  apply card_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩)
    (fun p _ => ⟨insert p.2 p.1,p.2⟩)
  · rintro ⟨D,z⟩ i
    have m : z ∈ D := (mem_filter.mp (mem_sigma.mp i).2).1
    simp only [insert_erase m]
  · rintro ⟨T,z⟩ i
    obtain ⟨j,k⟩ := mem_sigma.mp i
    have n : z ∉ T := (mem_sdiff.mp ((commonMem G).mp (inc _ ((triangleMem G).mp j) k)).1).2
    simp only [erase_insert n]

  · intro p i
    obtain ⟨j,k⟩ := mem_sigma.mp i
    obtain ⟨l,m⟩ := mem_filter.mp k
    apply mem_sigma.mpr
    exact ⟨Global.faces G ((fourMem G).mp j) l,m⟩
  · intro p i
    obtain ⟨j,k⟩ := mem_sigma.mp i
    have q := (triangleMem G).mp j
    have z := inc _ q k
    have n := (mem_sdiff.mp ((commonMem G).mp z).1).2
    apply mem_sigma.mpr
    exact ⟨(fourMem G).mpr (Turn.complete G q z),
      mem_filter.mpr ⟨mem_insert_self _ _,by simpa only [erase_insert n] using k⟩⟩
theorem globalCounts (sys : System G W 5 3 P B₀) :
    (∑ D ∈ fours G W, (marked B₀ D).card) = 5*(triangles G W).card ∧
    (∑ D ∈ fours G W, (4-(marked B₀ D).card)) =
      ∑ T ∈ triangles G W, ((common G W T).card-5) := by
  constructor
  · rw [countFaces G B₀ sys.inside,sum_congr rfl
      (fun T j => sys.count T ((triangleMem G).mp j)),sum_const,smul_eq_mul,mul_comm]
  let F := fun T => common G W T \ B₀ T
  have sub (T) (_ : Target G W 3 T) : F T ⊆ common G W T := sdiff_subset
  have row (D) (j : D ∈ fours G W) : 4-(marked B₀ D).card = (marked F D).card := by
    have h := (fourMem G).mp j
    have e : marked F D = D \ marked B₀ D := by
      ext v
      simp only [marked,F,mem_filter,mem_sdiff]
      constructor
      · exact fun a => ⟨a.1,fun b => a.2.2 b.2⟩
      exact fun a => ⟨a.1,(commonMem G).mpr ⟨mem_sdiff.mpr ⟨h.1 a.1,notMem_erase _ _⟩,fun _ l => h.2.1 a.1 (mem_erase.mp l).2 (mem_erase.mp l).1.symm⟩,
        fun i => a.2 ⟨a.1,i⟩⟩
    rw [e,card_sdiff_of_subset (show marked B₀ D ⊆ D from filter_subset _ _),h.2.2]
  rw [sum_congr rfl row,countFaces G F sub]
  apply sum_congr rfl
  intro T j
  have h := (triangleMem G).mp j
  unfold F
  rw [card_sdiff_of_subset (sys.inside _ h),sys.count _ h]

omit [Fintype V] in
omit [DecidableEq V] in
theorem singleCount {α β : Type} [DecidableEq β] (f : α → β) (X : Finset α)
    (bound : ∀ q ∈ X.image f, (X.filter fun p => f p = q).card ≤ 2) :
    2 * (X.image f).card = X.card +
      ((X.image f).filter fun q => (X.filter fun p => f p = q).card = 1).card := by
  classical
  have row (q) (i : q ∈ X.image f) :
      2 = (X.filter fun p => f p = q).card +
      if (X.filter fun p => f p = q).card = 1 then 1 else 0 := by
    obtain ⟨p,j,e⟩ := mem_image.mp i
    have t := bound q i
    have z := card_pos.mpr (show (X.filter fun p => f p = q).Nonempty from
      ⟨p,mem_filter.mpr ⟨j,e⟩⟩)
    split <;> omega
  have h := sum_congr rfl row
  rw [sum_add_distrib,← sum_filter,← card_eq_sum_card_image,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_comm] at h
  exact h
#print axioms seven
#print axioms bankMem
#print axioms bankSize
#print axioms bankEdges
#print axioms balance
#print axioms credit
#print axioms best
#print axioms value
#print axioms nbPair
#print axioms triNb
#print axioms sideValue
#print axioms enter
#print axioms rowValue
#print axioms paid
#print axioms evenLow
#print axioms minimumPrice
#print axioms identity
#print axioms hits
#print axioms manyFlags
#print axioms geoFrame
#print axioms geoTwo
#print axioms projected
#print axioms window49
#print axioms side25
#print axioms joint25
#print axioms scene25
#print axioms extraChoices
#print axioms fourMem
#print axioms countFaces
#print axioms globalCounts
#print axioms singleCount
end E628.AllTurns
