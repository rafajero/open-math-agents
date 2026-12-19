import Band

/-!
# A strict degree-sum obstruction for tree embeddings
Erdős 580, E580-P02. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The earlier LKS modules are in research/aist-loebl-komlos-sos-conjecture.
We use the two-list estimate of Band and the charged permutation argument
of Tight and Saturate, based on the Erdős–Sós proof by GPT-6 Astra (see
ES-NOTICE.md). The diameter-five input in Known is due to Piguet and
Stein, formalized by @PhantasticUniverse. This is a partial result.
-/
open SimpleGraph Finset LKS_H2 LKS.Demand
namespace LKS.Strict580
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- Equality is impossible in the degree-sum estimate, even for an
unbalanced host. The low-degree tail is used only at equality. -/
theorem strict (hn : 1 ≤ n) (ht : T.IsTree)
    {H : Finset (Fin n)} (defh : H = univ.filter fun i => k ≤ G.degree i)
    (med : n ≤ 2*H.card) {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (fail : ¬ Nonempty (T.Copy G)) :
    (∑ x ∈ H, G.degree x) < (D.card-2)*H.card+(A.card-1)*Hᶜ.card := by
  classical
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card := defh ▸ med
  have big : Aᶜ.card+2 < D.card :=
    lt_of_not_ge fun e => fail (Boundary.sidePlus hn ht orig part defd e)
  by_contra! rev
  have band := Interval.outside hn ht defh med part defd fail
  have eq : (∑ x ∈ H, G.degree x) = (D.card-2)*H.card+(A.card-1)*Hᶜ.card := by omega
  obtain ⟨y,yl⟩ : Hᶜ.Nonempty := by
    by_contra none
    apply fail
    exact lks_of_min_deg hn G (fun x => by
      have hx : x ∈ H := Classical.byContradiction fun e => none ⟨x,mem_compl.mpr e⟩
      rw [defh] at hx
      exact (mem_filter.mp hx).2) T ht
  have small : degIn G H y ≤ Aᶜ.card - 1 := by
    have h := single_le_sum (f := fun z => (A.card-1 - degIn G H z) +
      (degIn G H z - (Aᶜ.card-1))) (fun _ _ => Nat.zero_le _) yl
    omega
  let R := A.filter fun i => 2 ≤ T.degree i
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  obtain ⟨_,dm,rc,cc,sz⟩ := Far.shape hn ht orig fail part (C := C) rfl (R := R) rfl defd
  have ne := card_pos.mp (show 0 < D.card by omega)
  have leaf (w) (hw : w ∉ D) : T.degree w ≤ 1 := by
    rw [defd] at hw
    simp only [mem_filter,mem_univ,true_and] at hw
    omega
  have core (i) (hi : i ∈ D) : 2 ≤ T.degree i := by
    rw [defd] at hi
    exact (mem_filter.mp hi).2
  let U := (D : Set (Fin (k+1)))
  let B : Finset U := univ.filter fun i => i.val ∈ A
  have memB (i : U) : i ∈ B ↔ i.val ∈ A := by simp [B]
  have colors (x z : U) (e : (T.induce U).Adj x z) : x ∈ B ↔ z ∉ B := by
    rw [memB,memB]; exact part _ _ e
  have cs : Fintype.card U = D.card := by simp [U]
  obtain ⟨br,tot,aa⟩ := sizes memB
  have cb : B.card = R.card := by rw [br]; simp [R,defd]
  have tree := Core.prune ht ne leaf
  obtain ⟨t,zero,st,pos,miss⟩ := Tight.withTips ht ne leaf part memB core fail
  have high (x) (h : x ∈ H) : k ≤ G.degree x := by rw [defh] at h; exact (mem_filter.mp h).2
  have no := miss H univ H (Subset.refl _) high
  have bill : (∑ x ∈ H, G.degree x) =
      (Bᶜ.card-1)*H.card + (B.card-1)*n + (∑ i,t i)*Hᶜ.card := by
    have host := card_add_card_compl H
    rw [Fintype.card_fin] at host
    rw [eq,← congrArg (fun j => (B.card-1)*j) host, Nat.mul_add,
      show D.card-2 = (Bᶜ.card-1)+(B.card-1) by omega,
      show A.card-1 = (B.card-1)+(∑ i,t i) by omega,
      Nat.add_mul, Nat.add_mul]
    omega
  obtain ⟨s,sd,r,rd,sr,tip⟩ := Tight.tipExists ht defd (by omega)
  let i : U := ⟨s,sd⟩
  let j : U := ⟨r,rd⟩
  have ls (z : U) (e : (T.induce U).Adj i z) : z = j :=
    Subtype.ext (tip _ z.property e)
  unfold degIn at small
  by_cases ib : i ∈ B
  · have hit := Saturate.allHeads (T.induce U) tree B colors (by omega) (by omega)
      i j ib sr ls G H t zero no bill y
    omega
  have pp := pos i (mem_compl.mpr ib) j ls
  have hit := Saturate.low (T.induce U) tree B colors (by omega) i ib G H t zero pp no bill y yl
  omega

/-- The high vertices need not all be selected. This allows the user to
choose a stronger threshold or a subset with a large aggregate degree. -/
theorem selected (hn : 1 ≤ n) (ht : T.IsTree)
    {X : Finset (Fin n)} (high : ∀ x ∈ X, k ≤ G.degree x)
    (med : n ≤ 2*X.card) {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    (fail : ¬ Nonempty (T.Copy G)) :
    (∑ x ∈ X, G.degree x) < (D.card-2)*X.card+(A.card-1)*Xᶜ.card := by
  let H := univ.filter fun i => k ≤ G.degree i
  have sub : X ⊆ H := fun x h => mem_filter.mpr ⟨mem_univ _,high x h⟩
  have le := card_le_card sub
  have budget := strict hn ht (H := H) rfl (by omega) part defd fail
  have sm : D.card ≤ k+1 := by simpa using card_le_univ D
  have add : (D.card-2)*(H \ X).card ≤ ∑ x ∈ H \ X, G.degree x := by
    rw [show (D.card-2)*(H \ X).card = ∑ _ ∈ H \ X, (D.card-2) by simp [Nat.mul_comm]]
    exact sum_le_sum fun _ h => le_trans (by omega : D.card-2 ≤ k)
      (mem_filter.mp (mem_sdiff.mp h).1).2
  have low := Nat.mul_le_mul_left (A.card-1) (card_le_card (show Hᶜ ⊆ Xᶜ from
    fun x hx => mem_compl.mpr fun h => mem_compl.mp hx (sub h)))
  have split := sum_sdiff sub (f := fun v => G.degree v)
  have cnt := card_sdiff_add_card_eq_card sub
  have mul := congrArg (fun j => (D.card-2)*j) cnt
  simp only [Nat.mul_add] at mul
  omega

/-- The vertexwise lower bound can be k if the extra r is paid on average. -/
theorem meanLeaves (hn : 1 ≤ n) (ht : T.IsTree) {r : ℕ} {X : Finset (Fin n)}
    (high : ∀ x ∈ X, k ≤ G.degree x) (med : n ≤ 2*X.card)
    (hi : (k+r)*X.card ≤ ∑ x ∈ X, G.degree x)
    {A : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (many : A.card ≤ (univ.filter fun i => T.degree i = 1).card + r + 2) :
    Nonempty (T.Copy G) := by
  let L := univ.filter fun i => T.degree i = 1
  let D := univ.filter fun i => 2 ≤ T.degree i
  have dis : Disjoint L D := by
    apply Finset.disjoint_left.mpr
    intro i hi hd
    have a : T.degree i = 1 := (mem_filter.mp hi).2
    have b : 2 ≤ T.degree i := (mem_filter.mp hd).2
    omega
  have tot := card_le_univ (L ∪ D)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at tot
  change A.card ≤ L.card + r + 2 at many
  have host := card_add_card_compl X
  rw [Fintype.card_fin] at host
  have orig : n ≤ 2 * (univ.filter fun v => k ≤ G.degree v).card :=
    le_trans med (Nat.mul_le_mul_left 2 (card_le_card fun x hx =>
      mem_filter.mpr ⟨mem_univ _,high x hx⟩))
  by_contra fail
  have h := selected hn ht (X := X) high
    med part (D := D) rfl fail
  have big : Aᶜ.card+2 < D.card :=
    lt_of_not_ge fun e => fail (Boundary.sidePlus hn ht orig part (D := D) rfl e)
  have cost := Nat.mul_le_mul_right X.card (show D.card-2 + (A.card-1) ≤ k+r by omega)
  rw [Nat.add_mul] at cost
  have lo := Nat.mul_le_mul_left (A.card-1) (show Xᶜ.card ≤ X.card by omega)
  omega

/-- A total leaf test with a surplus r in the median degree. -/
theorem leaves (hn : 1 ≤ n) (ht : T.IsTree) {r : ℕ}
    (med : n ≤ 2 * (univ.filter fun v => k+r ≤ G.degree v).card)
    {A : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (many : A.card ≤ (univ.filter fun i => T.degree i = 1).card + r + 2) :
    Nonempty (T.Copy G) := by
  let X := univ.filter fun v => k+r ≤ G.degree v
  change n ≤ 2*X.card at med
  have high (x) (h : x ∈ X) : k+r ≤ G.degree x := (mem_filter.mp h).2
  have hi : (k+r)*X.card ≤ ∑ x ∈ X, G.degree x := by
    rw [show (k+r)*X.card = ∑ _ ∈ X, (k+r) by simp [Nat.mul_comm]]
    exact sum_le_sum high
  exact meanLeaves hn ht (r := r) (X := X) (fun x h => le_trans (Nat.le_add_right _ _) (high x h))
    med hi part many


/-- A cut criterion for an exact two-edge extension from a fixed high
vertex. U is occupied on the high side, V on its complement. No
independence or assumption of minimality is needed for this step. -/
theorem step {H U V : Finset (Fin n)} {x : Fin n}
    (high : ∀ w ∈ H, 17 ≤ G.degree w)
    (bill : H.card ≤ 17) (bal : Hᶜ.card ≤ H.card)
    (charged : ∀ Z : Finset (Fin n), Z ⊆ Hᶜ →
      (∑ z ∈ Hᶜ \ Z, degIn G H z) + 15*Z.card ≤ 9*H.card + ∑ z ∈ Z, degIn G H z)
    (tail : ∀ Z : Finset (Fin n), Z ⊆ Hᶜ → 7*Z.card ≤ 17 + ∑ z ∈ Z, degIn G H z)
    (uh : U ⊆ H) (vl : V ⊆ Hᶜ) (xu : x ∈ U)
    (budget : 2*U.card + V.card ≤ 10) :
    ∃ y ∉ U ∪ V, ∃ z ∈ H \ U, G.Adj x y ∧ G.Adj y z := by
  classical
  have posU := card_pos.mpr (show U.Nonempty from ⟨x,xu⟩)
  have small : U.card ≤ 5 := by omega
  by_contra no
  let W := G.neighborFinset x ∩ (H \ U)
  let Y := G.neighborFinset x ∩ (Hᶜ \ V)
  have ysub : Y ⊆ Hᶜ := inter_subset_right.trans sdiff_subset
  have wsub : W ⊆ H := inter_subset_right.trans sdiff_subset
  have xh := high x (uh xu)
  have parts (z) : degIn G H z + degIn G Hᶜ z = G.degree z := by
    rw [← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
  have out : 18 ≤ U.card + V.card + W.card + Y.card := by
    have p := parts x
    have a := degIn_sdiff_add G uh x
    have b := degIn_sdiff_add G vl x
    have c : degIn G U x < U.card := by
      apply lt_of_le_of_lt _ (card_erase_lt_of_mem xu)
      apply card_le_card
      intro w hw
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1).ne.symm,
        (mem_inter.mp hw).2⟩
    have e : degIn G V x ≤ V.card := card_le_card inter_subset_right
    change W.card + _ = _ at a
    change Y.card + _ = _ at b
    omega
  have block (y) (e : G.Adj x y) (free : y ∉ U ∪ V) : degIn G H y ≤ U.card := by
    apply card_le_card
    intro z hz
    by_contra zu
    obtain ⟨yz,zh⟩ := mem_inter.mp hz
    exact no ⟨y,free,z,mem_sdiff.mpr ⟨zh,zu⟩,e,(G.mem_neighborFinset _ _).mp yz⟩
  have thin (y) (hy : y ∈ Y) : degIn G H y ≤ U.card := by
    apply block y ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    intro h
    exact (mem_union.mp h).elim
      (fun e => mem_compl.mp (ysub hy) (uh e)) (mem_sdiff.mp (mem_inter.mp hy).2).2
  have many (w) (hw : w ∈ W) : 17-U.card ≤ degIn G Hᶜ w := by
    have ww := mem_sdiff.mp (mem_inter.mp hw).2
    have b := block w ((G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1)
      (fun h => (mem_union.mp h).elim ww.2 (fun v => mem_compl.mp (vl v) ww.1))
    have d := high w ww.1
    have p := parts w
    omega
  by_cases empty : W.card = 0
  · have a := tail Y ysub
    have b : ∑ y ∈ Y, degIn G H y ≤ 5 * Y.card := by
      apply le_trans (sum_le_sum (g := fun _ => 5) (fun y h => (thin y h).trans small))
      simp [Nat.mul_comm]
    omega
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
  have dis : Disjoint Y (G.neighborFinset w ∩ Hᶜ) := by
    apply Finset.disjoint_left.mpr
    intro y hy wy
    have free : y ∉ U ∪ V := fun h => (mem_union.mp h).elim
      (fun e => mem_compl.mp (ysub hy) (uh e)) (mem_sdiff.mp (mem_inter.mp hy).2).2
    exact no ⟨y,free,w,(mem_inter.mp hw).2,
      (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1,
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp wy).1).symm⟩
  have a := card_le_card (show Y ∪ (G.neighborFinset w ∩ Hᶜ) ⊆ Hᶜ from union_subset ysub inter_subset_right)
  rw [card_union_of_disjoint dis] at a
  change Y.card + degIn G Hᶜ w ≤ _ at a
  have b := many w hw
  have a0 := card_le_card ysub
  have room : 25 ≤ H.card + W.card := by omega
  have wx : x ∉ W := fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 xu
  let F := H \ U
  let P := F \ W
  have ws : W ⊆ F := inter_subset_right
  have fh : F ⊆ H := sdiff_subset
  have ph : P ⊆ H := sdiff_subset.trans fh
  have rem (i) (hi : i ∈ P) : 10 ≤ degIn G Hᶜ i := by
    have ii := mem_sdiff.mp hi
    have iout := (mem_sdiff.mp ii.1).2
    have ne : i ≠ x := fun e => iout (e.symm ▸ xu)
    have nn : ¬ G.Adj x i := fun e =>
      ii.2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,ii.1⟩)
    have d : Disjoint (insert i (insert x W)) (G.neighborFinset i ∩ H) := by
      apply Finset.disjoint_left.mpr
      intro z hz iz
      have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp iz).1
      rcases mem_insert.mp hz with zi|hz
      · exact edge.ne zi.symm
      rcases mem_insert.mp hz with zx|zw
      · subst z; exact nn edge.symm
      have free : z ∉ U ∪ V := fun h => (mem_union.mp h).elim
        (mem_sdiff.mp (mem_inter.mp zw).2).2 (fun h => mem_compl.mp (vl h) (wsub zw))
      exact no ⟨z,free,i,ii.1,(G.mem_neighborFinset _ _).mp (mem_inter.mp zw).1,edge.symm⟩
    have ca := card_le_card (show insert i (insert x W) ∪ (G.neighborFinset i ∩ H) ⊆ H from
      union_subset (insert_subset (ph hi) (insert_subset (uh xu) wsub)) inter_subset_right)
    have nmem : i ∉ insert x W := fun h => (mem_insert.mp h).elim ne ii.2
    rw [card_union_of_disjoint d,card_insert_of_notMem nmem,card_insert_of_notMem wx] at ca
    have big := high i (ph hi)
    have p := parts i
    unfold degIn at *
    omega
  have zlow : ∑ z ∈ Y, degIn G H z ≤ 5 * Y.card :=
    (sum_le_sum (g := fun _ => 5) (fun y h => (thin y h).trans small)).trans (by simp [Nat.mul_comm])
  have free : ∑ i ∈ F, degIn G Hᶜ i = ∑ i ∈ F, degIn G (Hᶜ \ Y) i := by
    apply sum_congr rfl
    intro i hi
    have zero : degIn G Y i = 0 := by
      apply degIn_eq_zero
      intro z hz e
      have f : z ∉ U ∪ V := fun h => (mem_union.mp h).elim
        (fun h => mem_compl.mp (ysub hz) (uh h)) (mem_sdiff.mp (mem_inter.mp hz).2).2
      exact no ⟨z,f,i,hi,(G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1,e.symm⟩
    have d := degIn_sdiff_add G ysub i
    rw [zero,add_zero] at d
    exact d.symm
  have upper : (∑ i ∈ F, degIn G Hᶜ i) + 10*Y.card ≤ 9*H.card := by
    rw [free]
    have a1 := charged Y ysub
    rw [sum_degIn_comm G _ H] at a1
    have a2 : (∑ i ∈ F, degIn G (Hᶜ \ Y) i) ≤ ∑ i ∈ H, degIn G (Hᶜ \ Y) i :=
      sum_le_sum_of_subset fh
    omega
  have pbound : 10*P.card ≤ ∑ i ∈ P, degIn G Hᶜ i := by
    rw [show 10 * P.card = ∑ _ ∈ P, 10 by simp [Nat.mul_comm]]
    exact sum_le_sum rem
  have split := sum_sdiff ws (f := fun i => degIn G Hᶜ i)
  have cnt := card_sdiff_add_card_eq_card ws
  have cnt2 := card_sdiff_add_card_eq_card uh
  have main (r : ℕ) (ok : r ≤ 17-U.card) : r * W.card ≤ ∑ i ∈ W, degIn G Hᶜ i := by
    rw [show r * W.card = ∑ _ ∈ W, r by simp [Nat.mul_comm]]
    exact sum_le_sum fun i h => ok.trans (many i h)
  change (∑ i ∈ P, degIn G Hᶜ i) + _ = _ at split
  change P.card + _ = _ at cnt
  change F.card + _ = _ at cnt2
  by_cases tiny : U.card ≤ 4
  · have t := main 13 (by omega)
    omega
  have t := main 12 (by omega)
  omega

/-- The hypotheses for the two-step criterion follow from the tree
obstruction, without taking H equal to the full set of high vertices. -/
theorem cutBounds {F : SimpleGraph (Fin (16+1))} [DecidableRel F.Adj]
    (hn : 1 ≤ n) (ht : F.IsTree) {H : Finset (Fin n)}
    (high : ∀ w ∈ H, 17 ≤ G.degree w) (med : n ≤ 2*H.card) (cap : H.card ≤ 17)
    {A D : Finset (Fin (16+1))}
    (part : ∀ x y, F.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ F.degree i)
    (aclass : A.card = 8) (inner : D.card = 13)
    (fail : ¬ Nonempty (F.Copy G)) :
    (∀ Z : Finset (Fin n), Z ⊆ Hᶜ →
      (∑ z ∈ Hᶜ \ Z, degIn G H z) + 15*Z.card ≤ 9*H.card + ∑ z ∈ Z, degIn G H z) ∧
    ∀ Z : Finset (Fin n), Z ⊆ Hᶜ → 7*Z.card ≤ 17 + ∑ z ∈ Z, degIn G H z := by
  classical
  let O := univ.filter fun i => 16 ≤ G.degree i
  have sub : H ⊆ O := fun i hi => mem_filter.mpr ⟨mem_univ _,le_trans (by decide) (high i hi)⟩
  have os := card_le_card sub
  have co : Oᶜ ⊆ Hᶜ := fun i hi => mem_compl.mpr fun ih => mem_compl.mp hi (sub ih)
  have orig : n ≤ 2 * O.card := by omega
  let R := A.filter fun i => 2 ≤ F.degree i
  let C := Aᶜ.filter fun i => 2 ≤ F.degree i
  obtain ⟨_,_,rc,cc,sz⟩ := Far.shape (k := 16) hn ht orig fail part
    (C := C) rfl (R := R) rfl defd
  have ar : (A \ D).card + R.card = A.card := by
    have same : A ∩ D = R := by ext; simp [defd,R]
    rw [←same]; exact card_sdiff_add_card_inter _ _
  have bc : (Aᶜ \ D).card + C.card = Aᶜ.card := by
    have same : Aᶜ ∩ D = C := by ext; simp [defd,C]
    rw [←same]; exact card_sdiff_add_card_inter _ _
  have host := card_add_card_compl H
  have tree := card_add_card_compl A
  rw [Fintype.card_fin] at host tree
  have total : 17*H.card ≤ ∑ w ∈ H, G.degree w := by
    rw [show 17*H.card = ∑ _ ∈ H, 17 by simp [Nat.mul_comm]]
    exact sum_le_sum high
  have rect := Interval.rectangle (k := 16) hn ht (H := O) rfl orig part defd
    (R := R) rfl (C := C) rfl fail
  constructor
  · intro Z zl
    have bound := rect Zᶜ Zᶜ
    rw [← Nat.add_mul,← Nat.add_mul,show C.card-1+(R.card-1) = 11 by omega,
      show (Aᶜ \ D).card + (A \ D).card = 4 by omega] at bound
    have le : Zᶜ ∩ Oᶜ ⊆ Hᶜ \ Z := fun x hx =>
      mem_sdiff.mpr ⟨co (mem_inter.mp hx).2,mem_compl.mp (mem_inter.mp hx).1⟩
    have ol := card_le_card le
    have zc := card_add_card_compl Z
    rw [Fintype.card_fin] at zc
    have sb : H ⊆ Zᶜ := fun y hy => mem_compl.mpr fun yz => mem_compl.mp (zl yz) hy
    have dec : Zᶜ = H ∪ (Hᶜ \ Z) := by
      ext i
      simp only [mem_union,mem_sdiff,mem_compl]
      exact ⟨fun h => or_iff_not_imp_left.mpr (fun a => ⟨a,h⟩),
        fun h => h.elim (fun hi => mem_compl.mp (sb hi)) (fun h => h.2)⟩
    have sp : (∑ w ∈ Zᶜ, degIn G Zᶜ w) =
        (∑ w ∈ H, degIn G Zᶜ w) + ∑ z ∈ Hᶜ \ Z, degIn G Zᶜ z := by
      have q := sum_union (f := fun w => degIn G Zᶜ w)
        (show Disjoint H (Hᶜ \ Z) from disjoint_compl_right.mono_right sdiff_subset)
      rw [←dec] at q
      exact q
    have inc : (∑ z ∈ Hᶜ \ Z, degIn G H z) ≤ ∑ z ∈ Hᶜ \ Z, degIn G Zᶜ z :=
      sum_le_sum fun z _ => degIn_mono G sb z
    have e : (∑ w ∈ H, G.degree w) =
        (∑ w ∈ H, degIn G Zᶜ w) + (∑ z ∈ Z, degIn G H z) := by
      rw [sum_degIn_comm G Z H,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [Nat.add_comm,← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
    have cnt := card_sdiff_add_card_eq_card zl
    omega
  intro Z zl
  have he : H ∩ Oᶜ = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left sub)
  have bound := rect H Zᶜ
  rw [he,card_empty,Nat.mul_zero,zero_add] at bound
  have zc : Zᶜ.card = H.card + (Hᶜ \ Z).card := by
    have e := card_add_card_compl Z
    rw [Fintype.card_fin] at e
    have a := card_sdiff_add_card_eq_card zl
    omega
  have le : Zᶜ ∩ Oᶜ ⊆ Hᶜ \ Z := fun x hx =>
    mem_sdiff.mpr ⟨co (mem_inter.mp hx).2,mem_compl.mp (mem_inter.mp hx).1⟩
  rw [zc,Nat.mul_add,← Nat.add_assoc,← Nat.add_mul,
    show C.card-1+(R.card-1) = 11 by omega] at bound
  have lim := Nat.mul_le_mul_left (A \ D).card (card_le_card le)
  have charge := congrArg (fun j => j*(Hᶜ \ Z).card)
    (show (R.card-1)+(A \ D).card = 7 by omega)
  rw [Nat.add_mul] at charge
  have split : (∑ w ∈ H, G.degree w) =
      (∑ w ∈ H, degIn G Zᶜ w) + (∑ z ∈ Z, degIn G H z) := by
    rw [sum_degIn_comm G Z H,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [Nat.add_comm,← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
  have l := card_sdiff_add_card_eq_card zl
  omega

/-- The 17-vertex obstruction yields a fresh two-edge contact at cost
at most ten. The color of size eight is specified. -/
theorem contact {F : SimpleGraph (Fin (16+1))} [DecidableRel F.Adj]
    (hn : 1 ≤ n) (ht : F.IsTree) {H : Finset (Fin n)}
    (high : ∀ w ∈ H, 17 ≤ G.degree w) (med : n ≤ 2*H.card) (cap : H.card ≤ 17)
    {A D : Finset (Fin (16+1))}
    (part : ∀ x y, F.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ F.degree i)
    (aclass : A.card = 8) (inner : D.card = 13)
    (fail : ¬ Nonempty (F.Copy G)) {U V : Finset (Fin n)} {x : Fin n}
    (uh : U ⊆ H) (vl : V ⊆ Hᶜ) (xu : x ∈ U)
    (budget : 2*U.card + V.card ≤ 10) :
    ∃ y ∉ U ∪ V, ∃ z ∈ H \ U, G.Adj x y ∧ G.Adj y z := by
  obtain ⟨b,t⟩ := cutBounds hn ht high med cap part defd aclass inner fail
  have a := card_add_card_compl H
  rw [Fintype.card_fin] at a
  exact step high cap (by omega) b t uh vl xu budget

/-- A sufficient condition in the rational n/2 convention of Erdős 580.
The expression counting the high vertices is the official definition
expanded in place. A can be either color. There is no diameter assumption. -/
theorem half (n : ℕ) (G : SimpleGraph (Fin n))
    (host : ((n : ℚ) / 2) ≤
      ({v : Fin n | (n : ℚ)/2 ≤ ((G.neighborSet v).ncard : ℚ)}.ncard : ℚ))
    (m : ℕ) (order : (m : ℚ) ≤ (n : ℚ)/2)
    (T : SimpleGraph (Fin m)) (ht : T.IsTree)
    (A : Finset (Fin m)) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (many : A.card + (m-1) ≤
      {i : Fin m | (T.neighborSet i).ncard = 1}.ncard + (n+1)/2 + 2) :
    T.IsContained G := by
  classical
  have pos := Fintype.card_pos_iff.mpr ht.connected.nonempty
  rw [Fintype.card_fin] at pos
  cases m with
  | zero => omega
  | succ k =>
    have two : (0 : ℚ) < 2 := by norm_num
    have ord : (k+1)*2 ≤ n := by exact_mod_cast (le_div_iff₀ two).mp order
    let r := (n+1)/2-k
    have rg : k+r = (n+1)/2 := by unfold r; omega
    have dg (v) : (G.neighborSet v).ncard = G.degree v := by
      rw [← G.card_neighborFinset_eq_degree,← Set.ncard_coe_finset]
      congr 1
      ext z
      simp
    have cardG : {v : Fin n | (n : ℚ)/2 ≤ ((G.neighborSet v).ncard : ℚ)}.ncard =
        (univ.filter fun v => k+r ≤ G.degree v).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp only [Set.mem_ofPred_eq,mem_coe,mem_filter,mem_univ,true_and,dg,div_le_iff₀ two]
      have eq : (n : ℚ) ≤ (G.degree v : ℚ)*2 ↔ n ≤ G.degree v * 2 := by norm_cast
      rw [eq]; omega
    rw [cardG,div_le_iff₀ two] at host
    have med : n ≤ (univ.filter fun v => k+r ≤ G.degree v).card*2 := by exact_mod_cast host
    have cardT : {i : Fin (k+1) | (T.neighborSet i).ncard = 1}.ncard =
        (univ.filter fun i => T.degree i = 1).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext i
      have di : (T.neighborSet i).ncard = T.degree i := by
        rw [← T.card_neighborFinset_eq_degree,← Set.ncard_coe_finset]
        congr 1
        ext z
        simp
      simp only [Set.mem_ofPred_eq,mem_coe,mem_filter,mem_univ,true_and,di]
    rw [cardT] at many
    exact leaves (k := k) (r := r) (by omega) ht (by omega) part (by omega)
theorem window {m a l u v w : Int} (host : 2*a ≤ m) (few : l+4 ≤ a)
    (leaves : 2 ≤ l) (pivot : 1 ≤ u) (low : 0 ≤ v) (room : 2*u+v ≤ l+4)
    (size : 0 ≤ w) (available : w ≤ m-u)
    (miss : w = 0 →
      (m+1-u-v)*(a-1-u) ≤ (a-l-3)*m)
    (disjoint : 0 < w → m+1-2*u-v ≤ w)
    (cut : 0 < w →
      m + w*(2*m-2*u-1-w) ≤ (m-l-4)*m) : False := by
  by_cases z : w = 0
  · have h := miss z
    have s := Int.mul_pos (show 0 < l+2-u by omega) (show 0 < m-2*(a-1-u) by omega)
    have t := Int.mul_nonneg (show 0 ≤ 2*(l+2-u)-(u+v-1) by omega)
      (show 0 ≤ a-1-u by omega)
    grind
  have pos : 0 < w := by omega
  have h := cut pos
  have e := disjoint pos
  have conc : (m+1-2*u-v)*(m+v-2) ≤ w*(2*m-2*u-1-w) := by
    by_cases eq : m+1-2*u-v = w
    · rw [eq,show 2*m-2*u-1-w = m+v-2 by omega]
    have q := Int.mul_nonneg (show 0 ≤ w-(m+1-2*u-v) by omega)
      (show 0 ≤ 2*m-2*u-1-w-(m+1-2*u-v) by omega)
    grind
  have a1 := Int.mul_nonneg (show 0 ≤ l+4-2*u-v by omega) (show 0 ≤ m by omega)
  have a2 := Int.mul_nonneg (show 0 ≤ m-(2*u+v-1) by omega) low
  grind

/-- General budget for the cut and for any collection of low columns. -/
theorem bounds {H : Finset (Fin n)} (hn : 1 ≤ n) (ht : T.IsTree)
    (high : ∀ w ∈ H, H.card ≤ G.degree w) (med : n ≤ 2*H.card)
    (order : k+1 ≤ H.card) {A D : Finset (Fin (k+1))}
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {l : ℕ} (leaves : D.card+l ≤ k+1) (few : l+4 ≤ A.card)
    (fail : ¬ Nonempty (T.Copy G)) :
    (∑ w ∈ H, degIn G Hᶜ w) ≤ (H.card-l-4)*H.card ∧
    ∀ Z : Finset (Fin n), Z ⊆ Hᶜ →
      (A.card-1)*Z.card ≤ (A.card-l-3)*H.card + ∑ z ∈ Z, degIn G H z := by
  classical
  let O := univ.filter fun i => k ≤ G.degree i
  have sub : H ⊆ O := fun i hi => mem_filter.mpr ⟨mem_univ _,le_trans (by omega : k ≤ H.card) (high i hi)⟩
  have os := card_le_card sub
  have co : Oᶜ ⊆ Hᶜ := fun i hi => mem_compl.mpr fun ih => mem_compl.mp hi (sub ih)
  have orig : n ≤ 2 * O.card := by omega
  let R := A.filter fun i => 2 ≤ T.degree i
  let C := Aᶜ.filter fun i => 2 ≤ T.degree i
  obtain ⟨_,_,rc,cc,sz⟩ := Far.shape (k := k) hn ht orig fail part
    (C := C) rfl (R := R) rfl defd
  have ar : (A \ D).card + R.card = A.card := by
    have same : A ∩ D = R := by ext; simp [defd,R]
    rw [←same]; exact card_sdiff_add_card_inter _ _
  have bc : (Aᶜ \ D).card + C.card = Aᶜ.card := by
    have same : Aᶜ ∩ D = C := by ext; simp [defd,C]
    rw [←same]; exact card_sdiff_add_card_inter _ _
  have host := card_add_card_compl H
  have tree := card_add_card_compl A
  rw [Fintype.card_fin] at host tree
  have total : H.card*H.card ≤ ∑ w ∈ H, G.degree w := by
    rw [show H.card*H.card = ∑ _ ∈ H, H.card by simp]
    exact sum_le_sum high
  have rect := Interval.rectangle (k := k) hn ht (H := O) rfl orig part defd
    (R := R) rfl (C := C) rfl fail
  have hl : Hᶜ.card ≤ H.card := by omega
  have goal := Nat.mul_le_mul_right H.card (show D.card + l ≤ H.card by omega)
  rw [Nat.add_mul] at goal
  have ld := Nat.mul_le_mul_left (D.card-2) hl
  have dg := congrArg (fun j => j*H.card) (show D.card-2 + 2 = D.card by omega)
  rw [Nat.add_mul] at dg
  constructor
  · have bound := rect univ univ
    simp only [degIn_univ,univ_inter,card_univ,Fintype.card_fin] at bound
    rw [← Nat.add_mul,← Nat.add_mul,show C.card-1+(R.card-1) = D.card-2 by omega,
      show (Aᶜ \ D).card + (A \ D).card = k+1-D.card by omega,← sum_add_sum_compl H] at bound
    have inc : (∑ y ∈ Hᶜ, degIn G H y) ≤ ∑ y ∈ Hᶜ, G.degree y :=
      sum_le_sum fun y _ => degIn_le_degree G H y
    have more := Nat.mul_le_mul (show k+1-D.card ≤ H.card-D.card by omega)
      ((card_le_card co).trans hl)
    have cut := congrArg (fun j => (D.card-2)*j) host
    rw [Nat.mul_add] at cut
    have sub1 := congrArg (fun j => j*H.card)
      (show (H.card-D.card)+D.card=H.card by omega)
    have sub2 := congrArg (fun j => j*H.card)
      (show (H.card-l-4)+l+4=H.card by omega)
    simp only [Nat.add_mul] at sub1 sub2
    rw [sum_degIn_comm]
    omega
  intro Z zl
  have he : H ∩ Oᶜ = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left sub)
  have bound := rect H Zᶜ
  rw [he,card_empty,Nat.mul_zero,zero_add] at bound
  have zc : Zᶜ.card = H.card + (Hᶜ \ Z).card := by
    have e := card_add_card_compl Z
    rw [Fintype.card_fin] at e
    have a := card_sdiff_add_card_eq_card zl
    omega
  have le : Zᶜ ∩ Oᶜ ⊆ Hᶜ \ Z := fun x hx =>
    mem_sdiff.mpr ⟨co (mem_inter.mp hx).2,mem_compl.mp (mem_inter.mp hx).1⟩
  rw [zc,Nat.mul_add,← Nat.add_assoc,← Nat.add_mul,
    show C.card-1+(R.card-1) = D.card-2 by omega] at bound
  have lim := Nat.mul_le_mul_left (A \ D).card (card_le_card le)
  have charge := congrArg (fun j => j*(Hᶜ \ Z).card)
    (show (R.card-1)+(A \ D).card = A.card-1 by omega)
  rw [Nat.add_mul] at charge
  have split : (∑ w ∈ H, G.degree w) =
      (∑ w ∈ H, degIn G Zᶜ w) + (∑ z ∈ Z, degIn G H z) := by
    rw [sum_degIn_comm G Z H,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [Nat.add_comm,← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
  have l_rename := card_sdiff_add_card_eq_card zl
  have tab := Nat.mul_le_mul_left (A.card-1) hl
  rw [← l_rename, Nat.mul_add] at tab
  have pu := congrArg (fun j => j*H.card)
    (show (A.card-l-3)+l+2=A.card-1 by omega)
  simp only [Nat.add_mul] at pu
  omega

/-- In a hypothetical counterexample, even a prescribed high root can
always extend by exactly two edges up to cost l+4. Here l may be any
lower bound on the leaf count satisfying the displayed hypotheses. -/
theorem universal {H U V : Finset (Fin n)} {x : Fin n} (hn : 1 ≤ n) (ht : T.IsTree)
    (high : ∀ w ∈ H, H.card ≤ G.degree w) (med : n ≤ 2*H.card)
    (order : k+1 ≤ H.card) {A D : Finset (Fin (k+1))}
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (defd : D = univ.filter fun i => 2 ≤ T.degree i)
    {l : ℕ} (leaves : D.card+l ≤ k+1) (two : 2 ≤ l)
    (few : l+4 ≤ A.card) (smallSide : 2*A.card ≤ k+1)
    (fail : ¬ Nonempty (T.Copy G))
    (uh : U ⊆ H) (vl : V ⊆ Hᶜ) (xu : x ∈ U)
    (budget : 2*U.card + V.card ≤ l+4) :
    ∃ y ∉ U ∪ V, ∃ z ∈ H \ U, G.Adj x y ∧ G.Adj y z := by
  obtain ⟨bill,tail⟩ := bounds hn ht high med order part defd leaves few fail
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have bal : Hᶜ.card ≤ H.card := by omega
  classical
  have posU := card_pos.mpr (show U.Nonempty from ⟨x,xu⟩)
  by_contra no
  let W := G.neighborFinset x ∩ (H \ U)
  let Y := G.neighborFinset x ∩ (Hᶜ \ V)
  have ysub : Y ⊆ Hᶜ := inter_subset_right.trans sdiff_subset
  have wsub : W ⊆ H := inter_subset_right.trans sdiff_subset
  have xh := high x (uh xu)
  have parts (z) : degIn G H z + degIn G Hᶜ z = G.degree z := by
    rw [← degIn_union_of_disjoint G disjoint_compl_right,union_compl,degIn_univ]
  have out : H.card+1 ≤ U.card + V.card + W.card + Y.card := by
    have p := parts x
    have a := degIn_sdiff_add G uh x
    have b := degIn_sdiff_add G vl x
    have c : degIn G U x < U.card := by
      apply lt_of_le_of_lt _ (card_erase_lt_of_mem xu)
      apply card_le_card
      intro w hw
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1).ne.symm,
        (mem_inter.mp hw).2⟩
    have e : degIn G V x ≤ V.card := card_le_card inter_subset_right
    change W.card + _ = _ at a
    change Y.card + _ = _ at b
    omega
  have block (y) (e : G.Adj x y) (free : y ∉ U ∪ V) : degIn G H y ≤ U.card := by
    apply card_le_card
    intro z hz
    by_contra zu
    obtain ⟨yz,zh⟩ := mem_inter.mp hz
    exact no ⟨y,free,z,mem_sdiff.mpr ⟨zh,zu⟩,e,(G.mem_neighborFinset _ _).mp yz⟩
  have thin (y) (hy : y ∈ Y) : degIn G H y ≤ U.card := by
    apply block y ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    intro h
    exact (mem_union.mp h).elim
      (fun e => mem_compl.mp (ysub hy) (uh e)) (mem_sdiff.mp (mem_inter.mp hy).2).2
  have many (w) (hw : w ∈ W) : H.card-U.card ≤ degIn G Hᶜ w := by
    have ww := mem_sdiff.mp (mem_inter.mp hw).2
    have b := block w ((G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1)
      (fun h => (mem_union.mp h).elim ww.2 (fun v => mem_compl.mp (vl v) ww.1))
    have d := high w ww.1
    have p := parts w
    omega
  let F := H \ U
  let P := F \ W
  have ws : W ⊆ F := inter_subset_right
  have fh : F ⊆ H := sdiff_subset
  have ph : P ⊆ H := sdiff_subset.trans fh
  have cnt : P.card + W.card = F.card := card_sdiff_add_card_eq_card ws
  have cnt2 : F.card + U.card = H.card := card_sdiff_add_card_eq_card uh
  apply window (m := H.card) (a := A.card) (l := l) (u := U.card)
    (v := V.card) (w := W.card) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · intro empty
    have b : ∑ y ∈ Y, degIn G H y ≤ U.card * Y.card :=
      (sum_le_sum thin).trans (by simp [Nat.mul_comm])
    have a := tail Y ysub
    have b1 := Nat.mul_le_mul_right Y.card (show U.card + (A.card-1-U.card) = A.card-1 by omega).le
    rw [Nat.add_mul] at b1
    have b2 := Nat.mul_le_mul_right (A.card-1-U.card)
      (show H.card+1-U.card-V.card ≤ Y.card by omega)
    rw [Nat.mul_comm Y.card] at b2
    have h : (H.card+1-U.card-V.card)*(A.card-1-U.card) ≤ (A.card-l-3)*H.card := by omega
    have hi := Int.ofNat_le.mpr h
    simp only [Int.natCast_mul,Int.natCast_sub (show U.card ≤ H.card+1 by omega),
      Int.natCast_sub (show V.card ≤ H.card+1-U.card by omega),
      Int.natCast_sub (show U.card ≤ A.card-1 by omega),
      Int.natCast_sub (show 1 ≤ A.card by omega),Int.natCast_sub (show l ≤ A.card by omega),
      Int.natCast_sub (show 3 ≤ A.card-l by omega),Int.natCast_add,Int.natCast_one] at hi
    exact hi
  · intro pos
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < W.card by omega)
    have dis : Disjoint Y (G.neighborFinset w ∩ Hᶜ) := by
      apply Finset.disjoint_left.mpr
      intro y hy wy
      have free : y ∉ U ∪ V := fun h => (mem_union.mp h).elim
        (fun e => mem_compl.mp (ysub hy) (uh e)) (mem_sdiff.mp (mem_inter.mp hy).2).2
      exact no ⟨y,free,w,(mem_inter.mp hw).2,
        (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1,
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp wy).1).symm⟩
    have a := card_le_card (show Y ∪ (G.neighborFinset w ∩ Hᶜ) ⊆ Hᶜ from union_subset ysub inter_subset_right)
    rw [card_union_of_disjoint dis] at a
    change Y.card + degIn G Hᶜ w ≤ _ at a
    have b := many w hw
    omega
  intro _pos
  have wx : x ∉ W := fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 xu
  have rem (i) (hi : i ∈ P) : W.card+1 ≤ degIn G Hᶜ i := by
    have ii := mem_sdiff.mp hi
    have iout := (mem_sdiff.mp ii.1).2
    have ne : i ≠ x := fun e => iout (e.symm ▸ xu)
    have nn : ¬ G.Adj x i := fun e =>
      ii.2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,ii.1⟩)
    have d : Disjoint (insert i (insert x W)) (G.neighborFinset i ∩ H) := by
      apply Finset.disjoint_left.mpr
      intro z hz iz
      have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp iz).1
      rcases mem_insert.mp hz with zi|hz
      · exact edge.ne zi.symm
      rcases mem_insert.mp hz with zx|zw
      · subst z; exact nn edge.symm
      have free : z ∉ U ∪ V := fun h => (mem_union.mp h).elim
        (mem_sdiff.mp (mem_inter.mp zw).2).2 (fun h => mem_compl.mp (vl h) (wsub zw))
      exact no ⟨z,free,i,ii.1,(G.mem_neighborFinset _ _).mp (mem_inter.mp zw).1,edge.symm⟩
    have ca := card_le_card (show insert i (insert x W) ∪ (G.neighborFinset i ∩ H) ⊆ H from
      union_subset (insert_subset (ph hi) (insert_subset (uh xu) wsub)) inter_subset_right)
    have nmem : i ∉ insert x W := fun h => (mem_insert.mp h).elim ne ii.2
    rw [card_union_of_disjoint d,card_insert_of_notMem nmem,card_insert_of_notMem wx] at ca
    have big := high i (ph hi)
    have p := parts i
    unfold degIn at *
    omega
  have l1 : (H.card-U.card)*W.card ≤ ∑ i ∈ W, degIn G Hᶜ i := by
    rw [show (H.card-U.card)*W.card = ∑ _ ∈ W, (H.card-U.card) by simp [Nat.mul_comm]]
    exact sum_le_sum many
  have l2 : (W.card+1)*P.card ≤ ∑ i ∈ P, degIn G Hᶜ i := by
    rw [show (W.card+1)*P.card = ∑ _ ∈ P, (W.card+1) by simp [Nat.mul_comm]]
    exact sum_le_sum rem
  have l3 : U.card ≤ ∑ i ∈ U, degIn G Hᶜ i := by
    apply le_trans _ (sum_le_sum (f := fun _ => 1) (g := fun i => degIn G Hᶜ i)
      (fun i hi => ?_))
    · simp
    · have lo := high i (uh hi)
      have a := parts i
      have d : degIn G H i < H.card := by
        apply lt_of_le_of_lt _ (card_erase_lt_of_mem (uh hi))
        exact card_le_card fun w hw => mem_erase.mpr
          ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1).ne.symm,(mem_inter.mp hw).2⟩
      omega
  have split := sum_sdiff ws (f := fun i => degIn G Hᶜ i)
  have split2 := sum_sdiff uh (f := fun i => degIn G Hᶜ i)
  change (∑ i ∈ P, degIn G Hᶜ i) + _ = ∑ i ∈ F, degIn G Hᶜ i at split
  change (∑ i ∈ F, degIn G Hᶜ i) + _ = _ at split2
  have e : (H.card-U.card)*W.card + (W.card+1)*P.card + U.card ≤ (H.card-l-4)*H.card := by omega
  have ei := Int.ofNat_le.mpr e
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,
    Int.natCast_sub (show U.card ≤ H.card by omega),
    Int.natCast_sub (show 4 ≤ H.card-l by omega),Int.natCast_sub (show l ≤ H.card by omega)] at ei
  rw [show (P.card : Int) = (H.card : Int) - U.card - W.card by omega] at ei
  apply le_trans _ ei
  grind
end LKS.Strict580
/-!
# Length certificates for some trees of order 17
Erdős 580, @rafajero with Codex. Theorems here verify the arithmetic only.
The reduction to these tests and the catalog of trees are external.
The DFS criteria follow the LKS-21 and LKS-37 path arguments.
-/
namespace E580.Lengths

/-- Numerical contradiction for a failed two-edge extension. If w = 0
use the lower tail at the low neighbors of the pivot. Otherwise use the
upper bound on the entire cut and disjointness of low neighborhoods. -/
theorem extension {u v w y L M : Nat} (small : u ≤ 3) (few : u+v ≤ 4)
    (size : L ≤ 17) (cut : M ≤ 153) (neigh : 18 ≤ u+v+w+y)
    (lower : y*(7-u) ≤ 17) (disj : w > 0 → y + (17-u) ≤ L)
    (upper : w*(17-u) ≤ M) : False := by
  by_cases e : w = 0
  · have bad := Nat.mul_le_mul (show 14 ≤ y by omega) (show 4 ≤ 7-u by omega)
    omega
  have hh := disj (by omega)
  have bad := Nat.mul_le_mul (show 11 ≤ w by omega) (show 14 ≤ 17-u by omega)
  omega

def test (d h r t low : Nat) : Bool :=
  let j := (r+t-1)/t
  decide (r ≥ 1 ∧ (t = 0 ∨ (t ≤ d ∧
    (2*t*j+2*h ≤ (d+1)*j ∨ low+t*j < (d+1)*j ∨
     (t = 2 ∧ 3 ≤ d ∧ (2*h ≤ (d-2)*r ∨ low < (d-1)*r))))))

def armsX (q sv : Nat) : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | a::as, p, h => test (17-p) h (18-q-h) (a-2) (17-sv) &&
      armsX q sv as (p+(a-1)) (h+(a-1))

def armsY (q sv : Nat) (xs : List Nat) : List Nat → Nat → Nat → Nat → Bool
  | [], _, p, h => armsX q sv xs p h
  | a::as, used, p, h => test (18-used) (h-1) 1 (a-1) (17-sv) &&
      armsY q sv xs as (used+a) (p+(a-1)+(if a=2 then 1 else 0)) (h+(a-1))

def checkPlan (c q : Nat) (xs ys : List Nat) (save : Bool) : Bool :=
  if c = 0 then
    if save then match xs with
      | [] => false
      | a::as => decide (2 ≤ q ∧ 3 ≤ a ∧ a ≤ 10) && armsX q 1 as a (a-1)
    else armsX q 0 xs 1 1
  else if c = 1 ∧ save then match ys with
    | [] => false
    | a::as => decide (3 ≤ a ∧ a ≤ 8) && armsY q 1 xs as (2+a) (1+a) a
  else
    let sv := if save then 1 else 0
    decide (c ≤ 6 ∧ (if c%2 = 1 then (save = true ↔ c ≥ 3) else
      (save = true ↔ c ≥ 4 ∨ q ≥ 2))) &&
      armsY q sv xs ys (c+1) (c+1) (c+1-sv)

def countA (b : Nat) (xs : List Nat) : Nat :=
  (xs.map fun a => (a+1-b)/2).sum

def pairs (b : Nat) (xs : List Nat) : Nat :=
  (xs.filter fun a => decide (2 ≤ a ∧ a%2 = 1-b)).length

def putN (v : Nat) : List Nat → List Nat
  | [] => [v]
  | a::as => if v ≤ a then v::a::as else a::putN v as

def sortN (xs : List Nat) := xs.foldr putN []

def legs (xs : List Nat) := sortN (xs.filter fun a => decide (2 ≤ a))

abbrev Plan := Bool × List Nat × List Nat × Bool

def choice (c q : Nat) (left right : List Nat) (z : Plan) : Bool :=
  let (swap,xs,ys,save) := z
  let a := if swap then right else left
  let b := if swap then left else right
  decide (sortN xs = legs a ∧ sortN ys = legs b) &&
    checkPlan c q xs ys save

/-- b = 1 when the first center belongs to A. The two witnesses are
for q=1 and q=p-1. The latter works throughout 2..p-1 by monotonicity.
For odd connector length the saving in the middle uses a low after one edge. -/
def check (c b p : Nat) (left right : List Nat) (one rest : Plan) : Bool :=
  let b' := (b+c)%2
  let a := b + countA b (c::left) + countA b' right
  let g := pairs b left + pairs b' right
  decide (b ≤ 1 ∧ 3 ≤ p ∧ p ≤ 8 ∧ 8 ≤ a ∧ a ≤ 9 ∧ p+g = a ∧
    c + left.sum + right.sum = 16 ∧ (0 ∉ left) ∧ (0 ∉ right) ∧
    (if c = 0 then ((left.length = 3 ∨ left.length = 4) ∧ right = []) else
     (left.length = 2 ∧ right.length = 2 ∧ (b = 1 ∨ b' = 1 ∨ c = 2)))) &&
    choice c 1 left right one && choice c (p-1) left right rest

theorem T17_00551 : check 0 1 5 [4, 4, 4, 4] []
    (false, [4, 4, 4, 4], [], false) (false, [4, 4, 4, 4], [], false) = true := by decide

theorem T17_01676 : check 0 1 6 [3, 4, 4, 5] []
    (false, [3, 4, 4, 5], [], false) (false, [3, 4, 5, 4], [], false) = true := by decide

theorem T17_02531 : check 0 1 6 [2, 4, 5, 5] []
    (false, [2, 4, 5, 5], [], false) (false, [2, 5, 5, 4], [], false) = true := by decide

theorem T17_04116 : check 0 1 6 [3, 3, 4, 6] []
    (false, [3, 3, 4, 6], [], false) (false, [3, 3, 6, 4], [], false) = true := by decide

theorem T17_04516 : check 0 1 5 [2, 4, 4, 6] []
    (false, [2, 4, 4, 6], [], false) (false, [2, 4, 6, 4], [], false) = true := by decide

theorem T17_05776 : check 0 1 6 [2, 3, 5, 6] []
    (false, [2, 3, 5, 6], [], false) (false, [5, 6, 2, 3], [], true) = true := by decide

theorem T17_06496 : check 0 1 6 [1, 4, 5, 6] []
    (false, [4, 5, 6], [], false) (false, [5, 6, 4], [], false) = true := by decide

theorem T17_08026 : check 0 1 5 [2, 2, 6, 6] []
    (false, [2, 2, 6, 6], [], false) (false, [6, 6, 2, 2], [], true) = true := by decide

theorem T17_09195 : check 1 0 6 [2, 3] [4, 6]
    (true, [6, 4], [2, 3], false) (true, [6, 4], [3, 2], true) = true := by decide

theorem T17_09241 : check 1 0 7 [1, 4] [4, 6]
    (true, [4, 6], [4], true) (true, [6, 4], [4], true) = true := by decide

theorem T17_09265 : check 2 1 5 [2, 2] [4, 6]
    (true, [6, 4], [2, 2], false) (true, [6, 4], [2, 2], true) = true := by decide

theorem T17_09276 : check 2 1 6 [1, 3] [4, 6]
    (true, [4, 6], [3], false) (true, [6, 4], [3], true) = true := by decide

theorem T17_09285 : check 4 1 6 [1, 1] [4, 6]
    (true, [4, 6], [], true) (true, [6, 4], [], true) = true := by decide

theorem T17_11734 : check 0 1 6 [2, 3, 4, 7] []
    (false, [2, 3, 7, 4], [], false) (false, [2, 3, 7, 4], [], false) = true := by decide

theorem T17_12214 : check 0 1 6 [1, 4, 4, 7] []
    (false, [4, 7, 4], [], false) (false, [4, 7, 4], [], false) = true := by decide

theorem T17_13510 : check 0 1 6 [2, 2, 5, 7] []
    (false, [2, 2, 7, 5], [], false) (false, [7, 5, 2, 2], [], true) = true := by decide

theorem T17_15910 : check 1 0 7 [1, 3] [4, 7]
    (true, [4, 7], [3], true) (true, [7, 4], [3], true) = true := by decide

theorem T17_16006 : check 2 1 6 [1, 2] [4, 7]
    (true, [7, 4], [2], false) (true, [7, 4], [2], true) = true := by decide

theorem T17_16054 : check 3 1 7 [1, 1] [4, 7]
    (true, [4, 7], [], true) (true, [7, 4], [], true) = true := by decide

theorem T17_16065 : check 1 0 6 [3, 3] [4, 5]
    (true, [4, 5], [3, 3], true) (true, [5, 4], [3, 3], true) = true := by decide

theorem T17_16073 : check 1 1 6 [2, 4] [4, 5]
    (true, [5, 4], [2, 4], false) (true, [5, 4], [4, 2], true) = true := by decide

theorem T17_16082 : check 1 0 7 [1, 5] [4, 5]
    (true, [4, 5], [5], true) (true, [5, 4], [5], true) = true := by decide

theorem T17_16089 : check 2 1 6 [2, 3] [4, 5]
    (true, [5, 4], [2, 3], false) (true, [5, 4], [2, 3], true) = true := by decide

theorem T17_16093 : check 2 1 6 [1, 4] [4, 5]
    (true, [4, 5], [4], false) (true, [5, 4], [4], true) = true := by decide

theorem T17_16098 : check 3 0 7 [1, 3] [4, 5]
    (true, [4, 5], [3], true) (true, [5, 4], [3], true) = true := by decide

theorem T17_16100 : check 4 1 6 [1, 2] [4, 5]
    (true, [5, 4], [2], true) (true, [5, 4], [2], true) = true := by decide

theorem T17_16101 : check 5 1 7 [1, 1] [4, 5]
    (true, [4, 5], [], true) (true, [5, 4], [], true) = true := by decide

theorem T17_19905 : check 1 0 6 [3, 3] [3, 6]
    (true, [3, 6], [3, 3], true) (false, [3, 3], [3, 6], true) = true := by decide

theorem T17_19913 : check 1 1 6 [2, 4] [3, 6]
    (true, [6, 3], [2, 4], false) (false, [2, 4], [3, 6], true) = true := by decide

theorem T17_24249 : check 0 1 6 [2, 3, 3, 8] []
    (false, [2, 3, 8, 3], [], false) (false, [3, 8, 2, 3], [], true) = true := by decide

theorem T17_25629 : check 0 1 5 [2, 2, 4, 8] []
    (false, [2, 2, 8, 4], [], false) (false, [2, 2, 8, 4], [], false) = true := by decide

theorem T17_26549 : check 0 1 6 [1, 3, 4, 8] []
    (false, [3, 8, 4], [], false) (false, [3, 8, 4], [], false) = true := by decide

theorem T17_27584 : check 2 1 6 [1, 1] [4, 8]
    (true, [8, 4], [], false) (true, [8, 4], [], true) = true := by decide

theorem T17_27613 : check 1 0 6 [3, 4] [4, 4]
    (true, [4, 4], [3, 4], true) (true, [4, 4], [3, 4], true) = true := by decide

theorem T17_27631 : check 1 0 6 [2, 5] [4, 4]
    (true, [4, 4], [2, 5], false) (true, [4, 4], [5, 2], true) = true := by decide

theorem T17_27651 : check 1 0 7 [1, 6] [4, 4]
    (true, [4, 4], [6], true) (true, [4, 4], [6], true) = true := by decide

theorem T17_27662 : check 2 1 6 [3, 3] [4, 4]
    (true, [4, 4], [3, 3], false) (true, [4, 4], [3, 3], true) = true := by decide

theorem T17_27670 : check 2 1 5 [2, 4] [4, 4]
    (true, [4, 4], [2, 4], false) (true, [4, 4], [2, 4], true) = true := by decide

theorem T17_27679 : check 2 1 6 [1, 5] [4, 4]
    (true, [4, 4], [5], false) (true, [4, 4], [5], true) = true := by decide

theorem T17_27686 : check 3 0 6 [2, 3] [4, 4]
    (true, [4, 4], [2, 3], true) (true, [4, 4], [2, 3], true) = true := by decide

theorem T17_27690 : check 3 0 7 [1, 4] [4, 4]
    (true, [4, 4], [4], true) (true, [4, 4], [4], true) = true := by decide

theorem T17_27693 : check 4 1 5 [2, 2] [4, 4]
    (true, [4, 4], [2, 2], true) (true, [4, 4], [2, 2], true) = true := by decide

theorem T17_27695 : check 4 1 6 [1, 3] [4, 4]
    (true, [4, 4], [3], true) (true, [4, 4], [3], true) = true := by decide

theorem T17_27698 : check 6 1 6 [1, 1] [4, 4]
    (true, [4, 4], [], true) (true, [4, 4], [], true) = true := by decide

theorem T17_31753 : check 1 1 6 [3, 4] [3, 5]
    (true, [3, 5], [3, 4], true) (true, [5, 3], [3, 4], true) = true := by decide

theorem T17_31791 : check 1 1 6 [1, 6] [3, 5]
    (true, [3, 5], [6], true) (true, [5, 3], [6], true) = true := by decide

theorem T17_31830 : check 3 1 6 [1, 4] [3, 5]
    (true, [3, 5], [4], true) (true, [5, 3], [4], true) = true := by decide

theorem T17_36410 : check 2 1 5 [2, 4] [2, 6]
    (true, [6, 2], [2, 4], false) (false, [2, 4], [2, 6], true) = true := by decide

theorem T17_37704 : check 1 1 6 [1, 8] [3, 3]
    (true, [3, 3], [8], true) (true, [3, 3], [8], true) = true := by decide

theorem T17_38624 : check 1 1 7 [1, 8] [2, 4]
    (true, [2, 4], [8], true) (true, [2, 4], [8], true) = true := by decide

theorem T17_41873 : check 1 1 7 [1, 7] [3, 4]
    (true, [3, 4], [7], true) (true, [3, 4], [7], true) = true := by decide

theorem T17_41930 : check 2 1 6 [1, 7] [2, 4]
    (true, [2, 4], [7], false) (true, [2, 4], [7], true) = true := by decide

theorem T17_43064 : check 0 1 6 [2, 2, 3, 9] []
    (false, [2, 9, 2, 3], [], false) (false, [2, 9, 3, 2], [], false) = true := by decide

theorem T17_44164 : check 0 1 6 [1, 2, 4, 9] []
    (false, [2, 9, 4], [], false) (false, [2, 9, 4], [], false) = true := by decide

theorem T17_44820 : check 2 1 6 [2, 5] [3, 4]
    (true, [3, 4], [2, 5], false) (true, [3, 4], [2, 5], true) = true := by decide

theorem T17_44840 : check 2 1 6 [1, 6] [3, 4]
    (true, [3, 4], [6], false) (true, [3, 4], [6], true) = true := by decide

theorem T17_44851 : check 3 0 6 [3, 3] [3, 4]
    (true, [3, 4], [3, 3], true) (true, [3, 4], [3, 3], true) = true := by decide

theorem T17_44859 : check 3 1 6 [2, 4] [3, 4]
    (true, [3, 4], [2, 4], true) (true, [3, 4], [2, 4], true) = true := by decide

theorem T17_44868 : check 3 1 7 [1, 5] [3, 4]
    (true, [3, 4], [5], true) (true, [3, 4], [5], true) = true := by decide

theorem T17_44875 : check 4 1 6 [2, 3] [3, 4]
    (true, [3, 4], [2, 3], true) (true, [3, 4], [2, 3], true) = true := by decide

theorem T17_44879 : check 4 1 6 [1, 4] [3, 4]
    (true, [3, 4], [4], true) (true, [3, 4], [4], true) = true := by decide

theorem T17_44884 : check 5 1 7 [1, 3] [3, 4]
    (true, [3, 4], [3], true) (true, [3, 4], [3], true) = true := by decide

theorem T17_44886 : check 6 1 6 [1, 2] [3, 4]
    (true, [3, 4], [2], true) (true, [3, 4], [2], true) = true := by decide

theorem T17_47416 : check 3 1 6 [1, 6] [3, 3]
    (true, [3, 3], [6], true) (true, [3, 3], [6], true) = true := by decide

theorem T17_47424 : check 3 0 7 [1, 6] [2, 4]
    (true, [2, 4], [6], true) (true, [2, 4], [6], true) = true := by decide

theorem T17_47639 : check 0 1 5 [2, 2, 2, 10] []
    (false, [10, 2, 2, 2], [], false) (false, [10, 2, 2, 2], [], false) = true := by decide

theorem T17_47809 : check 0 1 6 [1, 2, 3, 10] []
    (false, [10, 2, 3], [], false) (false, [10, 2, 3], [], true) = true := by decide

theorem T17_48068 : check 0 1 6 [1, 1, 4, 10] []
    (false, [10, 4], [], false) (false, [10, 4], [], false) = true := by decide

theorem T17_48174 : check 4 1 6 [1, 5] [2, 4]
    (true, [2, 4], [5], true) (true, [2, 4], [5], true) = true := by decide

theorem T17_48194 : check 0 1 6 [2, 4, 10] []
    (false, [10, 2, 4], [], false) (false, [10, 4, 2], [], true) = true := by decide

end E580.Lengths
