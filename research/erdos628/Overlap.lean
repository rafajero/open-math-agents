import Palette

/- Erdős 628 P30. Rafael Jerônimo (@rafajero) with Codex.
   The variable-threshold version of P22 Contact, using the sets of
   omissions and the stable blocks from that file. -/
namespace E628.Overlap
open Finset E628.Block E628.Partners E628.Wide
open E628.UniformCut (holes holeMem stableHoles)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {X S Q : Finset V} {x y : V}

/-- Incomparable omission sets at the ends of an edge leave at least
five boundary points missed by neither endpoint. -/
theorem commonFive (flex : Flex G X S) (st : Stable G S) (sx : S ⊆ X)
    (xx : x ∈ X) (yx : y ∈ X) (e : G.Adj x y)
    (xy : ¬ holes G S x ⊆ holes G S y) (yx' : ¬ holes G S y ⊆ holes G S x) :
    (holes G S x ∪ holes G S y).card + 5 ≤ S.card := by
  by_contra! bad
  let D := fun z => insert z (holes G S z)
  let K := D x ∪ D y
  have sub {z : V} : holes G S z ⊆ S := fun _ h => ((holeMem G).mp h).1
  have kx : K ⊆ X :=
    union_subset (insert_subset xx (sub.trans sx)) (insert_subset yx (sub.trans sx))
  have low : rk G K ≤ 2 := (runion G (D x) (D y)).trans
    (Nat.add_le_add (stableLow G (stableHoles G st)) (stableLow G (stableHoles G st)))
  have kh : holes G S x ∪ holes G S y ⊆ K :=
    union_subset_union (subset_insert _ _) (subset_insert _ _)
  have inc : holes G S x ∪ holes G S y ⊆ S ∩ K :=
    fun _ h => mem_inter.mpr ⟨union_subset sub sub h,kh h⟩
  have small : (S \ K).card ≤ 4 := by
    have b := card_le_card (sdiff_subset_sdiff (Subset.refl S) kh)
    rw [card_sdiff_of_subset (union_subset sub sub)] at b
    omega
  obtain ⟨f,hf,zero⟩ := flex K kx low small
  have dx : x ∈ K := mem_union_left _ (mem_insert_self _ _)
  have dy : y ∈ K := mem_union_right _ (mem_insert_self _ _)
  obtain ⟨u,ux,uy⟩ := not_subset.mp xy
  obtain ⟨v,vy,vx⟩ := not_subset.mp yx'
  have eu : G.Adj y u := by
    by_contra no
    exact uy ((holeMem G).mpr ⟨((holeMem G).mp ux).1,no⟩)
  have ev : G.Adj x v := by
    by_contra no
    exact vx ((holeMem G).mpr ⟨((holeMem G).mp vy).1,no⟩)
  have uk := inc (mem_union_left _ ux)
  have vk := inc (mem_union_right _ vy)
  have ny := hf y dy u (mem_inter.mp uk).2 eu
  have nx := hf x dx v (mem_inter.mp vk).2 ev
  rw [zero u uk] at ny
  rw [zero v vk] at nx
  have diff := hf x dx y dy e
  omega

/-- Count only the new omissions relative to a maximum omission set. -/
theorem extra (flex : Flex G X S) (st : Stable G S) (sx : S ⊆ X)
    (xx : x ∈ X) (yx : y ∈ X) (e : G.Adj x y)
    (mx : (holes G S y).card ≤ (holes G S x).card) :
    (holes G S y \ holes G S x).card ≤ S.card - 5 - (holes G S x).card := by
  by_cases sub : holes G S y ⊆ holes G S x
  · rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty]
    exact Nat.zero_le _
  have rev : ¬ holes G S x ⊆ holes G S y := fun h =>
    sub (eq_of_subset_of_card_le h mx).symm.subset
  have up := commonFive G flex st sx xx yx e rev sub
  have count : (holes G S y \ holes G S x).card + (holes G S x).card =
      (holes G S y ∪ holes G S x).card := card_sdiff_add_card _ _
  rw [union_comm] at count
  omega

/-- The union is bounded either by four full omission sets, or by one
full set and the extra omissions from the three other vertices. -/
theorem unionBound (flex : Flex G X S) (st : Stable G S) (sx : S ⊆ X)
    (qx : Q ⊆ X) (cl : G.IsClique (Q : Set V)) (four : Q.card = 4)
    (xq : x ∈ Q) (mx : ∀ y ∈ Q, (holes G S y).card ≤ (holes G S x).card) :
    let m := (holes G S x).card
    (Q.biUnion (holes G S)).card ≤ min (4 * m) (m + 3 * (S.card - 5 - m)) := by
  intro m
  refine le_min ?_ ?_
  · apply card_biUnion_le.trans
    apply le_trans (sum_le_sum (s:=Q) (g:=fun _ => m) mx)
    rw [sum_const,smul_eq_mul,four]
  · let F := fun y => holes G S y \ holes G S x
    have inc : Q.biUnion (holes G S) ⊆ holes G S x ∪ (Q.erase x).biUnion F := by
      intro s hs
      obtain ⟨y,yq,sy⟩ := mem_biUnion.mp hs
      by_cases h : s ∈ holes G S x
      · exact mem_union_left _ h
      have ne : y ≠ x := fun e => h (e ▸ sy)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨y,mem_erase.mpr ⟨ne,yq⟩,mem_sdiff.mpr ⟨sy,h⟩⟩)
    have localBound : ∀ y ∈ Q.erase x, (F y).card ≤ S.card - 5 - m := by
      intro y hy
      obtain ⟨ne,yq⟩ := mem_erase.mp hy
      exact extra G flex st sx (qx xq) (qx yq) (cl xq yq ne.symm) (mx y yq)
    have total : ((Q.erase x).biUnion F).card ≤ 3 * (S.card - 5 - m) := by
      apply card_biUnion_le.trans
      apply le_trans (sum_le_sum (s:=Q.erase x) (g:=fun _ => S.card - 5 - m) localBound)
      rw [sum_const,smul_eq_mul,card_erase_of_mem xq,four]
    exact ((card_le_card inc).trans (card_union_le _ _)).trans (Nat.add_le_add_left total m)

#print axioms commonFive
#print axioms extra
#print axioms unionBound

/-- For seven to ten boundary vertices a four-clique of contacts
has a common neighbour in the boundary. -/
theorem sharedFour (flex : Flex G X S) (st : Stable G S) (sx : S ⊆ X)
    (big : 7 ≤ S.card) (small : S.card ≤ 10) (qx : Q ⊆ X)
    (cl : G.IsClique (Q : Set V)) (four : Q.card = 4)
    (touch : ∀ x ∈ Q, ∃ s ∈ S, G.Adj x s) : ∃ s ∈ S, ∀ x ∈ Q, G.Adj x s := by
  obtain ⟨x,xq,mx⟩ := exists_max_image Q (fun u => (holes G S u).card)
    (card_pos.mp (by omega))
  obtain ⟨t,ts,xt⟩ := touch x xq
  have strict : (holes G S x).card < S.card := by
    have sub : holes G S x ⊆ S.erase t := by
      intro z hz
      obtain ⟨zs,no⟩ := (holeMem G).mp hz
      exact mem_erase.mpr ⟨fun e => no (e.symm ▸ xt),zs⟩
    exact (card_le_card sub).trans_lt (card_erase_lt_of_mem ts)
  have bound := unionBound G flex st sx qx cl four xq mx
  have few : (Q.biUnion (holes G S)).card < S.card := by
    dsimp only at bound
    omega
  obtain ⟨s,ss,notMissed⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨s,ss,?_⟩
  intro y yq
  by_contra miss
  exact notMissed (mem_biUnion.mpr ⟨y,yq,(holeMem G).mpr ⟨ss,miss⟩⟩)

/-- This is the contact bound required by the collapse step. -/
theorem contactCap (flex : Flex G X S) (st : Stable G S) (sx : S ⊆ X)
    (big : 7 ≤ S.card) (small : S.card ≤ 10)
    (cap : ∀ D ⊆ X, G.IsClique (D : Set V) → D.card ≤ 4) :
    ∀ Q ⊆ X \ S, G.IsClique (Q : Set V) →
      (∀ x ∈ Q, ∃ s ∈ S, G.Adj x s) → Q.card ≤ 3 := by
  intro D dz cl touch
  have dx := dz.trans sdiff_subset
  have up := cap D dx cl
  by_contra! bad
  have four : D.card = 4 := by omega
  obtain ⟨s,ss,hit⟩ := sharedFour G flex st sx big small dx cl four touch
  have no : s ∉ D := fun sd => (mem_sdiff.mp (dz sd)).2 ss
  have co : s ∈ common G X D := (commonMem G).mpr
    ⟨mem_sdiff.mpr ⟨sx ss,no⟩,fun u hu => (hit u hu).symm⟩
  have one : G.IsClique (↑({s} : Finset V) : Set V) :=
    fun _ hu _ hv ne => False.elim (ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
  have larger := enlargeClique G cl (singleton_subset_iff.mpr co) one
  have count := cap _ (union_subset dx (singleton_subset_iff.mpr (sx ss))) larger
  rw [union_comm,singleton_union,card_insert_of_notMem no] at count
  omega

#print axioms sharedFour
#print axioms contactCap
end E628.Overlap
