import Uniform

/- Erdős 628 P22. Rafael Jerônimo (@rafajero) with Codex.
   The monochromatic-trace restriction controls how a clique meets S. -/
namespace E628.UniformCut
open Finset E628.Block E628.Partners

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {X S B Q : Finset V} {x y p : V}

/-- Points of the boundary missed by x. -/
noncomputable def holes (S : Finset V) (x : V) : Finset V := by
  classical
  exact S.filter fun p => ¬ G.Adj x p

omit [Fintype V] [DecidableEq V] in
theorem holeMem : p ∈ holes G S x ↔ p ∈ S ∧ ¬ G.Adj x p := by
  classical
  unfold holes
  exact mem_filter

omit [Fintype V] in
theorem stableHoles (st : Stable G S) : Stable G (insert x (holes G S x)) := by
  intro u hu v hv e
  rcases mem_insert.mp hu with rfl|h <;> rcases mem_insert.mp hv with rfl|k
  · exact e.ne rfl
  · exact ((holeMem G).mp k).2 e
  · exact ((holeMem G).mp h).2 e.symm
  · exact st u ((holeMem G).mp h).1 v ((holeMem G).mp k).1 e

/-- Incomparable contact sets on an edge miss at most two points in
total. Indeed the two endpoints must both take the nonzero colour. -/
theorem incomparableBound (unif : Uniform G X S) (st : Stable G S) (sx : S ⊆ X)
    (xx : x ∈ X) (yx : y ∈ X) (e : G.Adj x y)
    (xy : ¬ holes G S x ⊆ holes G S y) (yx' : ¬ holes G S y ⊆ holes G S x) :
    (holes G S x ∪ holes G S y).card ≤ 2 := by
  by_contra! large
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
  obtain ⟨f,hf,zero⟩ := unif K kx low (large.trans_le (card_le_card inc))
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

/-- On an edge, a set of at least two omissions contains any no-larger
omission set at the opposite endpoint. -/
theorem nested (unif : Uniform G X S) (st : Stable G S) (sx : S ⊆ X)
    (xx : x ∈ X) (yx : y ∈ X) (e : G.Adj x y)
    (large : 2 ≤ (holes G S x).card)
    (size : (holes G S y).card ≤ (holes G S x).card) : holes G S y ⊆ holes G S x := by
  by_contra no
  have rev : ¬ holes G S x ⊆ holes G S y := fun sub =>
    no (eq_of_subset_of_card_le sub size).symm.subset
  have up := incomparableBound G unif st sx xx yx e rev no
  obtain ⟨z,zy,zx⟩ := not_subset.mp no
  have inc : insert z (holes G S x) ⊆ holes G S x ∪ holes G S y :=
    insert_subset (mem_union_right _ zy) subset_union_left
  have bound := (card_le_card inc).trans up
  rw [card_insert_of_notMem zx] at bound
  omega

#print axioms holes
#print axioms holeMem
#print axioms stableHoles
#print axioms incomparableBound
#print axioms nested

/-- Every clique smaller than the boundary, whose vertices each touch
the boundary, has a single common neighbour on it. -/
theorem shared (unif : Uniform G X S) (st : Stable G S) (sx : S ⊆ X)
    (qx : Q ⊆ X) (cl : G.IsClique (Q : Set V))
    (touch : ∀ x ∈ Q, ∃ s ∈ S, G.Adj x s) (size : Q.card < S.card) :
    ∃ s ∈ S, ∀ x ∈ Q, G.Adj x s := by
  by_cases all : ∀ x ∈ Q, (holes G S x).card ≤ 1
  · have few : (Q.biUnion (holes G S)).card ≤ Q.card := by
      apply card_biUnion_le.trans
      apply le_trans (sum_le_sum (s:=Q) (g:=fun _ => 1) all)
      simp
    obtain ⟨s,ss,no⟩ := exists_mem_notMem_of_card_lt_card (few.trans_lt size)
    refine ⟨s,ss,?_⟩
    intro x xq
    by_contra miss
    exact no (mem_biUnion.mpr ⟨x,xq,(holeMem G).mpr ⟨ss,miss⟩⟩)
  push Not at all
  obtain ⟨z,zq,large⟩ := all
  obtain ⟨x,xq,mx⟩ := exists_max_image Q (fun u => (holes G S u).card) ⟨z,zq⟩
  obtain ⟨s,ss,e⟩ := touch x xq
  refine ⟨s,ss,?_⟩
  intro y yq
  by_cases eq : x = y
  · exact eq ▸ e
  have sub := nested G unif st sx (qx xq) (qx yq) (cl xq yq eq)
    (large.trans_le (mx z zq)) (mx y yq)
  by_contra miss
  exact ((holeMem G).mp (sub ((holeMem G).mpr ⟨ss,miss⟩))).2 e

/-- When the ambient clique cap is four and the boundary has size seven,
the vertices on the B side touching the boundary have clique cap three. -/
theorem contactCap (unif : Uniform G X S) (st : Stable G S) (sx : S ⊆ X)
    (bx : B ⊆ X) (ds : Disjoint B S) (sz : S.card = 7)
    (cap : ∀ D ⊆ X, G.IsClique (D : Set V) → D.card ≤ 4) :
    ∀ Q ⊆ B, G.IsClique (Q : Set V) → (∀ x ∈ Q, ∃ s ∈ S, G.Adj x s) → Q.card ≤ 3 := by
  intro D db cl touch
  have dx := db.trans bx
  have sm := cap D dx cl
  obtain ⟨s,ss,hit⟩ := shared G unif st sx dx cl touch (by omega)
  have no : s ∉ D := fun sd => disjoint_left.mp ds (db sd) ss
  have co : s ∈ common G X D := (commonMem G).mpr
    ⟨mem_sdiff.mpr ⟨sx ss,no⟩,fun u hu => (hit u hu).symm⟩
  have one : G.IsClique (↑({s} : Finset V) : Set V) :=
    fun _ hu _ hv ne => False.elim (ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
  have big := enlargeClique G cl (singleton_subset_iff.mpr co) one
  have count := cap _ (union_subset dx (singleton_subset_iff.mpr (sx ss))) big
  rw [union_comm,singleton_union,card_insert_of_notMem no] at count
  omega

#print axioms shared
#print axioms contactCap
end E628.UniformCut
