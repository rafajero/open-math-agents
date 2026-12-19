import FormalConjectures.ErdosProblems.«743»

/-!
A pointwise degree bound for extending a finite forest to a spanning tree.
@rafajero with Codex.
The idea of completing a forest on its original vertex set was also used
in BurrP1B.complete_forest and SumnerCut.exists_orientedTree_of_acyclic.
Here the completion must additionally preserve all degrees of at least two.
The missing-orders argument for R1.H1 was also recorded by @dvolgyes
in Left to Solve note 945045 (open-math-agents issue 182482).
The almost-linear tree theorem is due to Allen, Böttcher, Clemens,
Hladký, Piguet and Taraz. This file does not assume its proof.
-/

namespace GCL743
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem sameDegree (G : SimpleGraph V) (x : V) {a b : Fintype (G.neighborSet x)} :
    @SimpleGraph.degree V G x a = @SimpleGraph.degree V G x b := by
  rw [Subsingleton.elim a b]

theorem smallInComponent (G : SimpleGraph V) (hG : G.IsAcyclic) (x : V) :
    ∃ u, G.Reachable x u ∧ G.degree u ≤ 1 := by
  let C := G.connectedComponentMk x
  have hx : x ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
  have low : ∃ y : C.supp, (G.induce C.supp).degree y ≤ 1 := by
    rcases subsingleton_or_nontrivial C.supp with h | h
    · refine ⟨⟨x, hx⟩, ?_⟩
      exact (degree_lt_card_verts (G := G.induce C.supp) ⟨x,hx⟩).le.trans (Fintype.card_le_one_iff_subsingleton.mpr h)
    · obtain ⟨v,hv⟩ := (hG.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
      refine ⟨v,?_⟩
      exact (sameDegree (G.induce C.supp) v).trans_le hv.le
  obtain ⟨u,hu⟩ := low
  have sub : G.neighborSet u.val ⊆ C.supp :=
    fun _ hy => C.mem_supp_of_adj_mem_supp u.property hy
  rw [degree_induce_of_neighborSet_subset (v := u) sub] at hu
  exact ⟨u, C.reachable_of_mem_supp hx u.property, hu⟩

theorem linkBound (G : SimpleGraph V) (u v : V)
    (hu : G.degree u ≤ 1) (hv : G.degree v ≤ 1) (x : V) :
    (G ⊔ edge u v).degree x ≤ max 2 (G.degree x) := by
  let t := if x = u then v else u
  have inc : (G ⊔ edge u v).neighborFinset x ⊆ insert t (G.neighborFinset x) := by
    intro y hy
    simp only [mem_neighborFinset, sup_adj, edge_adj, Finset.mem_insert] at hy ⊢
    rcases hy with h | ⟨(⟨a,b⟩ | ⟨a,b⟩),ne⟩
    · exact Or.inr h
    · exact Or.inl (by simp [t,a,b])
    · have h : x ≠ u := b ▸ ne
      exact Or.inl (by simp [t,h,b])
  by_cases h : x = u ∨ x = v
  · have hd : G.degree x ≤ 1 := by rcases h with h | h <;> subst x <;> assumption
    have size := (Finset.card_le_card inc).trans (Finset.card_insert_le ..)
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at size
    omega
  · have sub : (G ⊔ edge u v).neighborFinset x ⊆ G.neighborFinset x := by
      intro y hy
      simp only [mem_neighborFinset, sup_adj, edge_adj] at hy ⊢
      exact hy.resolve_right fun e => h (e.1.imp And.left And.left)
    simpa only [card_neighborFinset_eq_degree] using
      (Finset.card_le_card sub).trans (le_max_right 2 _)

theorem completeForest [Nonempty V] (F : SimpleGraph V) (hF : F.IsAcyclic) :
    ∃ T : SimpleGraph V, F ≤ T ∧ T.IsTree ∧ ∀ x, T.degree x ≤ max 2 (F.degree x) := by
  let P (G : SimpleGraph V) := G.IsAcyclic ∧ ∀ x, G.degree x ≤ max 2 (F.degree x)
  obtain ⟨G,sub,hmax⟩ := Finite.exists_le_maximal
    (show P F from ⟨hF, fun x => le_max_right _ _⟩)
  have hg := hmax.prop
  refine ⟨G,sub,⟨⟨?_⟩,hg.1⟩,hg.2⟩
  intro x y
  by_contra h
  obtain ⟨u,hxu,hu⟩ := smallInComponent G hg.1 x
  obtain ⟨v,hyv,hv⟩ := smallInComponent G hg.1 y
  have sep : ¬ G.Reachable u v := fun e => h ((hxu.trans e).trans hyv.symm)
  have ne : u ≠ v := by rintro rfl; exact sep Reachable.rfl
  have ok : P (G ⊔ edge u v) := by
    refine ⟨hg.1.sup_edge_of_not_reachable sep, fun z => ?_⟩
    simpa only [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] using (linkBound G u v hu hv z).trans (max_le (le_max_left ..) (hg.2 z))
  have back : G ⊔ edge u v ≤ G := hmax.le_of_ge ok le_sup_left
  have newEdge : (G ⊔ edge u v).Adj u v :=
    (sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩))
  exact sep (back newEdge).reachable

end GCL743

namespace GCL743
open SimpleGraph Filter Erdos743 Real
open scoped Classical

theorem liftPacking {n : ℕ} (hn : 1 ≤ n) (S : Set ℕ) (sub : ∀ k ∈ S, k ≤ n)
    (F T : (k : ℕ) → SimpleGraph (Fin k))
    (small : ∀ k ∈ S, 2 ≤ k → F k ≤ T k)
    (pack : IsPacking n (Set.Icc 2 n) T) : IsPacking n S F := by
  obtain ⟨f,inj,sep⟩ := pack
  let g (k : S) : Fin k → Fin n :=
    if h : 2 ≤ k.val then f ⟨k.val,h,sub k k.property⟩ else fun _ => ⟨0,hn⟩
  have one {k : ℕ} (h : ¬ 2 ≤ k) (x y : Fin k) : x = y := by
    exact Fin.ext (by omega)
  refine ⟨g,fun k => ?_,fun k l lt => ?_⟩
  · unfold g
    split
    · exact inj _
    · rename_i h
      exact fun x y _ => one h x y
  · by_cases hk : 2 ≤ k.val
    · have hl := hk.trans lt.le
      have pairs := sep ⟨k.val,hk,sub k k.property⟩ ⟨l.val,hl,sub l l.property⟩ lt
      simp only [g,dif_pos hk,dif_pos hl]
      exact pairs.mono (edgeSet_mono (map_monotone _ (small k k.property hk)))
        (edgeSet_mono (map_monotone _ (small l l.property hl)))
    · have empty : ((F k).map (g k)).edgeSet = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro ⟨x,y⟩ h
        obtain ⟨_,u,v,huv,_,_⟩ := (map_adj' (g k) (F k) x y).mp h
        exact huv.ne (one hk u v)
      simp [empty]

def ForestPacking : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (S : Set ℕ) (F : (k : ℕ) → SimpleGraph (Fin k)),
    (∀ k ∈ S, k ≤ n ∧ (F k).IsAcyclic ∧
      ((F k).maxDegree : ℝ) ≤ c * n / Real.log n) → IsPacking n S F

-- The asymptotic estimate follows the argument for TreePacking743.eventual_degree
-- in the public formalization by @wcwishson at 62297f5fbb3c5dc5ceb7901820208242c5dc50d2.
theorem eventuallyTwo {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ c * n / Real.log n := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [(tendsto_log_atTop.comp cast).eventually (eventually_ge_atTop 1),
    cast.eventually (isLittleO_log_id_atTop.def (show 0 < c / 2 by positivity))]
    with n large small
  change 1 ≤ log n at large
  change ‖log (n:ℝ)‖ ≤ c / 2 * ‖(n:ℝ)‖ at small
  have pos := zero_lt_one.trans_le large
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos pos,abs_of_nonneg (Nat.cast_nonneg _)] at small
  exact (le_div_iff₀ pos).mpr (by linarith only [small])

theorem forestsOfTrees
    (h : type_of% @Erdos743.erdos_743.variants.almost_linear_degree) : ForestPacking := by
  obtain ⟨c,hc,pack⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [pack, eventuallyTwo hc, eventually_ge_atTop 1] with n hp two hn
  intro S F hF
  let A (k : ℕ) := if k ∈ S then F k else (⊥ : SimpleGraph (Fin k))
  have fill (k : ℕ) : ∃ U : SimpleGraph (Fin k), A k ≤ U ∧
      (2 ≤ k → U.IsTree ∧ (U.maxDegree : ℝ) ≤ c * n / Real.log n) := by
    by_cases hk : 2 ≤ k
    · let : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
      have prior : (A k).IsAcyclic ∧ ((A k).maxDegree : ℝ) ≤ c * n / Real.log n := by
        unfold A
        split
        · rename_i hs
          exact (hF k hs).2
        · refine ⟨isAcyclic_bot,?_⟩
          simpa using (by linarith : (0 : ℝ) ≤ c * n / Real.log n)
      obtain ⟨U,sub,tree,d⟩ := completeForest (A k) prior.1
      refine ⟨U,sub,fun _ => ⟨tree,?_⟩⟩
      have dmax := U.maxDegree_le_of_forall_degree_le (max 2 (A k).maxDegree)
        (fun x => (d x).trans (max_le_max_left _ (degree_le_maxDegree _ _)))
      apply (Nat.cast_le.mpr dmax).trans
      rw [Nat.cast_max, Nat.cast_ofNat]
      exact max_le two prior.2
    · exact ⟨A k, le_rfl, fun h => (hk h).elim⟩
  choose T sub law using fill
  refine liftPacking hn S (fun k hs => (hF k hs).1) F T ?_ (hp T (fun k hk => law k hk.1))
  intro k hs _
  simpa [A,hs] using sub k

theorem treesOfForests (h : ForestPacking) :
    type_of% @Erdos743.erdos_743.variants.almost_linear_degree := by
  obtain ⟨c,hc,pack⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [pack] with n hp
  intro T hT
  exact hp _ T fun k hk => ⟨hk.2, (hT k hk).1.isAcyclic, (hT k hk).2⟩

theorem forestEquivalence :
    ForestPacking ↔ (type_of% @Erdos743.erdos_743.variants.almost_linear_degree) :=
  ⟨treesOfForests, forestsOfTrees⟩

end GCL743

namespace GCL743
open SimpleGraph Filter Erdos743
open scoped Classical

/-- A single arbitrary guest of a packing in a complete host can be prescribed in full. -/
theorem pinOne {n : ℕ} {S : Set ℕ} {F : (k : ℕ) → SimpleGraph (Fin k)}
    (h : IsPacking n S F) (j : S) (a : Fin j ↪ Fin n) :
    ∃ f : (k : S) → Fin k → Fin n, f j = a ∧ (∀ k, Function.Injective (f k)) ∧
      ∀ k l : S, (k : ℕ) < (l : ℕ) →
        Disjoint ((F k).map (f k)).edgeSet ((F l).map (f l)).edgeSet := by
  obtain ⟨f,inj,sep⟩ := h
  obtain ⟨σ,agree⟩ := Equiv.Perm.exists_extending_pair (f j) a (inj j) a.injective
  refine ⟨fun k => σ.toEmbedding ∘ f k, funext agree,
    fun k => σ.injective.comp (inj k), fun k l lt => ?_⟩
  rw [← SimpleGraph.map_map, ← SimpleGraph.map_map, edgeSet_map, edgeSet_map]
  exact Set.disjoint_image_of_injective σ.toEmbedding.sym2Map.injective (sep k l lt)

/-- Use order j for a prescribed labelled forest. All the other chosen orders then
pack in the complete graph minus those edges. No simultaneous prescriptions are assumed. -/
def ForestReserve : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (S : Set ℕ) (F : (k : ℕ) → SimpleGraph (Fin k))
    (j : ℕ) (a : Fin j ↪ Fin n), j ∉ S →
    (∀ k ∈ insert j S, k ≤ n ∧ (F k).IsAcyclic ∧
      ((F k).maxDegree : ℝ) ≤ c * n / Real.log n) →
    ∃ f : (k : S) → Fin k → Fin n, (∀ k, Function.Injective (f k)) ∧
      (∀ k l : S, (k : ℕ) < (l : ℕ) →
        Disjoint ((F k).map (f k)).edgeSet ((F l).map (f l)).edgeSet) ∧
      ∀ k : S, Disjoint ((F k).map (f k)).edgeSet ((F j).map a).edgeSet

theorem reserveOfForests (h : ForestPacking) : ForestReserve := by
  obtain ⟨c,hc,pack⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [pack] with n hp
  intro S F j a miss good
  let z : ↥(insert j S) := ⟨j, Set.mem_insert j S⟩
  let e (k : S) : ↥(insert j S) := ⟨k, Set.mem_insert_of_mem j k.property⟩
  obtain ⟨f,hz,inj,sep⟩ := pinOne (hp _ F good) z a
  refine ⟨fun k => f (e k), fun k => inj (e k),
    fun k l lt => sep (e k) (e l) lt, fun k => ?_⟩
  have ne : k.val ≠ j := by rintro rfl; exact miss k.property
  change Disjoint ((F (e k)).map (f (e k))).edgeSet ((F z).map a).edgeSet
  rw [← hz]
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact sep (e k) z lt
  · exact (sep z (e k) gt).symm

theorem reserveOfTrees
    (h : type_of% @Erdos743.erdos_743.variants.almost_linear_degree) : ForestReserve :=
  reserveOfForests (forestsOfTrees h)

end GCL743
