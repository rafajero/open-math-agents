import Parent

/-!
# LKS-12. Low-vertex expansion in a smallest median counterexample

@rafajero with Codex. The deletion argument adapts @PhantasticUniverse's
Lemma 5 in `blw_step` (the R1.H2 proof). Reindexing uses the induced-graph
degree and copy lemmas from Mathlib.
-/

open SimpleGraph Finset LKS_H2

namespace LKS.Minimal

variable {n k : ℕ} {T : SimpleGraph (Fin (k+1))} {G : SimpleGraph (Fin n)}

/-- Vertices of degree at least the prescribed threshold. -/
def high (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : Finset (Fin n) :=
  univ.filter fun x => k ≤ G.degree x

/-- A host with the median-degree property that omits the fixed graph. -/
def IsCounterexample (T : SimpleGraph (Fin (k+1))) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Prop :=
  0 < n ∧ n ≤ 2*(high G k).card ∧ ¬ Nonempty (T.Copy G)

/-- The fixed graph has a median counterexample of a given positive order. -/
def BadOrder (T : SimpleGraph (Fin (k+1))) (n : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (dec : DecidableRel G.Adj), @IsCounterexample n k T G dec

/-- A median counterexample of smallest positive order for the fixed graph. -/
def IsMinimal (T : SimpleGraph (Fin (k+1))) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Prop :=
  IsCounterexample T G ∧ ∀ m < n, ¬ BadOrder T m

/-- Existence of a smallest counterexample, with order at most that of
the given counterexample. -/
theorem exists_minimal [DecidableRel G.Adj] (fail : IsCounterexample T G) :
    ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (dec : DecidableRel J.Adj),
      m ≤ n ∧ @IsMinimal m k T J dec := by
  classical
  have existsBad : ∃ m, BadOrder T m := ⟨n,G,inferInstance,fail⟩
  obtain ⟨J,dec,failJ⟩ := Nat.find_spec existsBad
  exact ⟨Nat.find existsBad,J,dec,Nat.find_min' existsBad ⟨G,inferInstance,fail⟩,
    failJ,fun _ hm => Nat.find_min existsBad hm⟩

/-- Reindex a nonempty induced subgraph on a finset. Its retained high
vertices certify the median hypothesis if all their neighbors are retained. -/
theorem restrict_failure [DecidableRel G.Adj] (R K : Finset (Fin n))
    (nonempty : R.Nonempty) (sub : K ⊆ R)
    (keep : ∀ x ∈ K, G.neighborFinset x ⊆ R)
    (large : ∀ x ∈ K, k ≤ G.degree x) (median : R.card ≤ 2*K.card)
    (fail : ¬ Nonempty (T.Copy G)) :
    BadOrder T R.card := by
  classical
  let G₀ := G.induce (R : Set (Fin n))
  let e : (R : Type) ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  let J := G₀.comap e.symm
  let iso : J ≃g G₀ := SimpleGraph.Iso.comap e.symm G₀
  let embed : (K : Type) ↪ Fin R.card :=
    ⟨fun x => e ⟨x.val,sub x.property⟩,fun x y eq =>
      Subtype.ext (congrArg (fun v : (R : Type) => v.val) (e.injective eq))⟩
  let kept := K.attach.map embed
  have kept_card : kept.card = K.card := by simp [kept]
  have retained (x : (K : Type)) : J.degree (embed x) = G.degree x.val := by
    let v : (R : Type) := ⟨x.val,sub x.property⟩
    have keeps : G.neighborSet v ⊆ (R : Set (Fin n)) := fun u hu =>
      keep x.val x.property ((G.mem_neighborFinset _ _).mpr hu)
    have eq := iso.degree_eq (e v)
    change G₀.degree (e.symm (e v)) = J.degree (e v) at eq
    rw [e.symm_apply_apply] at eq
    have preserve : G₀.degree v = G.degree v.val := by
      have h := SimpleGraph.degree_induce_of_neighborSet_subset
        (G := G) (s := (R : Set (Fin n))) (v := v) keeps
      unfold SimpleGraph.degree at h ⊢
      convert h using 2
      ext a
      simp only [SimpleGraph.mem_neighborFinset]
      rfl
    exact eq.symm.trans preserve
  have highCount : K.card ≤ (high J k).card := by
    rw [← kept_card]
    apply card_le_card
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_map.mp hz
    exact mem_filter.mpr ⟨mem_univ _,by rw [retained]; exact large x.val x.property⟩
  let mapBack := (SimpleGraph.Copy.induce G (R : Set (Fin n))).comp iso.toCopy
  exact ⟨J,inferInstance,card_pos.mpr nonempty,median.trans (Nat.mul_le_mul_left _ highCount),
    fun ⟨copy⟩ => fail ⟨mapBack.comp copy⟩⟩

variable [DecidableRel G.Adj]

/-- The high vertices adjacent to at least one vertex of a given set. -/
noncomputable def highNeighbors (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (A : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (high G k).filter fun h => ∃ a ∈ A, G.Adj a h

/-- Each nonempty set of low vertices has strictly more than half as
many high neighbors. Edges between low vertices are irrelevant. -/
theorem low_expansion (minimal : IsMinimal T G) (A : Finset (Fin n))
    (nonempty : A.Nonempty) (low : A ⊆ (high G k)ᶜ) :
    A.card < 2*(highNeighbors G k A).card := by
  classical
  by_contra! many
  let H := high G k
  let N := highNeighbors G k A
  let R := univ \ A
  let K := H \ N
  have hR : H ⊆ R := fun x hx => mem_sdiff.mpr ⟨mem_univ _,fun xa => mem_compl.mp (low xa) hx⟩
  have nH : N ⊆ H := filter_subset _ _
  have pos : H.Nonempty := card_pos.mp (by
    have := minimal.1.1
    have : n ≤ 2*H.card := minimal.1.2.1
    omega)
  have rCard : R.card+A.card = n := by
    simpa [R] using card_sdiff_add_card_eq_card (subset_univ A)
  have kCard := card_sdiff_add_card_eq_card nH
  have enough : R.card ≤ 2*K.card := by
    have : n ≤ 2*H.card := minimal.1.2.1
    change 2*N.card ≤ A.card at many
    change K.card+N.card = H.card at kCard
    omega
  have preserve (x) (hx : x ∈ K) : G.neighborFinset x ⊆ R := by
    intro a ha
    obtain ⟨xh,xn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun aa => xn
      (mem_filter.mpr ⟨xh,a,aa,((G.mem_neighborFinset _ _).mp ha).symm⟩)⟩
  have less : R.card < n := by have := card_pos.mpr nonempty; omega
  exact minimal.2 R.card less
    (restrict_failure R K (pos.mono hR) (sdiff_subset.trans hR) preserve
      (fun x hx => (mem_filter.mp ((mem_sdiff.mp hx).1 : x ∈ H)).2) enough minimal.1.2.2)

/-- The low vertices with no neighbor in the high set outside `S`. -/
noncomputable def privateLows (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (high G k)ᶜ.filter fun x => ∀ h ∈ high G k \ S, ¬G.Adj x h

/-- When the private low set is nonempty, expansion bounds it by twice
the size of its allowed high set. -/
theorem private_lt_of_nonempty (minimal : IsMinimal T G) (S : Finset (Fin n))
    (nonempty : (privateLows G k S).Nonempty) :
    (privateLows G k S).card < 2*S.card := by
  have expands := low_expansion minimal _ nonempty (filter_subset _ _)
  have sub : highNeighbors G k (privateLows G k S) ⊆ S := by
    intro h hh
    obtain ⟨hH,x,hx,adj⟩ := mem_filter.mp hh
    by_contra hs
    exact (mem_filter.mp hx).2 h (mem_sdiff.mpr ⟨hH,hs⟩) adj
  exact expands.trans_le (Nat.mul_le_mul_left _ (card_le_card sub))

/-- For any nonempty `S` the private low set is smaller than twice `S`. -/
theorem private_lt (minimal : IsMinimal T G) (S : Finset (Fin n)) (nonempty : S.Nonempty) :
    (privateLows G k S).card < 2*S.card := by
  by_cases h : (privateLows G k S).Nonempty
  · exact private_lt_of_nonempty minimal S h
  have zero : (privateLows G k S).card = 0 := by simpa using not_nonempty_iff_eq_empty.mp h
  rw [zero]
  have := card_pos.mpr nonempty
  omega

/-- In particular every low vertex has at least one high neighbor. -/
theorem private_empty (minimal : IsMinimal T G) : privateLows G k ∅ = ∅ := by
  by_contra h
  have impossible := private_lt_of_nonempty minimal ∅ (nonempty_iff_ne_empty.mpr h)
  simp at impossible

/-- From any counterexample satisfying the median condition, obtain a smallest
counterexample satisfying the strict low expansion and private-set bounds. -/
theorem reduction (hn : 0 < n) (median : n ≤ 2*(high G k).card)
    (fail : ¬ Nonempty (T.Copy G)) :
    ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (dec : DecidableRel J.Adj),
      m ≤ n ∧ @IsMinimal m k T J dec ∧
      (∀ A : Finset (Fin m), A.Nonempty → A ⊆ (@high m J dec k)ᶜ →
        A.card < 2*(@highNeighbors m J dec k A).card) ∧
      (∀ S : Finset (Fin m), S.Nonempty → (@privateLows m J dec k S).card < 2*S.card) ∧
      @privateLows m J dec k ∅ = ∅ := by
  obtain ⟨m,J,dec,le,minimal⟩ := exists_minimal (T := T) (G := G) ⟨hn,median,fail⟩
  exact ⟨m,J,dec,le,minimal,@low_expansion m k T J dec minimal,
    @private_lt m k T J dec minimal,@private_empty m k T J dec minimal⟩

/-- A cover of the bipartite graph from low neighbors of a high vertex
to the other highs bounds its degree. This applies to any cover. -/
theorem contact_cover_bound (minimal : IsMinimal T G) {u : Fin n} (uh : u ∈ high G k)
    (C B : Finset (Fin n))
    (highSide : C ⊆ (high G k).erase u)
    (lowSide : B ⊆ G.neighborFinset u ∩ (high G k)ᶜ)
    (covers : ∀ y ∈ (G.neighborFinset u ∩ (high G k)ᶜ) \ B,
      ∀ z ∈ (high G k).erase u, G.Adj y z → z ∈ C) :
    k ≤ degIn G (high G k) u + B.card + 2*C.card + 1 := by
  let H := high G k
  let A := G.neighborFinset u ∩ Hᶜ
  let S := insert u C
  have uc : u ∉ C := fun hc => (mem_erase.mp (highSide hc)).1 rfl
  have sCard : S.card = C.card+1 := card_insert_of_notMem uc
  have sub : A \ B ⊆ privateLows G k S := by
    intro y hy
    refine mem_filter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hy).1).2,?_⟩
    intro z hz yz
    obtain ⟨zh,zs⟩ := mem_sdiff.mp hz
    have zu : z ≠ u := fun e => zs (mem_insert.mpr (.inl e))
    exact zs (mem_insert_of_mem (covers y hy z (mem_erase.mpr ⟨zu,zh⟩) yz))
  have bound := (card_le_card sub).trans_lt (private_lt minimal S (insert_nonempty _ _))
  have lows := card_sdiff_add_card_eq_card lowSide
  change (A \ B).card + B.card = A.card at lows
  have highDegree : k ≤ G.degree u := (mem_filter.mp uh).2
  have dh : Disjoint H Hᶜ := disjoint_compl_right
  have split := degIn_union_of_disjoint G dh u
  rw [union_compl,degIn_univ] at split
  change G.degree u = degIn G H u + A.card at split
  change k ≤ degIn G H u + B.card + 2*C.card + 1
  omega

end LKS.Minimal
