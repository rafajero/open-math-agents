import Minimal

/-!
# LKS-13. Contacts from low-vertex expansion

@rafajero with Codex. These are the local expansion arguments in §4 of
the written proof for terminal paths.
-/

open SimpleGraph Finset LKS_H2
open LKS.Minimal (high highNeighbors)
open LKS.Contacts (contact)

namespace LKS.Extend

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The strict low-vertex expansion of Bazgan, Li and Woźniak. -/
def Expands (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → A ⊆ (high G k)ᶜ →
    A.card < 2*(highNeighbors G k A).card

/-- The vertex itself takes up one position without contributing to its degree. -/
theorem internal_degree_add_one {K : Finset (Fin n)} {z : Fin n} (zk : z ∈ K) :
    degIn G K z + 1 ≤ K.card := by
  have sub : G.neighborFinset z ∩ K ⊆ K.erase z := by
    intro y hy
    obtain ⟨zy,yk⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp zy).ne.symm,yk⟩
  exact (Nat.add_le_add_right (card_le_card sub) 1).trans_eq (card_erase_add_one zk)

omit [DecidableRel G.Adj] in
/-- A contact is symmetric when both directions use the same allowed middle vertices. -/
theorem contact_symm {L : Finset (Fin n)} {x y : Fin n}
    (h : contact G (fun a b => G.Adj a b) L x y) :
    contact G (fun a b => G.Adj a b) L y x := by
  rcases h with edge | ⟨z,zl,xz,yz⟩
  · exact .inl edge.symm
  exact .inr ⟨z,zl,yz,xz⟩

/-- A used high vertex with at most one reachable reserved origin can
be extended to a fresh high vertex directly or through a fresh low. -/
theorem extend_high (k : ℕ) (expands : Expands G k) (K U : Finset (Fin n))
    (dis : Disjoint K U) {z : Fin n} (zk : z ∈ K) (zh : z ∈ high G k)
    (room : 3*K.card+2 ≤ k)
    (one : ∀ u ∈ U, ∀ v ∈ U,
      contact G G.Adj ((K ∪ U)ᶜ ∩ (high G k)ᶜ) z u →
      contact G G.Adj ((K ∪ U)ᶜ ∩ (high G k)ᶜ) z v → u = v) :
    ∃ t ∈ (K ∪ U)ᶜ, t ∈ high G k ∧
      contact G G.Adj ((K ∪ U)ᶜ ∩ (high G k)ᶜ) z t := by
  classical
  let H := high G k
  let Z := (K ∪ U)ᶜ
  let Y := G.neighborFinset z ∩ Z
  let R := U.filter (contact G G.Adj (Z ∩ Hᶜ) z)
  have rCard : R.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨uu,zu⟩ := mem_filter.mp hu
    obtain ⟨vu,zv⟩ := mem_filter.mp hv
    exact one u uu v vu zu zv
  have inside := internal_degree_add_one (G := G) zk
  have reserved : degIn G U z ≤ 1 := by
    apply le_trans (card_le_card (show G.neighborFinset z ∩ U ⊆ R from ?_)) rCard
    intro u hu
    obtain ⟨zu,uu⟩ := mem_inter.mp hu
    exact mem_filter.mpr ⟨uu,.inl ((G.mem_neighborFinset _ _).mp zu)⟩
  have split : G.degree z = degIn G K z + degIn G U z + Y.card := by
    have separate : Disjoint (K ∪ U) (K ∪ U)ᶜ := disjoint_compl_right
    have h := degIn_union_of_disjoint G separate z
    rw [union_compl,degIn_univ,degIn_union_of_disjoint G dis] at h
    exact h
  have highDegree : k ≤ G.degree z := (mem_filter.mp zh).2
  have yn : Y.Nonempty := card_pos.mp (by omega)
  by_contra none
  have low : Y ⊆ Hᶜ := by
    intro y yy
    obtain ⟨zy,yz⟩ := mem_inter.mp yy
    refine mem_compl.mpr fun yh => none ⟨y,yz,yh,?_⟩
    exact .inl ((G.mem_neighborFinset _ _).mp zy)
  have near : highNeighbors G k Y ⊆ K ∪ R := by
    intro t ht
    obtain ⟨th,y,yy,yt⟩ := mem_filter.mp ht
    obtain ⟨zy,yz⟩ := mem_inter.mp yy
    have c : contact G G.Adj (Z ∩ Hᶜ) z t :=
      .inr ⟨y,mem_inter.mpr ⟨yz,low yy⟩,(G.mem_neighborFinset _ _).mp zy,yt.symm⟩
    by_cases tk : t ∈ K
    · exact mem_union_left _ tk
    by_cases tu : t ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨tu,c⟩)
    exact (none ⟨t,mem_compl.mpr (fun h => (mem_union.mp h).elim tk tu),th,c⟩).elim
  have small := (card_le_card near).trans (card_union_le K R)
  have expand := expands Y yn low
  omega

/-- The local extension applies to every minimum-order median counterexample. -/
theorem extend_in_minimal {k : ℕ} {T : SimpleGraph (Fin (k+1))}
    (minimal : LKS.Minimal.IsMinimal T G) (K U : Finset (Fin n))
    (dis : Disjoint K U) {z : Fin n} (zk : z ∈ K) (zh : z ∈ high G k)
    (room : 3*K.card+2 ≤ k)
    (one : ∀ u ∈ U, ∀ v ∈ U,
      contact G G.Adj ((K ∪ U)ᶜ ∩ (high G k)ᶜ) z u →
      contact G G.Adj ((K ∪ U)ᶜ ∩ (high G k)ᶜ) z v → u = v) :
    ∃ t ∈ (K ∪ U)ᶜ, t ∈ high G k ∧
      contact G G.Adj ((K ∪ U)ᶜ ∩ (high G k)ᶜ) z t :=
  extend_high k (LKS.Minimal.low_expansion minimal) K U dis zk zh room one

omit [DecidableRel G.Adj] in
/-- A contact using a smaller set of allowed middle vertices is also
valid using a larger set. -/
theorem contact_mono {L L' : Finset (Fin n)} (sub : L ⊆ L') {x y : Fin n}
    (h : contact G G.Adj L x y) : contact G G.Adj L' x y := by
  rcases h with edge | ⟨z,zl,xz,yz⟩
  · exact .inl edge
  exact .inr ⟨z,sub zl,xz,yz⟩

/-- The used set apart from the reserved origins has size at most
`q+2s` under the cardinalities from the terminal-path argument. -/
theorem occupied_bound (A U W F : Finset (Fin n)) (ua : U ⊆ A)
    (M q s g w a b : ℕ)
    (aCard : A.card+s ≤ M) (uCard : M ≤ U.card+q+2*g)
    (wCard : W.card ≤ w) (fCard : F.card ≤ a+b)
    (balance : w+a = s) (paths : g ≤ w) (branches : b ≤ a) :
    ((A \ U) ∪ W ∪ F).card ≤ q+2*s := by
  have first := card_union_le (A \ U) W
  have second := card_union_le ((A \ U) ∪ W) F
  have rest := card_sdiff_add_card_eq_card ua
  omega

/-- Apply the extension rule with the used-set budget from the terminal
path construction. The uniqueness condition may use the original exterior. -/
theorem extend_terminal (k : ℕ) (expands : Expands G k) (A U W F : Finset (Fin n))
    (ua : U ⊆ A) (wa : Disjoint W A) (outside : F ⊆ (A ∪ W)ᶜ)
    (M q s g w a b S : ℕ)
    (aCard : A.card+s ≤ M) (uCard : M ≤ U.card+q+2*g)
    (wCard : W.card ≤ w) (fCard : F.card ≤ a+b)
    (balance : w+a = s) (paths : g ≤ w) (branches : b ≤ a)
    (shortage : s ≤ S) (room : 3*(q+2*S)+2 ≤ k)
    {z : Fin n} (zf : z ∈ F) (zh : z ∈ high G k)
    (one : ∀ u ∈ U, ∀ v ∈ U,
      contact G G.Adj ((A ∪ W)ᶜ ∩ (high G k)ᶜ) z u →
      contact G G.Adj ((A ∪ W)ᶜ ∩ (high G k)ᶜ) z v → u = v) :
    ∃ t ∈ (A ∪ W)ᶜ \ F, t ∈ high G k ∧
      contact G G.Adj (((A ∪ W)ᶜ \ F) ∩ (high G k)ᶜ) z t := by
  let K := (A \ U) ∪ W ∪ F
  have dis : Disjoint K U := by
    apply Finset.disjoint_left.mpr
    intro x hx xu
    have xa := ua xu
    rcases mem_union.mp hx with hx | xf
    · rcases mem_union.mp hx with hx | xw
      · exact (mem_sdiff.mp hx).2 xu
      exact Finset.disjoint_left.mp wa xw xa
    exact mem_compl.mp (outside xf) (mem_union_left _ xa)
  have combined : K ∪ U = (A ∪ W) ∪ F := by
    ext x
    by_cases hu : x ∈ U
    · simp [K,hu,ua hu]
    simp [K,hu]
  have fresh : (K ∪ U)ᶜ = (A ∪ W)ᶜ \ F := by
    rw [combined]
    ext x
    simp [and_assoc]
  have budget : 3*K.card+2 ≤ k := by
    have count : K.card ≤ q+2*s :=
      occupied_bound A U W F ua M q s g w a b aCard uCard wCard fCard balance paths branches
    omega
  rw [← fresh]
  refine extend_high k expands K U dis (mem_union_right _ zf) zh budget ?_
  intro u uu v vu zu zv
  have sub : (K ∪ U)ᶜ ∩ (high G k)ᶜ ⊆ (A ∪ W)ᶜ ∩ (high G k)ᶜ := by
    rw [fresh]
    exact inter_subset_inter_right sdiff_subset
  exact one u uu v vu (contact_mono sub zu) (contact_mono sub zv)

/-- Origins with a direct or indirect contact to a high vertex in the
exterior, using only exterior low middle vertices. -/
noncomputable def usable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (U Z : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact U.filter fun u => ∃ z ∈ Z ∩ high G k, contact G G.Adj (Z ∩ (high G k)ᶜ) u z

/-- Expose the exterior high contact certifying usability. -/
theorem mem_usable_iff (k : ℕ) (U Z : Finset (Fin n)) (u : Fin n) :
    u ∈ usable G k U Z ↔
      u ∈ U ∧ ∃ z ∈ Z ∩ high G k, contact G G.Adj (Z ∩ (high G k)ᶜ) u z := by
  classical
  unfold usable
  exact mem_filter

/-- Each unusable origin needs its own set of exterior low vertices.
Their total size is limited by expansion toward the reserved set. -/
theorem unusable_bound (k : ℕ) (expands : Expands G k) (K U : Finset (Fin n))
    (reserved : U ⊆ K) (highU : U ⊆ high G k) (quota : ℕ) (positive : 0 < quota)
    (budget : K.card+quota ≤ k+1)
    (unique : ∀ y ∈ Kᶜ, ∀ u ∈ U, ∀ v ∈ U, G.Adj y u → G.Adj y v → u = v)
    (nonempty : (U \ usable G k U Kᶜ).Nonempty) :
    quota*(U \ usable G k U Kᶜ).card < 2*K.card := by
  let B := U \ usable G k U Kᶜ
  let N (u : Fin n) := G.neighborFinset u ∩ Kᶜ
  let Y := B.biUnion N
  have degree (u) (ub : u ∈ B) : quota ≤ (N u).card := by
    have uu := (mem_sdiff.mp ub).1
    have minimum := (mem_filter.mp (highU uu)).2
    have inside := internal_degree_add_one (G := G) (reserved uu)
    have dis : Disjoint K Kᶜ := disjoint_compl_right
    have split := degIn_union_of_disjoint G dis u
    rw [union_compl,degIn_univ] at split
    change G.degree u = degIn G K u + (N u).card at split
    omega
  have separate : (B : Set (Fin n)).PairwiseDisjoint N := by
    intro u hu v hv ne
    apply Finset.disjoint_left.mpr
    intro y yu yv
    obtain ⟨uy,out⟩ := mem_inter.mp yu
    have vy := (mem_inter.mp yv).1
    exact ne (unique y out u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1
      ((G.mem_neighborFinset _ _).mp uy).symm ((G.mem_neighborFinset _ _).mp vy).symm)
  have atLeast : quota*B.card ≤ Y.card := by
    change quota*B.card ≤ (B.biUnion N).card
    rw [card_biUnion separate]
    calc
      quota*B.card = ∑ _ ∈ B, quota := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ B, (N u).card := sum_le_sum degree
  have yn : Y.Nonempty := by
    obtain ⟨u,ub⟩ := nonempty
    obtain ⟨y,yu⟩ := card_pos.mp (positive.trans_le (degree u ub))
    exact ⟨y,mem_biUnion.mpr ⟨u,ub,yu⟩⟩
  have low : Y ⊆ (high G k)ᶜ := by
    intro y yy
    obtain ⟨u,ub,yu⟩ := mem_biUnion.mp yy
    obtain ⟨uu,no⟩ := mem_sdiff.mp ub
    obtain ⟨edge,out⟩ := mem_inter.mp yu
    refine mem_compl.mpr fun yh => no ((mem_usable_iff k U Kᶜ u).mpr ?_)
    exact ⟨uu,y,mem_inter.mpr ⟨out,yh⟩,.inl ((G.mem_neighborFinset _ _).mp edge)⟩
  have near : highNeighbors G k Y ⊆ K := by
    intro t ht
    obtain ⟨th,y,yy,yt⟩ := mem_filter.mp ht
    obtain ⟨u,ub,yu⟩ := mem_biUnion.mp yy
    obtain ⟨uu,no⟩ := mem_sdiff.mp ub
    obtain ⟨edge,out⟩ := mem_inter.mp yu
    by_contra ext
    exact no ((mem_usable_iff k U Kᶜ u).mpr ⟨uu,t,mem_inter.mpr ⟨mem_compl.mpr ext,th⟩,
      .inr ⟨y,mem_inter.mpr ⟨out,low yy⟩,(G.mem_neighborFinset _ _).mp edge,yt.symm⟩⟩)
  exact atLeast.trans_lt ((expands Y yn low).trans_le (Nat.mul_le_mul_left _ (card_le_card near)))

/-- If too few origins were usable, the unusable ones would exceed
the expansion bound. The inequality is stated with integer counts. -/
theorem enough_exits (k : ℕ) (expands : Expands G k) (K U : Finset (Fin n))
    (reserved : U ⊆ K) (highU : U ⊆ high G k) (quota required : ℕ) (positive : 0 < quota)
    (budget : K.card+quota ≤ k+1)
    (unique : ∀ y ∈ Kᶜ, ∀ u ∈ U, ∀ v ∈ U, G.Adj y u → G.Adj y v → u = v)
    (need : required ≤ U.card) (room : 2*K.card ≤ quota*(U.card+1-required)) :
    required ≤ (usable G k U Kᶜ).card := by
  classical
  by_contra! notEnough
  let V := usable G k U Kᶜ
  have sub : V ⊆ U := filter_subset _ _
  have count := card_sdiff_add_card_eq_card sub
  have missing : U.card+1-required ≤ (U \ V).card := by
    change V.card < required at notEnough
    omega
  have positive' : 0 < (U \ V).card := by omega
  exact (unusable_bound k expands K U reserved highU quota positive budget unique
    (card_pos.mp positive')).not_ge (room.trans (Nat.mul_le_mul_left _ missing))

/-- For chosen usable origins, high endpoints and the low middle
vertices can be chosen without repetition under the uniqueness conditions. -/
theorem choose_distinct_exits (k : ℕ) (U Z S : Finset (Fin n)) (chosen : S ⊆ usable G k U Z)
    (uniqueLow : ∀ y ∈ Z, ∀ u ∈ U, ∀ v ∈ U, G.Adj y u → G.Adj y v → u = v)
    (uniqueTarget : ∀ z ∈ Z ∩ high G k, ∀ u ∈ U, ∀ v ∈ U,
      contact G G.Adj (Z ∩ (high G k)ᶜ) z u →
      contact G G.Adj (Z ∩ (high G k)ᶜ) z v → u = v) :
    ∃ (target : S → Fin n) (middle : S → Option (Fin n)),
      (∀ u, target u ∈ Z ∩ high G k ∧ match middle u with
        | none => G.Adj u.val (target u)
        | some y => y ∈ Z ∩ (high G k)ᶜ ∧ G.Adj u.val y ∧ G.Adj y (target u)) ∧
      Function.Injective target ∧
      ∀ (u v : S) (y : Fin n), middle u = some y → middle v = some y → u = v := by
  have possible (u : S) : ∃ t, ∃ m : Option (Fin n), t ∈ Z ∩ high G k ∧ match m with
      | none => G.Adj u.val t
      | some y => y ∈ Z ∩ (high G k)ᶜ ∧ G.Adj u.val y ∧ G.Adj y t := by
    obtain ⟨_,t,ht,route⟩ := (mem_usable_iff k U Z u.val).mp (chosen u.property)
    rcases route with edge | ⟨y,hy,uy,ty⟩
    · exact ⟨t,none,ht,edge⟩
    exact ⟨t,some y,ht,hy,uy,ty.symm⟩
  choose target middle route using possible
  have origins (u : S) : u.val ∈ U :=
    ((mem_usable_iff k U Z u.val).mp (chosen u.property)).1
  have reaches (u : S) : contact G G.Adj (Z ∩ (high G k)ᶜ) (target u) u.val := by
    apply contact_symm
    have h := (route u).2
    cases e : middle u with
    | none =>
      rw [e] at h
      exact .inl h
    | some y =>
      rw [e] at h
      exact .inr ⟨y,h.1,h.2.1,h.2.2.symm⟩
  refine ⟨target,middle,route,?_,?_⟩
  · intro u v eq
    exact Subtype.ext (uniqueTarget _ (route u).1 _ (origins u) _ (origins v)
      (reaches u) (eq.symm ▸ reaches v))
  intro u v y um vm
  have up := (route u).2
  have vp := (route v).2
  rw [um] at up
  rw [vm] at vp
  exact Subtype.ext (uniqueLow _ (mem_inter.mp up.1).1 _ (origins u) _ (origins v)
    up.2.1.symm vp.2.1.symm)

end LKS.Extend
