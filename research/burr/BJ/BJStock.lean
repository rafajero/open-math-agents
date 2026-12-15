import BJTop
namespace BurrP1.Twin.Spine.Packing
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


variable {Q : Finset V} {h l δ v : ℕ} {prices : Fin d → ℕ}

/- Listas disjuntas por destino. Basta contar os pedidos de cada destino. -/
omit [Fintype V] in
theorem bySite {D : Type} [DecidableEq D] (u : Fin d → D) (L : D → Finset V)
    (enough : ∀ i, (univ.filter fun z => u z=i).card ≤ (L i).card)
    (sep : ∀ i j, i≠j → Disjoint (L i) (L j)) :
    ∃ l : Fin d → V, Function.Injective l ∧ ∀ z, l z∈L (u z) := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (L ∘ u)).mp
  intro J
  have dis : (↑(J.image u) : Set D).PairwiseDisjoint L := by
    intro i _ j _ ne
    exact sep i j ne
  have sub : (J.image u).biUnion L ⊆ J.biUnion (L ∘ u) := by
    intro v hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨z,hz,hv⟩
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion dis,card_eq_sum_card_image u J]
  exact sum_le_sum fun i _ => le_trans (card_le_card (filter_subset_filter _ (subset_univ _))) (enough i)

#print axioms bySite

/-- A reserva Q cobre w, Z cobre o pivô e a origem usa o restante. -/
theorem splitStock (b : Loose A f s r p w) (tt : (tips u).card=t)
    (one : Cross.Single r u) (mc : ArcBand.copies u r=a) (sm : r.val+1<c)
    (Z : Finset V) (qc : Q.card=t) (zc : Z.card=a) (dis : Disjoint Q Z)
    (qw : Q ⊆ inc A univ w \ insert w (univ.image p))
    (zr : Z ⊆ inc A univ (p r) \ insert w (univ.image p))
    (last : ∀ i : Fin c, i.val+1=c →
      d≤(inc A univ (p i) \ (insert w (univ.image p) ∪ (Q ∪ Z))).card + (t+a)) :
    Trio.FitsHere A r u := by
  let U := insert w (univ.image p)
  let C (i : Fin c) := inc A univ (p i) \ (U ∪ (Q ∪ Z))
  let M (i : Fin c) := if i=r then Z else if i.val+1=c then C i else ∅
  let L : Wide.Base c → Finset V := Sum.elim M (fun _ => Q)
  let H := univ.filter fun z => u z=Sum.inl r
  change H.card=a at mc
  have dh : Disjoint (tips u) H := by
    apply Finset.disjoint_left.mpr
    intro z hz hm
    simp [tips,(mem_filter.mp hm).2] at hz
  have enough (i : Wide.Base c) : (univ.filter fun z => u z=i).card ≤ (L i).card := by
    cases i with
    | inr v =>
      cases v
      change (tips u).card ≤ Q.card
      omega
    | inl j =>
      change _ ≤ (M j).card
      by_cases eq : j=r
      · subst j
        rw [show M r=Z from if_pos rfl]
        change H.card≤Z.card
        omega
      by_cases top : j.val+1=c
      · rw [show M j=C j from by simp [M,eq,top]]
        have sub : (univ.filter fun z => u z=Sum.inl j) ⊆ univ \ (tips u ∪ H) := by
          intro z hz
          simp [tips,H,(mem_filter.mp hz).2,eq]
        have size := card_sdiff_add_card_eq_card (subset_univ (tips u ∪ H))
        rw [card_univ,Fintype.card_fin,card_union_of_disjoint dh,tt,mc] at size
        have cap : d≤(C j).card+(t+a) := last j top
        exact (card_le_card sub).trans (by omega)
      have empty : (univ.filter fun z => u z=Sum.inl j)=∅ := by
        exact eq_empty_of_forall_notMem fun z hz => eq (one z j (mem_filter.mp hz).2 (by omega))
      simp [empty]
  have dq (i : Fin c) : Disjoint (C i) Q :=
    disjoint_left.mpr fun _ a h => (mem_sdiff.mp a).2 (mem_union_right _ (mem_union_left _ h))
  have dz (i : Fin c) : Disjoint (C i) Z :=
    disjoint_left.mpr fun _ a h => (mem_sdiff.mp a).2 (mem_union_right _ (mem_union_right _ h))
  have mq (i : Fin c) : Disjoint (M i) Q := by
    unfold M
    split_ifs
    · exact dis.symm
    · exact dq i
    simp
  have pair (i j : Wide.Base c) (ne : i≠j) : Disjoint (L i) (L j) := by
    rcases i with i|i <;> rcases j with j|j
    · have neq : i≠j := fun e => ne (congrArg Sum.inl e)
      change Disjoint (M i) (M j)
      unfold M
      split_ifs <;> first | exact dz i | exact (dz j).symm | omega | simp
    · exact mq i
    · exact (mq j).symm
    exact (ne (congrArg Sum.inr (Subsingleton.elim _ _))).elim
  obtain ⟨l,li,le⟩ := bySite u L enough pair
  refine ⟨p,w,l,Function.Injective.of_comp b.inj,b.sep,b.path,b.br,li,fun z => ?_⟩
  have h := le z
  cases e : u z with
  | inr v =>
    rw [e] at h
    exact qw h
  | inl j =>
    rw [e] at h
    change l z∈M j at h
    by_cases eq : j=r
    · subst j
      rw [show M r=Z from if_pos rfl] at h
      exact zr h
    have top : j.val+1=c := by
      by_contra bad
      exact eq (one z j e (by omega))
    rw [show M j=C j from by simp [M,eq,top]] at h
    exact sdiff_subset_sdiff Subset.rfl (show U⊆U ∪ (Q ∪ Z) from subset_union_left) h
#print axioms splitStock

end BurrP1.Twin.Spine.Packing
