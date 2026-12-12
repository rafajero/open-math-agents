import RedeiPath433
import Mathlib.Data.List.FinRange

namespace SumnerLowDegree.FreeTail

open Finset Degrees

variable {V : Type} [DecidableEq V] {R : V → V → Prop} [DecidableRel R]

omit [DecidableRel R] in
/-- Rédei's path on a finite set, expressed as a list for concatenation. -/
private theorem hamiltonianList (tour : Tour R) (S : Finset V) :
    ∃ p : List V, p.Nodup ∧ p.toFinset = S ∧ p.IsChain R := by
  obtain ⟨f, injective, inside, arcs⟩ := RedeiPath.hamiltonian tour S
  have nodup := List.nodup_ofFn_ofInjective injective
  refine ⟨List.ofFn f, nodup, ?_, ?_⟩
  · apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx)
      exact inside i
    · rw [List.toFinset_card_of_nodup nodup, List.length_ofFn]
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact arcs _ _ rfl

/-- Reserve (k) vertices as a directed path from a vertex of minimum outdegree
in the remaining (m) vertices. -/
theorem exists_min_out_free_tail (tour : Tour R) (m k : ℕ) (hm : 0 < m)
    (S : Finset V) (size : S.card = m + k) :
    ∃ M ⊆ S, M.card = m ∧ ∃ y ∈ M,
      (∀ x ∈ M, (out R M y).card ≤ (out R M x).card) ∧
      ∃ p : List V, p.Nodup ∧ p.toFinset = S \ M ∧ (y :: p).IsChain R := by
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    have nonempty : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨y, hy, minimum⟩ := S.exists_min_image (fun x => (out R S x).card) nonempty
    let O := out R S y
    have outSub : O ⊆ S := filter_subset _ _
    have yOutside : y ∉ O := fun h => tour.1 y (mem_filter.mp h).2
    by_cases enough : k ≤ O.card
    · obtain ⟨U, subU, cardU⟩ := exists_subset_card_eq enough
      let M := S \ U
      have inM : y ∈ M := mem_sdiff.mpr ⟨hy, fun h => yOutside (subU h)⟩
      have count : M.card + U.card = S.card := card_sdiff_add_card_eq_card (subU.trans outSub)
      have outDiff (x : V) : out R M x = out R S x \ U := by
        ext w
        simp [out, M, and_assoc, and_comm]
      have stillMin (x : V) (hx : x ∈ M) : (out R M y).card ≤ (out R M x).card := by
        rw [outDiff, outDiff, card_sdiff_of_subset subU]
        exact (Nat.sub_le_sub_right (minimum x (sdiff_subset hx)) U.card).trans
          (le_card_sdiff U (out R S x))
      obtain ⟨p, nodup, vertices, chain⟩ := hamiltonianList tour U
      refine ⟨M, sdiff_subset, by omega, y, inM, stillMin, p, nodup, ?_, ?_⟩
      · exact vertices.trans (Finset.sdiff_sdiff_eq_self (subU.trans outSub)).symm
      · apply chain.cons
        intro w hw
        have inU : w ∈ U := vertices ▸ List.mem_toFinset.mpr (List.mem_of_mem_head? hw)
        exact (mem_filter.mp (subU inU)).2
    · let B := insert y O
      let A := S \ B
      have subB : B ⊆ S := insert_subset hy outSub
      have countB : B.card = O.card + 1 := card_insert_of_notMem yOutside
      have countA : A.card + B.card = S.card := card_sdiff_add_card_eq_card subB
      let j := k - B.card
      have jSmaller : j < k := by omega
      have sizeA : A.card = m + j := by omega
      obtain ⟨M, subM, cardM, z, hz, minZ, p, nodupP, verticesP, chainP⟩ :=
        ih j jSmaller A sizeA
      have goesToY (w : V) (hw : w ∈ A) : R w y := by
        obtain ⟨hwS, outside⟩ := mem_sdiff.mp hw
        have different : w ≠ y := fun e => outside (by simp [B, e])
        exact (tour.2 w y different).mpr
          (fun arc => outside (mem_insert_of_mem (mem_filter.mpr ⟨hwS, arc⟩)))
      obtain ⟨q, nodupQ, verticesQ, chainQ⟩ := hamiltonianList tour O
      have tailChain : (y :: q).IsChain R := chainQ.cons (fun w hw =>
        (mem_filter.mp (verticesQ ▸ List.mem_toFinset.mpr (List.mem_of_mem_head? hw))).2)
      have tailVertices : (y :: q).toFinset = B := by simp [B, verticesQ]
      have tailNodup : (y :: q).Nodup := List.nodup_cons.mpr
        ⟨fun h => yOutside (verticesQ ▸ List.mem_toFinset.mpr h), nodupQ⟩
      have insideP (w : V) (hw : w ∈ p) : w ∈ A :=
        sdiff_subset (verticesP ▸ List.mem_toFinset.mpr hw)
      refine ⟨M, subM.trans sdiff_subset, cardM, z, hz, minZ, p ++ (y :: q), ?_, ?_, ?_⟩
      · apply nodupP.append tailNodup
        exact List.disjoint_left.mpr (fun w hwP hwTail =>
          (mem_sdiff.mp (insideP w hwP)).2 (tailVertices ▸ List.mem_toFinset.mpr hwTail))
      · rw [List.toFinset_append, verticesP, tailVertices, union_comm]
        have outsideA : S \ A = B := Finset.sdiff_sdiff_eq_self subB
        simpa only [outsideA] using (sdiff_union_sdiff_cancel (show A ⊆ S from sdiff_subset) subM)
      · rw [← List.cons_append]
        apply chainP.append tailChain
        intro w hw v hv
        have hvy : y = v := by simpa using hv
        subst v
        rcases List.mem_cons.mp (List.mem_of_mem_getLast? hw) with rfl | hwP
        · exact goesToY _ (subM hz)
        · exact goesToY w (insideP w hwP)

/-- Equivalently, the starting vertex has maximum indegree in the remaining
set. The tail uses each vertex of the complement exactly once. -/
theorem exists_max_in_free_tail (tour : Tour R) (m k : ℕ) (hm : 0 < m)
    (S : Finset V) (size : S.card = m + k) :
    ∃ M ⊆ S, M.card = m ∧ ∃ y ∈ M,
      (∀ x ∈ M, (inc R M x).card ≤ (inc R M y).card) ∧
      ∃ p : List V, p.length = k ∧ p.Nodup ∧ p.toFinset = S \ M ∧
        (y :: p).IsChain R := by
  obtain ⟨M, subM, cardM, y, hy, minimum, p, nodup, vertices, chain⟩ :=
    exists_min_out_free_tail tour m k hm S size
  have length : p.length = k := by
    rw [← List.toFinset_card_of_nodup nodup, vertices, card_sdiff_of_subset subM, size, cardM]
    omega
  refine ⟨M, subM, cardM, y, hy, ?_, p, length, nodup, vertices, chain⟩
  intro x hx
  have splitX := split R tour hx
  have splitY := split R tour hy
  have le := minimum x hx
  omega

#print axioms hamiltonianList
#print axioms exists_min_out_free_tail
#print axioms exists_max_in_free_tail

end SumnerLowDegree.FreeTail
