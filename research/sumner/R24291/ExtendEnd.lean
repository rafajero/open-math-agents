import FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Chain

namespace SumnerLowDegree.RedeiPath

variable {V : Type*} {G : Digraph V}

/-- Rédei insertion preserves the order of the old vertices. The first and last
vertices are each either the corresponding old endpoint or the inserted vertex. -/
private theorem insertVertexWithEndpoints (tour : G.IsTournament) {x : V} {p : List V}
    (chain : p.IsChain G.Adj) (fresh : x ∉ p) :
    ∃ q : List V, q.Perm (x :: p) ∧ p.Sublist q ∧ q.IsChain G.Adj ∧
      (∀ y ∈ q.head?, y = x ∨ y ∈ p.head?) ∧
      (q.getLast? = some x ∨ q.getLast? = p.getLast?) := by
  classical
  induction p with
  | nil => exact ⟨[x], .refl _, List.sublist_cons_self x [], .singleton _, by simp, Or.inl rfl⟩
  | cons a p ih =>
    by_cases arc : G.Adj x a
    · exact ⟨x :: a :: p, .refl _, List.sublist_cons_self _ _,
        chain.cons_cons arc, by simp, Or.inr List.getLast?_cons_cons⟩
    · have different : a ≠ x := fun e => fresh (by simp [e])
      have back := (tour.2 a x different).mpr arc
      obtain ⟨q, perm, order, hchain, first, last⟩ :=
        ih chain.tail (fun h => fresh (List.mem_cons_of_mem a h))
      have qNonempty : q ≠ [] := by
        have mem : x ∈ q := perm.mem_iff.mpr List.mem_cons_self
        rintro rfl
        exact List.not_mem_nil mem
      refine ⟨a :: q, (perm.cons a).trans (.swap x a p), order.cons_cons a,
        hchain.cons ?_, by simp, ?_⟩
      · intro y hy
        rcases first y hy with rfl | fromTail
        · exact back
        · exact chain.rel_head? fromTail
      · rw [List.getLast?_cons_of_ne_nil qNonempty]
        rcases last with last | last
        · exact Or.inl last
        · have pNonempty : p ≠ [] := by
            rintro rfl
            exact qNonempty (List.getLast?_eq_none_iff.mp last)
          exact Or.inr (last.trans (List.getLast?_cons_of_ne_nil pNonempty).symm)

/-- A fresh vertex in `I` can be inserted into a directed path ending in `I`. -/
theorem insertVertexEndingIn (tour : G.IsTournament) {I : Set V} {p : List V} {x : V}
    (nodup : p.Nodup) (chain : p.IsChain G.Adj)
    (endpoint : ∃ z ∈ I, p.getLast? = some z) (fresh : x ∉ p) (hx : x ∈ I) :
    ∃ q : List V, q.Perm (x :: p) ∧ p.Sublist q ∧ q.Nodup ∧ q.IsChain G.Adj ∧
      ∃ z ∈ I, q.getLast? = some z := by
  obtain ⟨q, perm, order, hchain, _, last⟩ := insertVertexWithEndpoints tour chain fresh
  refine ⟨q, perm, order, perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh, nodup⟩), hchain, ?_⟩
  rcases last with last | last
  · exact ⟨x, hx, last⟩
  · obtain ⟨z, hz, atEnd⟩ := endpoint
    exact ⟨z, hz, last.trans atEnd⟩

/-- Add precisely the vertices of `U` to a directed path ending in `I`,
preserving the order of the original path. An endpoint in `I` witnesses that
both paths are nonempty. -/
theorem extendPathEndingIn [DecidableEq V] (tour : G.IsTournament) {I : Set V}
    {p : List V} (nodup : p.Nodup) (chain : p.IsChain G.Adj)
    (endpoint : ∃ z ∈ I, p.getLast? = some z) (U : Finset V)
    (inside : ∀ x ∈ U, x ∈ I) (hd : Disjoint U p.toFinset) :
    ∃ q : List V, p.Sublist q ∧ q.Nodup ∧ q.IsChain G.Adj ∧
      (∃ z ∈ I, q.getLast? = some z) ∧ q.toFinset = p.toFinset ∪ U := by
  induction U using Finset.induction_on with
  | empty => exact ⟨p, .refl _, nodup, chain, endpoint, by simp⟩
  | @insert x U hxU ih =>
    have memInsert {y : V} (hy : y ∈ U) : y ∈ insert x U := Finset.mem_insert_of_mem hy
    have disjointU : Disjoint U p.toFinset :=
      Finset.disjoint_left.mpr (fun _ hy hp => Finset.disjoint_left.mp hd (memInsert hy) hp)
    obtain ⟨q, pq, qNodup, qChain, qEndpoint, qVertices⟩ :=
      ih (fun y hy => inside y (memInsert hy)) disjointU
    have fresh : x ∉ q := by
      intro hxq
      have h := List.mem_toFinset.mpr hxq
      rw [qVertices, Finset.mem_union] at h
      exact h.elim (Finset.disjoint_left.mp hd (Finset.mem_insert_self x U)) hxU
    obtain ⟨r, perm, qr, rNodup, rChain, rEndpoint⟩ :=
      insertVertexEndingIn tour qNodup qChain qEndpoint fresh
        (inside x (Finset.mem_insert_self x U))
    refine ⟨r, pq.trans qr, rNodup, rChain, rEndpoint, ?_⟩
    ext y
    rw [List.mem_toFinset, perm.mem_iff, List.mem_cons, ← List.mem_toFinset, qVertices]
    simp only [Finset.mem_union, Finset.mem_insert, or_left_comm]

#print axioms insertVertexWithEndpoints
#print axioms insertVertexEndingIn
#print axioms extendPathEndingIn

end SumnerLowDegree.RedeiPath
