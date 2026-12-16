import ShareDistance
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P66. Rafael Jerônimo (@rafajero) with Codex.
   Partial results on shared representatives in the (6,3) branch. -/
namespace E628.Shared
open Finset E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]

/-- Two exchanged tips cannot be adjacent. A common representative
would extend their four-clique to a forbidden five-clique. -/
theorem tips (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (t : Target G W 3 T) (u' : Target G W 3 U) (eq : (T ∩ U).card = 2)
    (vt : v ∈ common G W T) (vu : v ∈ common G W U)
    (xt : x ∈ T) (xu : x ∉ U) (yu : y ∈ U) (yt : y ∉ T) : ¬ G.Adj x y := by
  intro xy
  have all : ∀ z ∈ U, G.Adj x z := by
    intro z zu
    by_cases zt : z ∈ T
    · exact t.2.1 xt zt (fun e => xu (e.symm ▸ zu))
    have k := card_sdiff_add_card_inter U T
    rw [inter_comm,eq,u'.2.2] at k
    have e := card_le_one.mp (show (U \ T).card ≤ 1 by omega) z
      (mem_sdiff.mpr ⟨zu,zt⟩) y (mem_sdiff.mpr ⟨yu,yt⟩)
    exact e.symm ▸ xy
  have xc : x ∈ common G W U := (commonMem G).mpr ⟨mem_sdiff.mpr ⟨t.1 xt,xu⟩,all⟩
  exact Ink.stable G u'.1 u'.2.1 u'.2.2 cap v vu x xc (((commonMem G).mp vt).2 x xt)

theorem spine (sys : System G W 5 3 P F)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (t : Target G W 3 T) (u' : Target G W 3 U) (ne : T ≠ U)
    (n : A.card = 4) (l : A ⊆ F T) (r : A ⊆ F U) :
    Stable G (common G W A \ (T ∩ U)) := by
  have s := outside G sys t l n
  have d := outside G sys u' r n
  have k := (overlap G sys t u' ne n l r).2.1
  obtain ⟨v,vj⟩ := card_pos.mp (show 0 < A.card by omega)
  have vt := sys.inside _ t (l vj)
  have vu := sys.inside _ u' (r vj)
  intro p pi q qi pq
  obtain ⟨pa,pk⟩ := mem_sdiff.mp pi
  obtain ⟨qa,qk⟩ := mem_sdiff.mp qi
  by_cases pt : p ∈ T
  · have pu : p ∉ U := fun h' => pk (mem_inter.mpr ⟨pt,h'⟩)
    by_cases qu : q ∈ U
    · exact tips G cap t u' k vt vu pt pu qu (fun y => qk (mem_inter.mpr ⟨y,qu⟩)) pq
    exact d _ (mem_sdiff.mpr ⟨pa,pu⟩) _ (mem_sdiff.mpr ⟨qa,qu⟩) pq
  by_cases qt : q ∈ T
  · have qu : q ∉ U := fun h' => qk (mem_inter.mpr ⟨qt,h'⟩)
    by_cases pu : p ∈ U
    · exact tips G cap t u' k vt vu qt qu pu (fun y => pk (mem_inter.mpr ⟨y,pu⟩)) pq.symm
    exact d _ (mem_sdiff.mpr ⟨pa,pu⟩) _ (mem_sdiff.mpr ⟨qa,qu⟩) pq
  exact s _ (mem_sdiff.mpr ⟨pa,pt⟩) _ (mem_sdiff.mpr ⟨qa,qt⟩) pq

omit [Fintype V] in
theorem allBooks (n : K.card = 2) (st : Stable G (H \ K))
    (q : Target G W 3 Q) (qh : Q ⊆ H) : K ⊆ Q := by
  have small : (Q \ K).card ≤ 1 := by
    apply card_le_one.mpr
    intro p pi v vi
    by_contra ne
    have sub := sdiff_subset_sdiff qh (Subset.refl K)
    exact st _ (sub pi) _ (sub vi) (q.2.1 (mem_sdiff.mp pi).1 (mem_sdiff.mp vi).1 ne)
  have e := card_sdiff_add_card_inter Q K
  rw [q.2.2] at e
  exact (eq_of_subset_of_card_le inter_subset_right
    (show K.card ≤ (Q ∩ K).card by omega)) ▸ (show Q ∩ K ⊆ Q from inter_subset_left)

theorem fixedEdge (sys : System G W 5 3 P F)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (t : Target G W 3 T) (u' : Target G W 3 U) (ne : T ≠ U)
    (n : A.card = 4) (l : A ⊆ F T) (r : A ⊆ F U) :
    ∃ K, Target G W 2 K ∧ Stable G (common G W A \ K) ∧
      ∀ Q, Target G W 3 Q → Q ⊆ common G W A → K ⊆ Q := by
  have e := (overlap G sys t u' ne n l r).2.1
  have st := spine G sys cap t u' ne n l r
  exact ⟨T ∩ U,⟨inter_subset_left.trans t.1,fun _ i _ j =>
    t.2.1 (mem_inter.mp i).1 (mem_inter.mp j).1,e⟩,st,fun _ => allBooks G e st⟩

#print axioms tips
#print axioms spine
#print axioms allBooks
#print axioms fixedEdge
end E628.Shared
