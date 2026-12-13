import Front22
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.FanChain
open Degrees TerminalFanGlue FanResidual
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {n k : ℕ} (ih : Induction.SmallerSumner n) (pat : Fintype.card W = n)
    (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
include ih pat tree host tour
set_option maxHeartbeats 1200000 in
theorem deferBoth (p : W) (fan : IsTerminalParent D p) (children : #(out D.Adj univ p) = k)
    {A B : Finset W} (parts : A ∪ B = pruned D p) (disj : Disjoint A B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ D.Adj x y ∧ ¬ D.Adj y x)
    (q : W) (hq : q ∈ A) (unique : ∀ a ∈ A, D.Adj a p → a = q)
    (large : 2 ≤ A.card) (bpos : 1 ≤ B.card)
    (bad : ¬ Embeds D G) (Z : Finset V) (size : Z.card ≤ 2*k+2+2*B.card) :
    ∃ z ∉ Z, ∀ c ∈ Z, G.Adj z c → (max 1 (2*B.card-2) ≤ #(inc G.Adj Z c) ∨
      A.card+max 1 (2*B.card-2) ≤ #(inc G.Adj univ c)) →
      #(out G.Adj Z c) < k ∧ #(out G.Adj univ c) < A.card+k := by
  have count : A.card+B.card = n-k-1 := by
    rw [← card_union_of_disjoint disj, parts,pruned_card tree p,pat,children]
  let U := univ \ Z
  have mass := le_card_sdiff Z univ
  rw [card_univ,host] at mass
  change 2*n-2-Z.card ≤ U.card at mass
  obtain ⟨fA,injA⟩ := embeds_induced_forest_of_ih ih tree (A:=A) (by omega) (by omega)
    tour (U:=U) (by omega) (by omega)
  let g (a : A) := (fA a).val
  have safe (a : A) : g a ∉ Z := (mem_sdiff.mp (fA a).property).2
  refine ⟨_,safe ⟨q,hq⟩,?_⟩
  intro c hc edge room
  by_contra! fail
  let X := univ.image g
  have xc : X.card=A.card := by
    have gi : Function.Injective g := fun _ _ e => injA (Subtype.ext e)
    simp [X,card_image_of_injective _ gi]
  have avail : max 1 (2*B.card-2) ≤ #(inc G.Adj univ c \ X) := by
    rcases room with a|a
    · apply a.trans
      apply card_le_card
      intro v hv
      obtain ⟨vz,vc⟩ := mem_filter.mp hv
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,vc⟩,?_⟩
      intro m
      obtain ⟨w,_,rfl⟩ := mem_image.mp m
      exact safe w vz
    have := le_card_sdiff X (inc G.Adj univ c)
    omega
  obtain ⟨fB,injB⟩ := embeds_induced_forest_of_ih ih tree (A:=B) bpos (by omega)
    tour (U:=inc G.Adj univ c \ X) (by omega) (by omega)
  let h (b : B) := (fB b).val
  have pred (b : B) : h b ∉ X ∧ G.Adj (h b) c := by
    obtain ⟨m,u⟩ := mem_sdiff.mp (fB b).property
    exact ⟨u,(mem_filter.mp m).2⟩
  have enough : k ≤ #(out G.Adj univ c \ X) := by
    by_cases yes : k ≤ #(out G.Adj Z c)
    · apply yes.trans
      apply card_le_card
      intro v hv
      obtain ⟨vz,vc⟩ := mem_filter.mp hv
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,vc⟩,?_⟩
      intro mem
      obtain ⟨w,_,rfl⟩ := mem_image.mp mem
      exact safe w vz
    have := fail (by omega)
    have := le_card_sdiff X (out G.Adj univ c)
    omega
  apply bad
  rw [← children] at enough
  refine SplitRestore.restore_parts fan parts disj cross g
    (fun _ _ e => injA (Subtype.ext e)) (fun a b arc => fA.map_adj' (u:=a) (v:=b) arc)
    h (fun _ _ e => injB (Subtype.ext e)) (fun a b arc => fB.map_adj' (u:=a) (v:=b) arc)
    (fun a b e => (pred b).1 (e ▸ mem_image_of_mem g (mem_univ a))) c
    (fun a e => safe a (e.symm ▸ hc)) ?_ ?_ (fun b _ => (pred b).2)
    (out G.Adj univ c \ X) enough (fun _ hz => (mem_filter.mp (mem_sdiff.mp hz).1).2) ?_
  · intro b e
    exact tour.1 c (e ▸ (pred b).2)
  · intro a arc
    have eq : a = (⟨q,hq⟩ : A) := Subtype.ext (unique a.val a.property arc)
    rw [eq]
    exact edge
  intro z hz
  obtain ⟨mem,free⟩ := mem_sdiff.mp hz
  have win := (mem_filter.mp mem).2
  have ne : c ≠ z := fun e => tour.1 c (e.symm ▸ win)
  exact ⟨ne.symm,fun a e => free (e ▸ mem_image_of_mem g (mem_univ a)),fun b e =>
    (tour.2 c z ne).mp win (e ▸ (pred b).2)⟩
#print axioms deferBoth

end SumnerLowDegree.FanChain
