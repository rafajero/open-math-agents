import Opposite
import Merge
open Finset SimpleGraph SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.Front
open Degrees HallCut
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
  {T : SimpleGraph W} {n : ℕ}

/-- The centre need not have a leaf. One selected leaf on each side,
one elsewhere. Any remaining leaves can have either sign. -/
theorem two_sides (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tr : T.IsTree) (ori : D.IsOrientation T)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (v : V) (degree : #(out G.Adj univ v) ≤ 4)
    (r x z a b c : W) (xr : D.Adj x r) (rz : D.Adj r z)
    (aa : a ∈ side T x r) (bb : b ∈ side T z r) (bz : b ≠ z)
    (ca : c ∉ side T x r) (cb : c ∉ side T z r)
    (leaves : ∀ l ∈ ({a,b,c} : Finset W), l ∈ treeLeaves D ∧ ∀ w, ¬ D.Adj l w)
    (budget : max 1 (2*(side T x r).card-4) + max 1 (2*(side T z r).card-4) ≤ n) :
    Embeds D G := by
  classical
  have X := ori.1 _ _ xr
  have Z := (ori.1 _ _ rz).symm
  have xz : x ≠ z := fun e => (ori.2 _ _ X).mp xr (e.symm ▸ rz)
  have dis := Finset.disjoint_left.mp (sides_disjoint tr X Z xz)
  have ab : a ≠ b := fun e => dis aa (e.symm ▸ bb)
  have ac : a ≠ c := fun e => ca (e ▸ aa)
  have bc : b ≠ c := fun e => cb (e ▸ bb)
  let L : Finset W := {a,b,c}
  have three : L.card = 3 := by simp [L,ab,ac,bc]
  have tree : IsOrientedTree D := ⟨T,tr,ori⟩
  obtain ⟨P⟩ := exists_leaf_plan_of_subset tree (by omega)
    (L := L) (fun l h => (leaves l h).1)
  have sink (l : L) : P.sink l = true := by
    by_contra! h
    have f : P.sink l = false := by simpa using h
    exact (leaves l l.property).2 _ ((P.arcs l _).2.mpr ⟨rfl,f⟩)
  have arc (l : L) := (P.arcs l _).1.mpr ⟨rfl,sink l⟩
  have nr : r ∉ L := fun h => (leaves r h).2 z rz
  let A := side T x r \ L
  let B := side T z r \ L
  have one (u d : W) (ur : T.Adj u r) (hd : d ∈ L) (du : d ∈ side T u r)
      (ne : d ≠ u) (only : ∀ l : L, l.val ∈ side T u r → l.val = d) :
      (∃ i, (P.parent i).val ∈ side T u r \ L) ∧
      (∀ l t, (P.parent l).val ∈ side T u r \ L → P.parent l = P.parent t → l = t) := by
    have eq (l : L) (h : (P.parent l).val ∈ side T u r \ L) : l.val = d := by
      apply only
      by_contra no
      exact nr ((edge_exit tr ur (mem_sdiff.mp h).1 no (ori.1 _ _ (arc l))).2 ▸ l.property)
    let i : L := ⟨d,hd⟩
    refine ⟨⟨i,mem_sdiff.mpr ⟨?_,mem_compl.mp (P.parent i).property⟩⟩,?_⟩
    · by_contra no
      exact ne (edge_exit tr ur du no (ori.1 _ _ (arc i)).symm).1
    · intro l t h e
      exact Subtype.ext ((eq l h).trans (eq t (e ▸ h)).symm)
  have LA := one x a X (by simp [L]) aa (fun e => (leaves a (by simp)).2 r (e.symm ▸ xr)) (by
    rintro ⟨l,hl⟩ h
    simp only [L,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · rfl
    · exact (dis h bb).elim
    · exact (ca h).elim)
  have LB := one z b Z (by simp [L]) bb bz (by
    rintro ⟨l,hl⟩ h
    simp only [L,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · exact (dis aa h).elim
    · rfl
    · exact (cb h).elim)
  apply embeds_of_opposite_cuts hn ih pat tree host tour v degree P sink three
    ⟨r,mem_compl.mpr nr⟩ A B
  · have ax : A.card < (side T x r).card := card_lt_card
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h aa)).2 (by simp [L])⟩
    have bx : B.card < (side T z r).card := card_lt_card
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h bb)).2 (by simp [L])⟩
    omega
  · intro S h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact LA.1
    · exact LB.1
  · intro S h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact LA.2
    · exact LB.2
  · intro s t st ht
    refine mem_sdiff.mpr ⟨?_,mem_compl.mp s.property⟩
    by_contra no
    obtain ⟨e,f⟩ := edge_exit tr X (mem_sdiff.mp ht).1 no (ori.1 _ _ st).symm
    exact (ori.2 _ _ X).mp xr (by rw [← e,← f]; exact st)
  · intro s t st hs ht
    exact Subtype.ext (edge_exit tr X (mem_sdiff.mp hs).1
      (fun h => ht (mem_sdiff.mpr ⟨h,mem_compl.mp t.property⟩)) (ori.1 _ _ st)).2
  · intro s t st hs
    refine mem_sdiff.mpr ⟨?_,mem_compl.mp t.property⟩
    by_contra no
    obtain ⟨e,f⟩ := edge_exit tr Z (mem_sdiff.mp hs).1 no (ori.1 _ _ st)
    exact (ori.2 _ _ Z.symm).mp rz (by rw [← e,← f]; exact st)
  · intro s t st ht hs
    exact Subtype.ext (edge_exit tr Z (mem_sdiff.mp ht).1
      (fun h => hs (mem_sdiff.mpr ⟨h,mem_compl.mp s.property⟩)) (ori.1 _ _ st).symm).2

#print axioms two_sides
end SumnerLowDegree.Front
