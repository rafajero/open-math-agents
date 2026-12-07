import SevenSelect
import SevenH2
import AllNine
import EightLeaves

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private adj_or_rev_orient core_isTree leaf_parent_exists no_adjacent_leaves unique_neighbor
  from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Repeated
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

/-- Official embedding predicate, with the negation of the PR's one-leaf-per-parent
condition, for every order and every orientation with exactly seven leaves. -/
theorem embeds_repeated_seven (hW : Fintype.card W=n) (tree : IsOrientedTree D)
    (hV : Fintype.card V=2*n-2) (tour : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=7) (hs : semi G (n-5))
    (repeatParent : ¬∀ p ∈ core D, pos D p + neg D p ≤ 1) : Embeds D G := by
  classical
  obtain ⟨T,hT,hO⟩ := tree
  have degree (w : W) : T.degree w = (univ.filter fun z => D.Adj w z ∨ D.Adj z w).card := by
    rw [←SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset,mem_filter,mem_univ,true_and]
    exact ⟨adj_or_rev_orient hO,fun h => h.elim (hO.1 _ _) (fun a => (hO.1 _ _ a).symm)⟩
  have leaf (w : W) : w∈leaves D ↔ T.degree w=1 := by simp [leaves,degree]
  have internal (w : W) : w∈core D ↔ T.degree w≠1 := by simp [core,degree]
  let P := ({w : W | T.degree w ≠ 1} : Set W)
  let L := ({w : W | T.degree w = 1} : Set W)
  have cl : Fintype.card L = (leaves D).card := Fintype.card_of_subtype _ leaf
  have cp : Fintype.card P = (core D).card := Fintype.card_of_subtype _ internal
  have order : Fintype.card P+Fintype.card L=n := by
    rw [cl,cp,Nat.add_comm,←hW,←card_univ]
    exact card_filter_add_card_filter_not (s:=univ) _
  have alive : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  choose parent adj using leaf_parent_exists T hT alive
  let key (l : L) : P × Bool := (parent l, decide (D.Adj (parent l).val l.val))
  let C : Digraph P := ⟨fun p q => D.Adj p.val q.val⟩
  let _ : DecidableRel C.Adj := fun x y => inferInstanceAs (Decidable (D.Adj x.val y.val))
  have treeC : IsOrientedTree C := ⟨T.induce P,core_isTree T hT alive,
    fun _ _ a => hO.1 _ _ a,fun _ _ e => hO.2 _ _ e⟩
  have rep : ¬ Function.Injective (fun l => (key l).1) := by
    intro inj
    apply repeatParent
    intro p hp
    let A := (leaves D).filter (D.Adj p)
    let B := (leaves D).filter (fun l => D.Adj l p)
    have dis : Disjoint A B := disjoint_left.mpr fun l ha hb =>
      ((hO.2 p l (hO.1 _ _ (mem_filter.mp ha).2)).mp (mem_filter.mp ha).2) (mem_filter.mp hb).2
    change A.card+B.card≤1
    rw [←card_union_of_disjoint dis]
    apply card_le_one.mpr
    have par (x : W) (hx : x∈A∪B) : ∃ l : L, l.val=x ∧ (parent l).val=p := by
      rcases mem_union.mp hx with ha|hb
      · let l : L := ⟨x,(leaf x).mp (mem_filter.mp ha).1⟩
        exact ⟨l,rfl,unique_neighbor T l.property (adj l) (hO.1 _ _ (mem_filter.mp ha).2).symm⟩
      · let l : L := ⟨x,(leaf x).mp (mem_filter.mp hb).1⟩
        exact ⟨l,rfl,unique_neighbor T l.property (adj l) (hO.1 _ _ (mem_filter.mp hb).2)⟩
    intro x hx y hy
    obtain ⟨i,rfl,hi⟩ := par x hx
    obtain ⟨j,rfl,hj⟩ := par y hy
    exact congrArg Subtype.val (inj (show (key i).1=(key j).1 from Subtype.ext (hi.trans hj.symm)))
  obtain ⟨f,zero⟩ := selectSevenRepeated treeC key order hV (by omega) tour hs rep
  let fc (p : P) := f.val p
  have fi : Function.Injective fc := f.property
  obtain ⟨gL,li,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective (choices G key fc)).mp
    ((zero_iff_hall _).mp zero)
  have unused (l : L) : gL l ∉ used fc := (mem_sdiff.mp (mem_filter.mp (mem l)).1).2
  have out (l : L) (a : D.Adj (parent l).val l.val) : G.Adj (fc (parent l)) (gL l) := by
    have h := (mem_filter.mp (mem l)).2
    simpa [key,signed,a] using h
  have into (l : L) (a : D.Adj l.val (parent l).val) : G.Adj (gL l) (fc (parent l)) := by
    have h := (mem_filter.mp (mem l)).2
    have opposite := (hO.2 _ _ (adj l)).mp a
    simpa [key,signed,opposite] using h
  let g (w : W) := if hw : T.degree w=1 then gL ⟨w,hw⟩ else fc ⟨w,hw⟩
  refine ⟨⟨g,?_⟩,?_⟩
  · intro x y e
    by_cases hx : T.degree x=1 <;> by_cases hy : T.degree y=1
    · exact False.elim (no_adjacent_leaves T hT alive (a:=⟨x,hx⟩) (b:=⟨y,hy⟩) (hO.1 _ _ e))
    · let l : L := ⟨x,hx⟩
      have eq : y=(parent l).val := unique_neighbor T hx (hO.1 _ _ e) (adj l)
      have sub : (⟨y,hy⟩ : P)=parent l := Subtype.ext eq
      have h : D.Adj l.val (parent l).val := eq ▸ e
      simpa only [g,hx,hy,↓reduceDIte,sub] using into l h
    · let l : L := ⟨y,hy⟩
      have eq : x=(parent l).val := unique_neighbor T hy (hO.1 _ _ e).symm (adj l)
      have sub : (⟨x,hx⟩ : P)=parent l := Subtype.ext eq
      have h : D.Adj (parent l).val l.val := eq ▸ e
      simpa only [g,hx,hy,↓reduceDIte,sub] using out l h
    · exact (show G.Adj (fc ⟨x,hx⟩) (fc ⟨y,hy⟩) from f.val.map_adj' (u:=⟨x,hx⟩) (v:=⟨y,hy⟩) e) |>
        fun a => by simpa only [g,hx,hy,↓reduceDIte] using a
  · intro x y eq
    change g x=g y at eq
    by_cases hx : T.degree x=1 <;> by_cases hy : T.degree y=1
    · simp only [g,hx,hy,↓reduceDIte] at eq
      exact congrArg Subtype.val (li eq)
    · simp only [g,hx,hy,↓reduceDIte] at eq
      exact False.elim (unused ⟨x,hx⟩ (eq ▸ mem_image_of_mem fc (mem_univ (⟨y,hy⟩ : P))))
    · simp only [g,hx,hy,↓reduceDIte] at eq
      exact False.elim (unused ⟨y,hy⟩ (eq ▸ mem_image_of_mem fc (mem_univ (⟨x,hx⟩ : P))))
    · simp only [g,hx,hy,↓reduceDIte] at eq
      exact congrArg Subtype.val (fi eq)


theorem embeds_all_seven (hW : Fintype.card W=n) (tree : IsOrientedTree D)
    (hV : Fintype.card V=2*n-2) (tour : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (cap : n+4≤3*(leaves D).card) (hk : (leaves D).card=7) (hs : semi G (n-5)) : Embeds D G := by
  classical
  by_cases unit : ∀ p ∈ core D, pos D p + neg D p ≤ 1
  · exact Sumner.Seven.embeds_seven_H2 hW tree hV tour hc cap hk hs unit
  · exact embeds_repeated_seven hW tree hV tour hc hk hs unit

end Sumner.Repeated
