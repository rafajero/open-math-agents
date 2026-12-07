import TwoDegrees

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private adj_or_rev_orient core_isTree leaf_parent_exists no_adjacent_leaves unique_neighbor
  from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round49
open Sumner.Repeated
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

/-- Actual leaf/parent map of the supplied underlying tree. -/
theorem embeds_two_degrees (hW : Fintype.card W=n)
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (tour : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1})
    (adj : ∀ l, T.Adj l.val (parent l).val)
    {I : Type} [DecidableEq I] (k : Fin 6 → I × Bool) (e : Fin 6 ≃ {w // T.degree w=1})
    (p : I ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val))=(p (k a).1,(k a).2))
    (a b : I × Bool) (pat : Pattern k a b)
    (K : Digraph {w // T.degree w≠1}) (compat : ∀ x y, K.Adj x y ↔ D.Adj x.val y.val)
    (f : K →g G) (inj : Function.Injective f)
    (hi : n-1≤degreeS G a.2 (f (p a.1))) (mid : n-3≤degreeS G b.2 (f (p b.1))) : Embeds D G := by
  classical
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
  let key (l : L) : P × Bool := (parent l, decide (D.Adj (parent l).val l.val))
  let C : Digraph P := ⟨fun p q => D.Adj p.val q.val⟩
  let _ : DecidableRel C.Adj := fun x y => inferInstanceAs (Decidable (D.Adj x.val y.val))
  let fc0 : C →g G := ⟨f, fun {x y} edge => f.map_adj' ((compat x y).mpr edge)⟩
  have pick : ∃ g : Copy C G, score C G key g=0 :=
    ⟨⟨fc0,inj⟩,twoDegrees key k a b pat e p fit tour hs (by omega) ⟨fc0,inj⟩ hi mid⟩
  obtain ⟨f,zero⟩ := pick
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
end Sumner.Round49
