import SelectSame
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round48
open private core_isTree adj_or_rev_orient from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open Sumner.Round49
namespace Sumner.Round50
theorem embeds_same_0_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix0_0 a).1,(mix0_0 a).2))
    (hn : 11≤n) (cap : n≤14) : Embeds D G := by
  classical
  by_cases bad2 : ∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 2).val
  · exact repair_mix0_0_1 hW T hT hO hV t hc hk hs parent adj e p fit (Or.inl bad2)
  by_cases bad3 : ∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 3).val
  · exact repair_mix0_0_0 hW T hT hO hV t hc hk hs parent adj e p fit (Or.inl bad3)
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
  let C : Digraph P := ⟨fun a b => D.Adj a.val b.val⟩
  let _ : DecidableRel C.Adj := fun a b => inferInstanceAs (Decidable (D.Adj a.val b.val))
  have ht := core_isTree T hT alive
  have ho : C.IsOrientation (T.induce P) := ⟨fun _ _ a => hO.1 _ _ a,fun _ _ a => hO.2 _ _ a⟩
  have sep : p 2 ≠ p 3 := p.injective.ne (by decide)
  obtain ⟨F,inj,hi,mid⟩ := selectSame ht ho t (show Fintype.card P+6=n by omega) hn cap hV hs (p 2) (p 3) sep false
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_left (fun a => bad2 ⟨q,a⟩))
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_left (fun a => bad3 ⟨q,a⟩))
  exact embeds_two_degrees hW T hT hO hV t hc hk hs parent adj mix0_0 e p fit _ _ pat0_0_0 C (fun _ _ => Iff.rfl) F inj hi mid
theorem embeds_same_0_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix0_1 a).1,(mix0_1 a).2))
    (hn : 11≤n) (cap : n≤14) : Embeds D G := by
  classical
  by_cases bad2 : ∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 2).val
  · exact repair_mix0_1_1 hW T hT hO hV t hc hk hs parent adj e p fit (Or.inl bad2)
  by_cases bad3 : ∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 3).val
  · exact repair_mix0_1_0 hW T hT hO hV t hc hk hs parent adj e p fit (Or.inl bad3)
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
  let C : Digraph P := ⟨fun a b => D.Adj a.val b.val⟩
  let _ : DecidableRel C.Adj := fun a b => inferInstanceAs (Decidable (D.Adj a.val b.val))
  have ht := core_isTree T hT alive
  have ho : C.IsOrientation (T.induce P) := ⟨fun _ _ a => hO.1 _ _ a,fun _ _ a => hO.2 _ _ a⟩
  have sep : p 2 ≠ p 3 := p.injective.ne (by decide)
  obtain ⟨F,inj,hi,mid⟩ := selectSame ht ho t (show Fintype.card P+6=n by omega) hn cap hV hs (p 2) (p 3) sep true
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_right (fun a => bad2 ⟨q,a⟩))
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_right (fun a => bad3 ⟨q,a⟩))
  exact embeds_two_degrees hW T hT hO hV t hc hk hs parent adj mix0_1 e p fit _ _ pat0_1_0 C (fun _ _ => Iff.rfl) F inj hi mid
theorem embeds_same_1_0 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix1_0 a).1,(mix1_0 a).2))
    (hn : 11≤n) (cap : n≤14) : Embeds D G := by
  classical
  by_cases bad1 : ∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 1).val
  · exact repair_mix1_0_2 hW T hT hO hV t hc hk hs parent adj e p fit (Or.inl bad1)
  by_cases bad2 : ∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 2).val
  · exact repair_mix1_0_0 hW T hT hO hV t hc hk hs parent adj e p fit (Or.inl bad2)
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
  let C : Digraph P := ⟨fun a b => D.Adj a.val b.val⟩
  let _ : DecidableRel C.Adj := fun a b => inferInstanceAs (Decidable (D.Adj a.val b.val))
  have ht := core_isTree T hT alive
  have ho : C.IsOrientation (T.induce P) := ⟨fun _ _ a => hO.1 _ _ a,fun _ _ a => hO.2 _ _ a⟩
  have sep : p 1 ≠ p 2 := p.injective.ne (by decide)
  obtain ⟨F,inj,hi,mid⟩ := selectSame ht ho t (show Fintype.card P+6=n by omega) hn cap hV hs (p 1) (p 2) sep true
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_right (fun a => bad1 ⟨q,a⟩))
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_right (fun a => bad2 ⟨q,a⟩))
  exact embeds_two_degrees hW T hT hO hV t hc hk hs parent adj mix1_0 e p fit _ _ pat1_0_0 C (fun _ _ => Iff.rfl) F inj hi mid
theorem embeds_same_1_1 {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 4 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (mix1_1 a).1,(mix1_1 a).2))
    (hn : 11≤n) (cap : n≤14) : Embeds D G := by
  classical
  by_cases bad1 : ∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 1).val
  · exact repair_mix1_1_2 hW T hT hO hV t hc hk hs parent adj e p fit (Or.inl bad1)
  by_cases bad2 : ∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 2).val
  · exact repair_mix1_1_0 hW T hT hO hV t hc hk hs parent adj e p fit (Or.inl bad2)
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
  let C : Digraph P := ⟨fun a b => D.Adj a.val b.val⟩
  let _ : DecidableRel C.Adj := fun a b => inferInstanceAs (Decidable (D.Adj a.val b.val))
  have ht := core_isTree T hT alive
  have ho : C.IsOrientation (T.induce P) := ⟨fun _ _ a => hO.1 _ _ a,fun _ _ a => hO.2 _ _ a⟩
  have sep : p 1 ≠ p 2 := p.injective.ne (by decide)
  obtain ⟨F,inj,hi,mid⟩ := selectSame ht ho t (show Fintype.card P+6=n by omega) hn cap hV hs (p 1) (p 2) sep false
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_left (fun a => bad1 ⟨q,a⟩))
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_left (fun a => bad2 ⟨q,a⟩))
  exact embeds_two_degrees hW T hT hO hV t hc hk hs parent adj mix1_1 e p fit _ _ pat1_1_0 C (fun _ _ => Iff.rfl) F inj hi mid
end Sumner.Round50
