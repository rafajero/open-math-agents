import SelectSame
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round48
open private core_isTree adj_or_rev_orient from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open Sumner.Round49 Sumner.Round50
namespace Sumner.Round51
def triples_true_true : Fin 6 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (1,true), (1,true), (1,true)]
theorem embeds_triples_true_true {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (triples_true_true a).1,(triples_true_true a).2))
    (hn : 11≤n) (cap : n≤14) : Embeds D G := by
  classical
  by_cases bad0 : ∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 0).val
  · apply embeds_mixed_six hW T hT hO hV t hc hk hs parent adj triples_true_true e p fit (1,true) 0 1 true (by decide) 0 true (Or.inl bad0)
    decide +kernel
  by_cases bad1 : ∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 1).val
  · apply embeds_mixed_six hW T hT hO hV t hc hk hs parent adj triples_true_true e p fit (0,true) 0 1 true (by decide) 1 true (Or.inl bad1)
    decide +kernel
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
  have sep : p 0 ≠ p 1 := p.injective.ne (by decide)
  obtain ⟨F,inj,hi,mid⟩ := selectSame ht ho t (show Fintype.card P+6=n by omega) hn cap hV hs (p 0) (p 1) sep true
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_right (fun e => bad0 ⟨q,e⟩))
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_right (fun e => bad1 ⟨q,e⟩))
  exact embeds_two_degrees hW T hT hO hV t hc hk hs parent adj triples_true_true e p fit (0,true) (1,true) (by unfold Pattern; decide +kernel) C (fun _ _ => Iff.rfl) F inj hi mid
def triples_false_false : Fin 6 → Fin 2 × Bool := ![(0,false), (0,false), (0,false), (1,false), (1,false), (1,false)]
theorem embeds_triples_false_false {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (triples_false_false a).1,(triples_false_false a).2))
    (hn : 11≤n) (cap : n≤14) : Embeds D G := by
  classical
  by_cases bad0 : ∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 0).val
  · apply embeds_mixed_six hW T hT hO hV t hc hk hs parent adj triples_false_false e p fit (1,false) 0 1 true (by decide) 0 false (Or.inl bad0)
    decide +kernel
  by_cases bad1 : ∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 1).val
  · apply embeds_mixed_six hW T hT hO hV t hc hk hs parent adj triples_false_false e p fit (0,false) 0 1 true (by decide) 1 false (Or.inl bad1)
    decide +kernel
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
  have sep : p 0 ≠ p 1 := p.injective.ne (by decide)
  obtain ⟨F,inj,hi,mid⟩ := selectSame ht ho t (show Fintype.card P+6=n by omega) hn cap hV hs (p 0) (p 1) sep false
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_left (fun e => bad0 ⟨q,e⟩))
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_left (fun e => bad1 ⟨q,e⟩))
  exact embeds_two_degrees hW T hT hO hV t hc hk hs parent adj triples_false_false e p fit (0,false) (1,false) (by unfold Pattern; decide +kernel) C (fun _ _ => Iff.rfl) F inj hi mid
def triples_true_false : Fin 6 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (1,false), (1,false), (1,false)]
theorem embeds_triples_true_false {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (triples_true_false a).1,(triples_true_false a).2))
    (hn : 11≤n) (cap : n≤14) : Embeds D G := by
  classical
  by_cases bad0 : ∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 0).val
  · apply embeds_mixed_six hW T hT hO hV t hc hk hs parent adj triples_true_false e p fit (1,false) 0 1 true (by decide) 0 true (Or.inl bad0)
    decide +kernel
  by_cases bad1 : ∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 1).val
  · apply embeds_mixed_six hW T hT hO hV t hc hk hs parent adj triples_true_false e p fit (0,true) 0 1 true (by decide) 1 false (Or.inl bad1)
    decide +kernel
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
  have sep : p 0 ≠ p 1 := p.injective.ne (by decide)
  obtain ⟨F,inj,high⟩ := select_balanced_degrees ht ho t (show Fintype.card P+6=n by omega) hn cap hV hs (p 0) (p 1) sep
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_right (fun e => bad0 ⟨q,e⟩))
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_left (fun e => bad1 ⟨q,e⟩))
  rcases high with ⟨hi,mid⟩|⟨hi,mid⟩
  · exact embeds_two_degrees hW T hT hO hV t hc hk hs parent adj triples_true_false e p fit (0,true) (1,false) (by unfold Pattern; decide +kernel) C (fun _ _ => Iff.rfl) F inj hi mid
  · exact embeds_two_degrees hW T hT hO hV t hc hk hs parent adj triples_true_false e p fit (1,false) (0,true) (by unfold Pattern; decide +kernel) C (fun _ _ => Iff.rfl) F inj hi mid
def triples_false_true : Fin 6 → Fin 2 × Bool := ![(0,false), (0,false), (0,false), (1,true), (1,true), (1,true)]
theorem embeds_triples_false_true {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
    (hW : Fintype.card W=n) (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hV : Fintype.card V=2*n-2) (t : G.IsTournament) (hc : 2≤n-(leaves D).card)
    (hk : (leaves D).card=6) (hs : semi G (n-5))
    (parent : {w // T.degree w=1} → {w // T.degree w≠1}) (adj : ∀ l, T.Adj l.val (parent l).val)
    (e : Fin 6 ≃ {w // T.degree w=1})
    (p : Fin 2 ↪ {w // T.degree w≠1})
    (fit : ∀ a, (parent (e a), decide (D.Adj (parent (e a)).val (e a).val)) = (p (triples_false_true a).1,(triples_false_true a).2))
    (hn : 11≤n) (cap : n≤14) : Embeds D G := by
  classical
  by_cases bad0 : ∃ q : {w // T.degree w≠1}, (signed D false).Adj q.val (p 0).val
  · apply embeds_mixed_six hW T hT hO hV t hc hk hs parent adj triples_false_true e p fit (1,true) 0 1 true (by decide) 0 false (Or.inl bad0)
    decide +kernel
  by_cases bad1 : ∃ q : {w // T.degree w≠1}, (signed D true).Adj q.val (p 1).val
  · apply embeds_mixed_six hW T hT hO hV t hc hk hs parent adj triples_false_true e p fit (0,false) 0 1 true (by decide) 1 true (Or.inl bad1)
    decide +kernel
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
  have sep : p 1 ≠ p 0 := p.injective.ne (by decide)
  obtain ⟨F,inj,high⟩ := select_balanced_degrees ht ho t (show Fintype.card P+6=n by omega) hn cap hV hs (p 1) (p 0) sep
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_right (fun e => bad1 ⟨q,e⟩))
    (by intro q h; exact (adj_or_rev_orient ho h).resolve_left (fun e => bad0 ⟨q,e⟩))
  rcases high with ⟨hi,mid⟩|⟨hi,mid⟩
  · exact embeds_two_degrees hW T hT hO hV t hc hk hs parent adj triples_false_true e p fit (1,true) (0,false) (by unfold Pattern; decide +kernel) C (fun _ _ => Iff.rfl) F inj hi mid
  · exact embeds_two_degrees hW T hT hO hV t hc hk hs parent adj triples_false_true e p fit (0,false) (1,true) (by unfold Pattern; decide +kernel) C (fun _ _ => Iff.rfl) F inj hi mid
end Sumner.Round51
