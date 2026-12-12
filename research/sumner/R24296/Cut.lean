import TripleReserve
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.HallCut
open Degrees ThreeLeafPin
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
  {L : Finset W} {n : ℕ}

omit [DecidableRel D.Adj] in
/-- In a failed three-leaf pruning, every unused ordinary position beats
the image of every selected parent. -/
theorem free_beats_parents (tour : G.IsTournament) (v : V)
    (common : ∀ y : V, ∃ q, G.Adj v q ∧ G.Adj y q)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true) (three : L.card = 3)
    (f : Copy D L G) (inj : Function.Injective f)
    (ord : ∀ a, G.Adj (f a) v) (bad : ¬ Embeds D G)
    (x : V) (xv : G.Adj x v) (free : x ∉ coreImage (fun a => f a)) (l : L) :
    G.Adj x (f (plan.parent l)) := by
  have ordinary (a) : f a ≠ v ∧ ¬ G.Adj v (f a) := by
    have ne : f a ≠ v := fun e => tour.1 v (e ▸ ord a)
    exact ⟨ne,(tour.2 _ _ ne).mp (ord a)⟩
  obtain ⟨q,vq,pair⟩ := triple_common_pair tour v common plan sink three f inj ordinary bad
  have ne : x ≠ f (plan.parent l) := fun e => free
    (mem_image.mpr ⟨plan.parent l,mem_univ _,e.symm⟩)
  apply (tour.2 _ _ ne).mpr
  intro win
  have mem : x ∈ out G.Adj (coreImage (fun a => f a))ᶜ (f (plan.parent l)) :=
    mem_filter.mpr ⟨mem_compl.mpr free,win⟩
  rw [pair l,mem_insert,mem_singleton] at mem
  have nx : x ≠ v := fun e => tour.1 v (e ▸ xv)
  exact (tour.2 _ _ nx).mp xv ((mem.resolve_left nx).symm ▸ vq)

/-- An arbitrary part of the retained forest can be moved into the free
ordinary positions if every crossing edge goes from it to a selected parent
and the part itself contains a selected parent. -/
theorem embeds_of_inward_boundary (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (v : V) (degree : #(out G.Adj univ v) ≤ 4)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true) (three : L.card = 3)
    (A : Finset W) (fit : 2*A.card+2 ≤ n)
    (i : L) (inside : (plan.parent i).val ∈ A)
    (closed : ∀ a b : ↥(Lᶜ), D.Adj a.val b.val → b.val ∈ A → a.val ∈ A)
    (boundary : ∀ a b : ↥(Lᶜ), D.Adj a.val b.val → a.val ∈ A → b.val ∉ A →
      ∃ l, plan.parent l = b) : Embeds D G := by
  classical
  by_contra bad
  have common (x : V) : ∃ q, G.Adj v q ∧ G.Adj x q := by
    obtain ⟨q,h,k,_⟩ := FilteredFanWitness.common_scored_successor (by omega) ih pat tree
      host tour (plan.parent i).val i.val ((plan.arcs i _).1.mpr ⟨rfl,sink i⟩)
      ⟨fun a e => ((plan.arcs i a).1.mp e).1,fun a e => by
        have := ((plan.arcs i a).2.mp e).2
        simp [sink] at this⟩ bad v x
    exact ⟨q,h,k⟩
  obtain ⟨f,fi,ord⟩ := copy_omitting_one hn ih pat tree host tour three v v degree
  have fv (a) := (tour.2 _ _ (ord a).1).mpr (ord a).2.1
  let C := coreImage (fun a => f a)
  let I := inc G.Adj univ v
  let F := I \ C
  have ci : C ⊆ I := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,fv a⟩
  have cap : n-4 ≤ F.card := by
    have eq := Degrees.split G.Adj tour (mem_univ v)
    rw [card_univ,host] at eq
    have cc : C.card = n-3 := by
      unfold C coreImage
      rw [card_image_of_injective _ fi,card_univ,Fintype.card_coe,card_compl,pat,three]
    unfold F
    rw [card_sdiff_of_subset ci,cc]
    unfold I
    omega
  obtain ⟨g,gi⟩ := embeds_induced_forest_of_ih ih tree (A := A)
    (card_pos.mpr ⟨_,inside⟩) (by omega) tour (U := F) (by omega) (by omega)
  have fresh (a : A) := (mem_sdiff.mp (g a).property).2
  have gv (a : A) := (mem_filter.mp (mem_sdiff.mp (g a).property).1).2
  have diff (a : A) (b : ↥(Lᶜ)) : (g a).val ≠ f b :=
    fun e => fresh a (mem_image.mpr ⟨b,mem_univ _,e.symm⟩)
  let h (a : ↥(Lᶜ)) := if m : a.val ∈ A then (g ⟨a.val,m⟩).val else f a
  have hi : Function.Injective h := by
    intro a b e
    unfold h at e
    split at e <;> split at e
    · exact Subtype.ext (congrArg (fun x : A => x.val) (gi (Subtype.ext e)))
    · exact diff _ _ e |>.elim
    · exact diff _ _ e.symm |>.elim
    · exact fi e
  have hv (a) : G.Adj (h a) v := by
    unfold h
    split
    · exact gv _
    · exact fv _
  have hom (a b : ↥(Lᶜ)) (ab : D.Adj a.val b.val) : G.Adj (h a) (h b) := by
    by_cases ha : a.val ∈ A
    · rw [show h a = (g ⟨a.val,ha⟩).val by simp [h,ha]]
      by_cases hb : b.val ∈ A
      · simp only [h,dif_pos hb]
        exact g.map_adj' (u := ⟨a.val,ha⟩) (v := ⟨b.val,hb⟩) ab
      · simp only [h,dif_neg hb]
        obtain ⟨l,rfl⟩ := boundary a b ab ha hb
        exact free_beats_parents tour v common plan sink three f fi fv bad _ (gv _) (fresh _) l
    · have hb : b.val ∉ A := fun m => ha (closed a b ab m)
      simp only [h,dif_neg ha,dif_neg hb]
      exact f.map_adj' (u := a) (v := b) ab
  let j : Copy D L G := ⟨h,fun e => hom _ _ e⟩
  have gone : f (plan.parent i) ∉ coreImage h := by
    intro used
    obtain ⟨b,_,e⟩ := mem_image.mp used
    unfold h at e
    split at e
    · exact diff _ _ e
    · rename_i m
      exact m ((fi e).symm ▸ inside)
  have win := free_beats_parents tour v common plan sink three j hi hv bad _ (fv _) gone i
  have back := free_beats_parents tour v common plan sink three f fi fv bad _
    (gv ⟨_,inside⟩) (fresh ⟨_,inside⟩) i
  change G.Adj (f (plan.parent i)) (h (plan.parent i)) at win
  simp only [h,dif_pos inside] at win
  exact (tour.2 _ _ (diff ⟨_,inside⟩ (plan.parent i))).mp back win

#print axioms free_beats_parents
#print axioms embeds_of_inward_boundary
end SumnerLowDegree.HallCut
