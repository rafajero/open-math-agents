import VirtualOrientation
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih adj_ne_of_isOrientation)
namespace SumnerLowDegree.PrescribedCut
open Degrees HallCut
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

omit [DecidableRel D.Adj] in
/-- Embedding the forest after one additional deletion gives control of the
preimage of the virtual pivot and leaves one prescribed ordinary position unused. -/
theorem punctured_copy {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card=2) (v : V) (degree : #(out G.Adj univ v) ≤ 4)
    (u : ↥(Lᶜ)) (z : V) (zv : z≠v) :
    ∃ f : ↥(Lᶜ) → V, Function.Injective f ∧ f u = v ∧
      (∀ a, a ≠ u → G.Adj (f a) v) ∧ (∀ a, f a ≠ z) ∧
      ∀ a b : ↥(Lᶜ), a ≠ u → b ≠ u → D.Adj a.val b.val → G.Adj (f a) (f b) := by
  classical
  let A := (Lᶜ).erase u.val
  let I := inc G.Adj univ v
  let U := I.erase z
  have sz : A.card = n-3 := by
    dsimp [A]; rw [card_erase_of_mem u.property,card_compl,pat,two]; omega
  have sp := Degrees.split G.Adj tour (mem_univ v)
  rw [card_univ,host] at sp
  change #(out G.Adj univ v) + I.card + 1 = 2*n-2 at sp
  have rooms : I.card ≤ U.card+1 := by
    by_cases zh : z ∈ I
    · rw [show U = I.erase z from rfl,card_erase_of_mem zh];omega
    · rw [show U = I.erase z from rfl,erase_eq_of_notMem zh];omega
  obtain ⟨h,hi⟩ := embeds_induced_forest_of_ih ih tree (A:=A) (by omega) (by omega)
    tour (U:=U) (by omega) (by omega)
  let arg (a : ↥(Lᶜ)) (au : a≠u) : A :=
    ⟨a.val,mem_erase.mpr ⟨fun eq => au (Subtype.ext eq),a.property⟩⟩
  let f (a : ↥(Lᶜ)) := if au : a=u then v else (h (arg a au)).val
  have root : f u = v := by simp [f]
  have ordinary (a : ↥(Lᶜ)) (au : a≠u) : G.Adj (f a) v := by
    simp only [f,dif_neg au]
    exact (mem_filter.mp (mem_erase.mp (h (arg a au)).property).2).2
  have nv (a : ↥(Lᶜ)) (au : a≠u) : f a ≠ v := fun eq => tour.1 v (eq ▸ ordinary a au)
  refine ⟨f,?_,root,ordinary,?_,?_⟩
  · intro a b eq
    by_cases au : a=u
    · subst a
      by_contra bu
      exact nv b (Ne.symm bu) (eq.symm.trans root)
    · by_cases bu : b=u
      · exact (nv a au (eq.trans (bu.symm ▸ root))).elim
      · have matched : (h (arg a au)).val = (h (arg b bu)).val := by
          simpa only [f,dif_neg au,dif_neg bu] using eq
        exact Subtype.ext (congrArg (fun a : A => a.val) (hi (Subtype.ext matched)))
  · intro a
    by_cases au : a=u
    · simpa [au,root] using Ne.symm zv
    · simp only [f,dif_neg au]; exact (mem_erase.mp (h (arg a au)).property).1
  · intro a b au bu ab
    simp only [f,dif_neg au,dif_neg bu]
    exact h.map_adj' (u:=arg a au) (v:=arg b bu) ab

/-- For any designated vertex of the pruned tree, choose the artificial
orientation that realizes its actual in- and out-neighborhoods. -/
theorem copy_at_cut {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (host : Fintype.card V=2*n-2)
    (tour : G.IsTournament) (two : L.card=2) (v : V) (degree : #(out G.Adj univ v)≤4)
    (u : ↥(Lᶜ)) (z : V) (zv : z≠v) :
    ∃ B : Finset V, ∃ f : ThreeLeafPin.Copy D L (VirtualOrientation.cutHost G v B),
      Function.Injective f ∧ f u=v ∧ (∀ a, f a=v ∨ G.Adj (f a) v) ∧ ∀ a, f a≠z := by
  classical
  obtain ⟨f,fi,uv,ord,free,arcs⟩ := punctured_copy hn ih pat tree host tour two v degree u z zv
  obtain ⟨T,_,ori⟩ := tree
  let B := (univ.filter (fun a : ↥(Lᶜ) => D.Adj u.val a.val)).image f
  have nv (a : ↥(Lᶜ)) (au : a≠u) : f a ≠ v := fun e => au (fi (e.trans uv.symm))
  let g : ThreeLeafPin.Copy D L (VirtualOrientation.cutHost G v B) := ⟨f,by
    intro a b ab
    by_cases au : a=u
    · subst a
      have bu : b≠u := fun e => adj_ne_of_isOrientation ori ab (congrArg Subtype.val e.symm)
      exact (show (VirtualOrientation.cutHost G v B).Adj (f u) (f b) from by
        simpa only [VirtualOrientation.cutHost,uv,if_true] using
          And.intro (nv b bu) (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,ab⟩) : f b∈B))
    · by_cases bu : b=u
      · subst b
        have na : f a ∉ B := by
          rintro e
          obtain ⟨c,hc,eq⟩ := mem_image.mp e
          have ca := fi eq
          subst c
          exact ((ori.2 _ _ (ori.1 _ _ ab)).mp ab) (mem_filter.mp hc).2
        simpa only [VirtualOrientation.cutHost,nv a au,if_false,uv,if_true] using na
      · simpa only [VirtualOrientation.cutHost,nv a au,nv b bu,if_false] using arcs a b au bu ab⟩
  refine ⟨B,g,fi,uv,fun a => ?_,free⟩
  by_cases au : a=u
  · exact Or.inl (au.symm ▸ uv)
  · exact Or.inr (ord a au)

omit [DecidableRel D.Adj] in
/-- For a prescribed source, the universal virtual source works for every
omitted ordinary position, independently of that choice. -/
theorem copy_at_source {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (host : Fintype.card V=2*n-2)
    (tour : G.IsTournament) (two : L.card=2) (v : V) (degree : #(out G.Adj univ v)≤4)
    (u : ↥(Lᶜ)) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val) (z : V) (zv : z≠v) :
    ∃ f : ThreeLeafPin.Copy D L (VirtualSource.virtual G v), Function.Injective f ∧ f u=v ∧
      (∀ a, f a=v ∨ G.Adj (f a) v) ∧ ∀ a, f a≠z := by
  obtain ⟨f,fi,uv,ord,free,arcs⟩ := punctured_copy hn ih pat tree host tour two v degree u z zv
  let g : ThreeLeafPin.Copy D L (VirtualSource.virtual G v) := ⟨f,by
    intro a b ab
    have bu : b≠u := fun e => source a (e ▸ ab)
    refine ⟨fun eq => bu (fi (eq.trans uv.symm)),?_⟩
    by_cases au : a=u
    · exact Or.inl (au.symm ▸ uv)
    · exact Or.inr (arcs a b au bu ab)⟩
  refine ⟨g,fi,uv,fun a => ?_,free⟩
  by_cases au : a=u
  · exact Or.inl (au.symm ▸ uv)
  · exact Or.inr (ord a au)

#print axioms punctured_copy
#print axioms copy_at_cut
#print axioms copy_at_source
end SumnerLowDegree.PrescribedCut
