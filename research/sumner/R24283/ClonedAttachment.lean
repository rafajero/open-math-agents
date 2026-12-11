import RigidRoot

open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih exists_orientedTree_of_acyclic)

namespace SumnerLowDegree.ClonedAttachment
open Degrees

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V} [DecidableRel G.Adj] {C : Finset W} {n : ℕ}

/-- Two interchangeable positions for a leaf of an induced forest, ordered by their
mutual tournament arc. Embed a forest obtained by attaching a parallel leaf. -/
theorem exists_ordinary_clone (ih : Induction.SmallerSumner n) (tree : IsOrientedTree D)
    (tour : G.IsTournament) (spare : W) (outside : spare ∉ C) (z a : C)
    (edge : D.Adj z.val a.val ∨ D.Adj a.val z.val)
    (leaf : ∀ d : C, D.Adj z.val d.val ∨ D.Adj d.val z.val → d = a)
    (v : V) (small : C.card + 1 < n) (space : 2*C.card ≤ #(inc G.Adj univ v)) :
    ∃ g : RigidRoot.onSet D C →g G, Function.Injective g ∧
      (∀ d : C, G.Adj (g d) v) ∧ ∃ w : V, G.Adj w v ∧
      (∀ d : C, g d ≠ w) ∧ G.Adj (g z) w ∧
      (∀ d : C, D.Adj z.val d.val → G.Adj w (g d)) ∧
      (∀ d : C, D.Adj d.val z.val → G.Adj (g d) w) := by
  classical
  obtain ⟨T, tt, ori⟩ := tree
  let base : SimpleGraph W := {
    Adj x y := x ∈ C ∧ y ∈ C ∧ T.Adj x y
    symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2.2.ne rfl⟩ }
  let H := base ⊔ SimpleGraph.edge spare a.val
  have ne (d : C) : spare ≠ d.val := fun eq => outside (eq ▸ d.property)
  have emptyN : base.neighborSet spare = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => outside h.1
  have below : base ≤ T := fun _ _ e => e.2.2
  have acyc : H.IsAcyclic :=
    (tt.isAcyclic.anti below).sup_edge_of_not_reachable
      (SimpleGraph.not_reachable_of_neighborSet_left_eq_empty (ne a) emptyN)
  let fold (x : W) := if x = spare then z.val else x
  have foldC (d : C) : fold d.val = d.val := if_neg (ne d).symm
  have foldS : fold spare = z.val := if_pos rfl
  have za : T.Adj z.val a.val := edge.elim (ori.1 _ _) (fun h => (ori.1 _ _ h).symm)
  have folded (x y : W) (e : H.Adj x y) : T.Adj (fold x) (fold y) := by
    rcases e with h|h
    · exact (foldC ⟨x,h.1⟩).symm ▸ (foldC ⟨y,h.2.1⟩).symm ▸ h.2.2
    · rcases ((SimpleGraph.edge_adj ..).mp h).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simpa only [foldS,foldC] using za
      · simpa only [foldS,foldC] using za.symm
  let E : Digraph W := ⟨fun x y => H.Adj x y ∧ D.Adj (fold x) (fold y)⟩
  have orientation : E.IsOrientation H := by
    refine ⟨fun _ _ e => e.1,?_⟩
    intro x y h
    change (H.Adj x y ∧ _) ↔ ¬ (H.Adj y x ∧ _)
    simpa only [h,h.symm,true_and] using ori.2 _ _ (folded _ _ h)
  let : Nonempty W := ⟨spare⟩
  obtain ⟨E', extE, treeE⟩ := exists_orientedTree_of_acyclic E acyc orientation
  let K := insert spare C
  let I := inc G.Adj univ v
  change 2*C.card ≤ I.card at space
  have ksize : K.card = C.card + 1 := card_insert_of_notMem outside
  have cpos := Finset.card_pos.mpr (show C.Nonempty from ⟨z,z.property⟩)
  obtain ⟨f, fi⟩ := embeds_induced_forest_of_ih ih treeE (A := K) (by omega)
    (by omega) tour (U := I) (by omega) (by omega)
  let pos (d : C) : K := ⟨d.val,mem_insert_of_mem d.property⟩
  let extra : K := ⟨spare,mem_insert_self ..⟩
  let img (k : K) := (f k).val
  have inj : Function.Injective img := fun x y h => fi (Subtype.ext h)
  have ordinary (k : K) : G.Adj (img k) v := (mem_filter.mp (f k).property).2
  have different : img (pos z) ≠ img extra := fun h => ne z (congrArg Subtype.val (inj h)).symm
  obtain ⟨r,s,types,rs⟩ : ∃ r s : K,
      ((r = pos z ∧ s = extra) ∨ (r = extra ∧ s = pos z)) ∧ G.Adj (img r) (img s) := by
    by_cases h : G.Adj (img (pos z)) (img extra)
    · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,h⟩
    · exact ⟨_,_,Or.inr ⟨rfl,rfl⟩,(tour.2 _ _ different.symm).mpr h⟩
  have rtype : r = pos z ∨ r = extra := types.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have stype : s = pos z ∨ s = extra := types.elim (fun h => .inr h.2) (fun h => .inl h.2)
  have folder {k : K} (t : k = pos z ∨ k = extra) : fold k.val = z.val :=
    t.elim (fun h => h ▸ foldC z) (fun h => h ▸ foldS)
  have pairEdge {k : K} (t : k = pos z ∨ k = extra) : H.Adj k.val a.val := by
    rcases t with rfl|rfl
    · exact Or.inl ⟨z.property,a.property,za⟩
    · exact Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,ne a⟩)
  have away {k : K} (t : k = pos z ∨ k = extra) {d : C} (hd : d ≠ z) :
      k ≠ pos d := by
    rcases t with rfl|rfl
    · exact fun h => hd (Subtype.ext (congrArg Subtype.val h).symm)
    · exact fun h => ne d (congrArg Subtype.val h)
  have arc (x y : K) (h : H.Adj x.val y.val) (d : D.Adj (fold x.val) (fold y.val)) :
      G.Adj (img x) (img y) := f.map_adj' (extE _ _ ⟨h,d⟩)
  have right {k : K} (t : k = pos z ∨ k = extra) (d : C) (h : D.Adj z.val d.val) :
      G.Adj (img k) (img (pos d)) := by
    have eq := leaf d (Or.inl h)
    subst d
    apply arc _ _ (pairEdge t)
    simpa only [pos,folder t,foldC] using h
  have left {k : K} (t : k = pos z ∨ k = extra) (d : C) (h : D.Adj d.val z.val) :
      G.Adj (img (pos d)) (img k) := by
    have eq := leaf d (Or.inr h)
    subst d
    apply arc _ _ (pairEdge t).symm
    simpa only [pos,folder t,foldC] using h
  let pick (d : C) := if d = z then r else pos d
  have pz : pick z = r := if_pos rfl
  have pd {d : C} (h : d ≠ z) : pick d = pos d := if_neg h
  have dz {d : C} (h : D.Adj z.val d.val ∨ D.Adj d.val z.val) : d ≠ z :=
    fun eq => T.loopless.irrefl _ (eq ▸ (h.elim (ori.1 _ _) (fun hd => (ori.1 _ _ hd).symm)))
  let g : RigidRoot.onSet D C →g G := ⟨fun d => img (pick d),by
    intro d e h
    by_cases hd : d = z
    · subst d
      simpa only [pz,pd (dz (.inl h))] using right rtype e h
    by_cases he : e = z
    · subst e
      simpa only [pz,pd (dz (.inr h))] using left rtype d h
    rw [pd hd,pd he]
    apply arc _ _ (Or.inl ⟨d.property,e.property,ori.1 _ _ h⟩)
    simpa only [pos,foldC] using h⟩
  refine ⟨g, ?_, fun d => ordinary (pick d), img s, ordinary s, ?_, ?_, ?_, ?_⟩
  · intro d e eq
    have kp : pick d = pick e := inj eq
    by_cases hd : d = z <;> by_cases he : e = z
    · exact hd.trans he.symm
    · exact (away rtype he (by simpa only [hd,pz,pd he] using kp)).elim
    · exact (away rtype hd (by simpa only [he,pz,pd hd] using kp.symm)).elim
    · exact Subtype.ext (congrArg (fun k : K => k.val) (by simpa only [pd hd,pd he] using kp : pos d = pos e))
  · intro d eq
    have kp : pick d = s := inj eq
    by_cases hd : d = z
    · have same : r = s := by simpa only [hd,pz] using kp
      exact tour.1 _ (same ▸ rs)
    · exact away stype hd ((pd hd).symm.trans kp).symm
  · change G.Adj (img (pick z)) (img s)
    rw [pz]
    exact rs
  · intro d h
    change G.Adj (img s) (img (pick d))
    rw [pd (dz (.inl h))]
    exact right stype d h
  · intro d h
    change G.Adj (img (pick d)) (img s)
    rw [pd (dz (.inr h))]
    exact left stype d h

#print axioms exists_ordinary_clone

end SumnerLowDegree.ClonedAttachment
