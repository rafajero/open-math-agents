import BinaryBranchOrientation

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.BinaryBranchRepair
open Degrees HallCut

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {L : Finset W} {n : ℕ} {p u : ↥(Lᶜ)} {v : V} {B C : Finset W}

/-- Two deferred sibling sinks can be restored to a copy lying wholly among
the predecessors of the pivot. -/
private theorem embeds_of_ordinary_siblings (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true)
    (f : ThreeLeafPin.Copy D L G) (fi : Function.Injective f)
    (ordinary : ∀ a, G.Adj (f a) v) : Embeds D G := by
  classical
  by_contra bad
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < L.card by omega)
  let l : L := ⟨s,hs⟩
  have parent := congrArg Subtype.val (siblings l).1
  have ps : D.Adj p.val s := ((P.arcs l p.val).1).mpr ⟨parent.symm,(siblings l).2⟩
  have leaf : (∀ x, D.Adj x s → x = p.val) ∧ (∀ x, ¬ D.Adj s x) :=
    ⟨fun x xs => ((P.arcs l x).1.mp xs).1.trans parent, (sink_of_plan P l (siblings l).2).2⟩
  obtain ⟨q,vq,pq,_,_⟩ := FilteredFanWitness.common_scored_successor (by omega) ih pat tree host
    tour p.val s ps leaf bad v (f p)
  let K := coreImage (fun a => f a)
  have vq' : v ≠ q := fun e => tour.1 q (e ▸ vq)
  have vFree : v ∉ K := by
    rintro used
    obtain ⟨a,_,eq⟩ := mem_image.mp used
    exact tour.1 v (eq ▸ ordinary a)
  have qFree : q ∉ K := by
    rintro used
    obtain ⟨a,_,eq⟩ := mem_image.mp used
    exact (tour.2 v q vq').mp vq (eq ▸ ordinary a)
  have sub : ({v,q} : Finset V) ⊆ out G.Adj Kᶜ (f p) :=
    insert_subset (mem_filter.mpr ⟨mem_compl.mpr vFree,ordinary p⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_compl.mpr qFree,pq⟩))
  have count := card_le_card sub
  rw [card_pair vq'] at count
  have few := ThreeLeafPin.few_free P p siblings f fi bad
  change #(out G.Adj Kᶜ (f p)) < L.card at few
  omega

/-- With enough reserved positions, a second ordinary copy of the branch
can replace the fixed copy while freeing its old root to host the source. -/
theorem embeds_of_ordinary_branch_replacement (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true)
    (incoming : ∃ r : ↥(Lᶜ), D.Adj r.val p.val)
    (four : #(out G.Adj univ v) = 4) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val)
    (partition : B ∪ C = (Lᶜ).erase u.val) (disjoint : Disjoint B C)
    (separate : ∀ a ∈ B, ∀ d ∈ C, ¬ D.Adj a d ∧ ¬ D.Adj d a)
    (sizeB : 2 ≤ B.card) (y : B) (z : C)
    (children : ∀ a : ↥(Lᶜ), D.Adj u.val a.val ↔ a.val = y.val ∨ a.val = z.val)
    (g k : RigidRoot.onSet D C →g G) (gi : Function.Injective g) (ki : Function.Injective k)
    (ordinary : ∀ d : C, G.Adj (g d) v) (kOrd : ∀ d : C, G.Adj (k d) v)
    (S : Finset V) (room : B.card + S.card ≤ C.card + 1)
    (replacement : ∀ d : C, k d = g d ∨ k d ∈ S)
    (freed : ∀ d : C, k d ≠ g z) (zw : G.Adj (g z) (k z)) : Embeds D G := by
  classical
  by_contra bad
  obtain ⟨h,hi,located,zy⟩ := BinaryBranchOrientation.fixed_branch_dominates_other
    hn ih pat tree host tour two P siblings incoming bad four source partition disjoint separate
    sizeB y z children g gi ordinary S room
  have hI (a : B) : G.Adj (h a) v :=
    (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (located a)).1).1).2
  have hNotG (a : B) (d : C) : h a ≠ g d := fun e =>
    (mem_sdiff.mp (mem_sdiff.mp (located a)).1).2 (e.symm ▸ mem_image_of_mem _ (mem_univ d))
  have hk (a : B) (d : C) : h a ≠ k d := by
    intro eq
    rcases replacement d with same | reserved
    · exact hNotG a d (eq.trans same)
    · exact (mem_sdiff.mp (located a)).2 (eq.symm ▸ reserved)
  have part (a : ↥(Lᶜ)) (au : a ≠ u) (aB : a.val ∉ B) : a.val ∈ C := by
    have h : a.val ∈ B ∪ C := partition.symm ▸
      mem_erase.mpr ⟨fun eq => au (Subtype.ext eq),a.property⟩
    exact (mem_union.mp h).resolve_left aB
  let f (a : ↥(Lᶜ)) : V :=
    if au : a = u then g z else
      if aB : a.val ∈ B then h ⟨a.val,aB⟩ else k ⟨a.val,part a au aB⟩
  have allOrd (a : ↥(Lᶜ)) : G.Adj (f a) v := by
    by_cases au : a = u
    · simpa only [f,dif_pos au] using ordinary z
    by_cases aB : a.val ∈ B
    · simpa only [f,dif_neg au,dif_pos aB] using hI ⟨a.val,aB⟩
    · simpa only [f,dif_neg au,dif_neg aB] using kOrd ⟨a.val,part a au aB⟩
  have rootFresh (a : ↥(Lᶜ)) (au : a ≠ u) : f a ≠ g z := by
    by_cases aB : a.val ∈ B
    · simpa only [f,dif_neg au,dif_pos aB] using hNotG ⟨a.val,aB⟩ z
    · simpa only [f,dif_neg au,dif_neg aB] using freed ⟨a.val,part a au aB⟩
  have injective : Function.Injective f := by
    intro a d eq
    by_cases au : a = u
    · by_cases du : d = u
      · exact au.trans du.symm
      · exact (rootFresh d du (by simpa only [f,dif_pos au] using eq.symm)).elim
    by_cases du : d = u
    · exact (rootFresh a au (by simpa only [f,dif_pos du] using eq)).elim
    by_cases aB : a.val ∈ B <;> by_cases dB : d.val ∈ B
    · simp only [f,dif_neg au,dif_neg du,dif_pos aB,dif_pos dB] at eq
      exact Subtype.ext (congrArg (fun x : B => x.val) (hi eq))
    · simp only [f,dif_neg au,dif_neg du,dif_pos aB,dif_neg dB] at eq
      exact (hk ⟨a.val,aB⟩ ⟨d.val,part d du dB⟩ eq).elim
    · simp only [f,dif_neg au,dif_neg du,dif_neg aB,dif_pos dB] at eq
      exact (hk ⟨d.val,dB⟩ ⟨a.val,part a au aB⟩ eq.symm).elim
    · simp only [f,dif_neg au,dif_neg du,dif_neg aB,dif_neg dB] at eq
      exact Subtype.ext (congrArg (fun x : C => x.val) (ki eq))
  let F : ThreeLeafPin.Copy D L G := ⟨f,by
    intro a d ad
    have du : d ≠ u := fun eq => source a (eq ▸ ad)
    by_cases au : a = u
    · rcases (children d).mp (au ▸ ad) with dy | dz
      · have dB : d.val ∈ B := dy.symm ▸ y.property
        have de : (⟨d.val,dB⟩ : B) = y := Subtype.ext dy
        simpa only [f,dif_pos au,dif_neg du,dif_pos dB,de] using zy
      · have dB : d.val ∉ B := fun db => disjoint_left.mp disjoint db (dz.symm ▸ z.property)
        have de : (⟨d.val,part d du dB⟩ : C) = z := Subtype.ext dz
        simpa only [f,dif_pos au,dif_neg du,dif_neg dB,de] using zw
    by_cases aB : a.val ∈ B <;> by_cases dB : d.val ∈ B
    · simpa only [f,dif_neg au,dif_neg du,dif_pos aB,dif_pos dB] using
        h.map_adj' (u := ⟨a.val,aB⟩) (v := ⟨d.val,dB⟩) ad
    · exact ((separate _ aB _ (part d du dB)).1 ad).elim
    · exact ((separate _ dB _ (part a au aB)).2 ad).elim
    · simpa only [f,dif_neg au,dif_neg du,dif_neg aB,dif_neg dB] using
        k.map_adj' (u := ⟨a.val,part a au aB⟩) (v := ⟨d.val,part d du dB⟩) ad⟩
  exact bad (embeds_of_ordinary_siblings hn ih pat tree host tour two P siblings F injective allOrd)

/-- If a fixed branch has a fresh alternative image for its root in the
pivot's predecessor set, preserving the root's incidences, put the source
at the original root and reserve the alternative for the displaced root. -/
theorem embeds_of_ordinary_clone (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (two : L.card = 2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l = p ∧ P.sink l = true)
    (incoming : ∃ r : ↥(Lᶜ), D.Adj r.val p.val)
    (four : #(out G.Adj univ v) = 4) (source : ∀ a : ↥(Lᶜ), ¬ D.Adj a.val u.val)
    (partition : B ∪ C = (Lᶜ).erase u.val) (disjoint : Disjoint B C)
    (separate : ∀ a ∈ B, ∀ d ∈ C, ¬ D.Adj a d ∧ ¬ D.Adj d a)
    (sizeB : 2 ≤ B.card) (y : B) (z : C)
    (children : ∀ a : ↥(Lᶜ), D.Adj u.val a.val ↔ a.val = y.val ∨ a.val = z.val)
    (room : B.card ≤ C.card)
    (g : RigidRoot.onSet D C →g G) (gi : Function.Injective g)
    (ordinary : ∀ d : C, G.Adj (g d) v) (w : V) (wv : G.Adj w v)
    (fresh : ∀ d : C, g d ≠ w) (zw : G.Adj (g z) w)
    (relocate : ∀ d : C, (D.Adj z.val d.val → G.Adj w (g d)) ∧
      (D.Adj d.val z.val → G.Adj (g d) w)) : Embeds D G := by
  classical
  let k (d : C) : V := if d = z then w else g d
  have kOrd (d : C) : G.Adj (k d) v := by
    by_cases dz : d = z <;> simp [k,dz,wv,ordinary]
  have kInj : Function.Injective k := by
    intro a d eq
    by_cases az : a = z <;> by_cases dz : d = z
    · exact az.trans dz.symm
    · exact ((fresh d) (by simpa [k,az,dz] using eq.symm)).elim
    · exact ((fresh a) (by simpa [k,az,dz] using eq)).elim
    · exact gi (by simpa [k,az,dz] using eq)
  have zk (d : C) : g z ≠ k d := by
    by_cases dz : d = z
    · simpa [k,dz] using fresh z
    · exact fun eq => dz (gi (by simpa [k,dz] using eq)).symm
  have kArc {a d : C} (ad : D.Adj a.val d.val) : G.Adj (k a) (k d) := by
    have ne : a ≠ d := by
      intro eq
      subst d
      exact tour.1 (g a) (g.map_adj' ad)
    by_cases az : a = z
    · subst a
      simpa [k,ne.symm] using (relocate d).1 ad
    by_cases dz : d = z
    · subst d
      simpa [k,az] using (relocate a).2 ad
    · simpa [k,az,dz] using g.map_adj' (u := a) (v := d) ad
  let g' : RigidRoot.onSet D C →g G := ⟨k,fun {_ _} arc => kArc arc⟩
  have moved (d : C) : g' d = g d ∨ g' d ∈ ({w} : Finset V) := by
    by_cases dz : d = z
    · exact Or.inr (by simp [g',k,dz])
    · exact Or.inl (by simp [g',k,dz])
  have rootEdge : G.Adj (g z) (g' z) := by simpa [g',k] using zw
  exact embeds_of_ordinary_branch_replacement hn ih pat tree host tour two P siblings incoming
    four source partition disjoint separate sizeB y z children g g' gi kInj ordinary kOrd
    {w} (by simpa using Nat.add_le_add_right room 1) moved (fun d => (zk d).symm) rootEdge

#print axioms embeds_of_ordinary_siblings
#print axioms embeds_of_ordinary_branch_replacement
#print axioms embeds_of_ordinary_clone

end SumnerLowDegree.BinaryBranchRepair
