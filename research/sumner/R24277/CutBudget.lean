import VirtualOrientation

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.VirtualOrientation
open Degrees HallCut
open VirtualSource (replace)

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
  {L : Finset W} {n : ℕ}

abbrev retainedIn (D : Digraph W) [DecidableRel D.Adj] (L : Finset W) (u : ↥(Lᶜ)) : Finset ↥(Lᶜ) :=
  univ.filter fun b => D.Adj b.val u.val

abbrev retainedOut (D : Digraph W) [DecidableRel D.Adj] (L : Finset W) (u : ↥(Lᶜ)) : Finset ↥(Lᶜ) :=
  univ.filter fun b => D.Adj u.val b.val

abbrev colorWins (G : Digraph V) [DecidableRel G.Adj] (v y : V) : Finset V :=
  out G.Adj (out G.Adj univ v) y

/-- A retained outgoing neighbor excludes the colors it beats. A retained
incoming neighbor excludes the colors it loses to. -/
def incidentCost (D : Digraph W) [DecidableRel D.Adj] (L : Finset W)
    (G : Digraph V) [DecidableRel G.Adj] (v : V) (u : ↥(Lᶜ)) (f : ↥(Lᶜ) → V) : ℕ :=
  (∑ b ∈ retainedIn D L u, (4 - (colorWins G v (f b)).card)) +
    ∑ b ∈ retainedOut D L u, (colorWins G v (f b)).card

/-- Images of the two kinds of neighbors must fit on their respective sides
of the virtual cut, even when the virtual pivot represents an internal vertex. -/
theorem neighbor_images_in_cut (tour : G.IsTournament) (v : V) (B : Finset V)
    (f : ThreeLeafPin.Copy D L (cutHost G v B)) (zone : ∀ a, f a = v ∨ G.Adj (f a) v)
    (u : ↥(Lᶜ)) (uv : f u = v) :
    (∀ b ∈ retainedIn D L u, f b ∈ inc G.Adj univ v \ B) ∧
      (∀ b ∈ retainedOut D L u, f b ∈ B) := by
  constructor
  · intro b hb
    have edge := f.map_adj' (u:=b) (v:=u) (mem_filter.mp hb).2
    rw [uv] at edge
    have away : f b ≠ v := by
      intro e
      apply (cut_tournament tour v B).1 v
      simpa only [e] using edge
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (zone b).resolve_left away⟩,?_⟩
    simpa [cutHost,away] using edge
  · intro b hb
    have edge := f.map_adj' (u:=u) (v:=b) (mem_filter.mp hb).2
    have inCut : f b ≠ v ∧ f b ∈ B := by simpa [cutHost,uv] using edge
    exact inCut.2

/-- Counting conflicting colors by their incident witnesses gives the total
cost bound. A color with more than one witness may be counted more than once. -/
theorem conflict_card_le_incident_cost (tour : G.IsTournament) (v : V)
    (four : #(out G.Adj univ v) = 4) (B : Finset V)
    (f : ThreeLeafPin.Copy D L (cutHost G v B)) (zone : ∀ a, f a = v ∨ G.Adj (f a) v)
    (u : ↥(Lᶜ)) (uv : f u = v) (C : Finset V) (CQ : C ⊆ out G.Adj univ v)
    (badColors : ∀ q ∈ C, conflicts D L G u f q) : C.card ≤ incidentCost D L G v u f := by
  classical
  let Q := out G.Adj univ v
  let badIn (b : ↥(Lᶜ)) := Q \ colorWins G v (f b)
  let badOut (b : ↥(Lᶜ)) := colorWins G v (f b)
  have Qcard : Q.card = 4 := four
  have countIn (b : ↥(Lᶜ)) : (badIn b).card = 4 - (colorWins G v (f b)).card := by
    change (Q \ colorWins G v (f b)).card = _
    have sub : colorWins G v (f b) ⊆ Q := filter_subset _ _
    rw [card_sdiff_of_subset sub,Qcard]
  have covering : C ⊆ (retainedIn D L u).biUnion badIn ∪ (retainedOut D L u).biUnion badOut := by
    intro q hq
    have qQ : q ∈ Q := CQ hq
    obtain ⟨b,h⟩ := badColors q hq
    rcases h with ⟨ub,miss⟩ | ⟨bu,miss⟩
    · have edge := f.map_adj' (u:=u) (v:=b) ub
      have away : f b ≠ v := by
        intro e
        exact (cut_tournament tour v B).1 v (by simpa only [uv,e] using edge)
      have yv := (zone b).resolve_left away
      have vq := (mem_filter.mp qQ).2
      have yq : f b ≠ q := fun e => (tour.2 _ _ away).mp yv (e.symm ▸ vq)
      exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,ub⟩,
        mem_filter.mpr ⟨qQ,(tour.2 _ _ yq).mpr miss⟩⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,bu⟩,
        mem_sdiff.mpr ⟨qQ,fun h => miss (mem_filter.mp h).2⟩⟩)
  calc
    C.card ≤ #((retainedIn D L u).biUnion badIn ∪ (retainedOut D L u).biUnion badOut) := card_le_card covering
    _ ≤ #((retainedIn D L u).biUnion badIn) + #((retainedOut D L u).biUnion badOut) := card_union_le _ _
    _ ≤ incidentCost D L G v u f := by
      exact Nat.add_le_add (by simpa only [countIn] using (card_biUnion_le (s := retainedIn D L u) (t := badIn)))
        (card_biUnion_le (s := retainedOut D L u) (t := badOut))

omit [Fintype V] [DecidableRel D.Adj] [DecidableRel G.Adj] in
/-- A failure of the relocation preserves a witness at a retained neighbor
of the vertex occupying the virtual pivot. -/
theorem conflict_of_not_agrees (tour : G.IsTournament) (v q : V) (B : Finset V)
    (f : ThreeLeafPin.Copy D L (cutHost G v B)) (fi : Function.Injective f)
    (u : ↥(Lᶜ)) (uv : f u = v) (bad : ¬ agrees D L G v f q) : conflicts D L G u f q := by
  classical
  by_contra! noConflict
  apply bad
  intro a b ab
  have edge := f.map_adj' (u:=a) (v:=b) ab
  by_cases av : f a = v
  · have ae := fi (av.trans uv.symm)
    subst a
    have bv : f b ≠ v := fun e => (cut_tournament tour v B).1 v (by simpa only [uv,e] using edge)
    have qb : G.Adj q (f b) := by
      by_contra no
      exact noConflict ⟨b,Or.inl ⟨ab,no⟩⟩
    simpa only [replace,uv,if_true,bv,if_false] using qb
  · by_cases bv : f b = v
    · have be := fi (bv.trans uv.symm)
      subst b
      have aq : G.Adj (f a) q := by
        by_contra no
        exact noConflict ⟨a,Or.inr ⟨ab,no⟩⟩
      simpa only [replace,uv,if_true,av,if_false] using aq
    · simpa only [replace,cutHost,av,bv,if_false] using edge

/-- A relocation of a parent itself, or of a vertex pointing to a parent,
would contradict the retained-color restriction under failed pinning. -/
theorem no_agree_near_sink_parent (hn : 3 ≤ n) (tour : G.IsTournament)
    (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (two : L.card = 2) (P : LeafPlan D L) (pure : ∀ l, P.sink l = true)
    (i j : L) (diff : P.parent i ≠ P.parent j) (v q : V) (vq : G.Adj v q)
    (f : ↥(Lᶜ) → V) (fi : Function.Injective f) (zone : ∀ a, f a = v ∨ G.Adj (f a) v)
    (u : ↥(Lᶜ)) (uv : f u = v) (near : ∃ l, u = P.parent l ∨ D.Adj u.val (P.parent l).val)
    (bad : ¬ HasPinnedSink D G v) : ¬ agrees D L G v f q := by
  intro ok
  obtain ⟨g,gi,image,retained⟩ := repair tour v q vq f fi zone ok
  obtain ⟨l,close⟩ := near
  have clas := ((QuartetClasses.retained_color_of_failed_pin hn tour exc two P pure i j diff
    g gi v q vq retained bad).2 l).1
  have gv : G.Adj (g (P.parent l)) v := (mem_filter.mp (mem_filter.mp clas).1).2
  have gu : g u = q := by simp [image,replace,uv]
  rcases close with same | up
  · have qv : G.Adj q v := (same ▸ gu : g (P.parent l) = q) ▸ gv
    exact (tour.2 v q (fun e => tour.1 q (e ▸ vq))).mp vq qv
  · have qg : G.Adj q (g (P.parent l)) := gu ▸ g.map_adj' (u:=u) (v:=P.parent l) up
    have wins : colorWins G v (g (P.parent l)) = {q} := (mem_filter.mp clas).2
    have hit : q ∈ colorWins G v (g (P.parent l)) := by rw [wins]; exact mem_singleton_self q
    have gq := (mem_filter.mp hit).2
    have ne : g (P.parent l) ≠ q := fun e => tour.1 q (e ▸ gq)
    exact (tour.2 _ _ ne).mp gq qg

/-- Every virtual cut in a failed instance supplies one actual copy and a
vertex whose incident cost is at least three. The same copy has cost at
least four if that vertex is a deferred leaf's parent or points to one. -/
theorem exists_cost_of_failed_pin (hn : 4 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (two : L.card = 2) (P : LeafPlan D L) (pure : ∀ l, P.sink l = true)
    (i j : L) (diff : P.parent i ≠ P.parent j) (v : V) (four : #(out G.Adj univ v) = 4)
    (bad : ¬ HasPinnedSink D G v) (B : Finset V) :
    ∃ (f : ThreeLeafPin.Copy D L (cutHost G v B)) (u : ↥(Lᶜ)),
      Function.Injective f ∧ (∀ a, f a = v ∨ G.Adj (f a) v) ∧ f u = v ∧
      3 ≤ incidentCost D L G v u f ∧
      ((∃ l, u = P.parent l ∨ D.Adj u.val (P.parent l).val) → 4 ≤ incidentCost D L G v u f) := by
  obtain ⟨f,u,C,fi,zone,uv,CQ,three,conflict⟩ := three_incompatible hn ih pat tree host tour exc
    two P pure i j diff v four bad B
  refine ⟨f,u,fi,zone,uv,(three.trans (conflict_card_le_incident_cost tour v four B f zone u uv C CQ conflict)),?_⟩
  intro near
  rw [←four]
  exact conflict_card_le_incident_cost tour v four B f zone u uv _ (fun _ h => h)
    (fun q hq => conflict_of_not_agrees tour v q B f fi u uv
      (no_agree_near_sink_parent (by omega) tour exc two P pure i j diff v q (mem_filter.mp hq).2 f fi zone u uv near bad))

/-- If the weighted retained degree is at most two at every vertex that
fits the cut sides, the sink pin succeeds. A vertex that is a parent or
points to one may use budget three. -/
theorem pinned_of_cut_budget (hn : 4 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D) (host : Fintype.card V = 2*n-2)
    (tour : G.IsTournament) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (two : L.card = 2) (P : LeafPlan D L) (pure : ∀ l, P.sink l = true)
    (i j : L) (diff : P.parent i ≠ P.parent j) (v : V) (four : #(out G.Adj univ v) = 4)
    (B : Finset V) (α β : ℕ)
    (inCost : ∀ y ∈ inc G.Adj univ v \ B, 4 - (colorWins G v y).card ≤ α)
    (outCost : ∀ y ∈ B, (colorWins G v y).card ≤ β)
    (budget : ∀ u : ↥(Lᶜ), (retainedIn D L u).card ≤ #(inc G.Adj univ v \ B) →
      (retainedOut D L u).card ≤ B.card →
      α * (retainedIn D L u).card + β * (retainedOut D L u).card ≤ 2 ∨
        ((∃ l, u = P.parent l ∨ D.Adj u.val (P.parent l).val) ∧
          α * (retainedIn D L u).card + β * (retainedOut D L u).card ≤ 3)) : HasPinnedSink D G v := by
  classical
  by_contra bad
  obtain ⟨f,u,fi,zone,uv,three,fourNear⟩ := exists_cost_of_failed_pin hn ih pat tree host tour exc
    two P pure i j diff v four bad B
  obtain ⟨placeIn,placeOut⟩ := neighbor_images_in_cut tour v B f zone u uv
  have fits {A : Finset ↥(Lᶜ)} {T : Finset V} (maps : ∀ b ∈ A, f b ∈ T) : A.card ≤ T.card :=
    card_le_card_of_injOn f maps fi.injOn
  have inTotal : (∑ b ∈ retainedIn D L u, (4 - (colorWins G v (f b)).card)) ≤
      α * (retainedIn D L u).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := retainedIn D L u) (g := fun _ => α)
      (fun b hb => inCost (f b) (placeIn b hb)))
  have outTotal : (∑ b ∈ retainedOut D L u, (colorWins G v (f b)).card) ≤
      β * (retainedOut D L u).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := retainedOut D L u) (g := fun _ => β)
      (fun b hb => outCost (f b) (placeOut b hb)))
  have total : incidentCost D L G v u f ≤ α * (retainedIn D L u).card + β * (retainedOut D L u).card :=
    Nat.add_le_add inTotal outTotal
  rcases budget u (fits placeIn) (fits placeOut) with h | ⟨near,h⟩
  · exact (by decide : ¬ 3 ≤ 2) (three.trans (total.trans h))
  · exact (by decide : ¬ 4 ≤ 3) ((fourNear near).trans (total.trans h))

#print axioms retainedIn
#print axioms retainedOut
#print axioms colorWins
#print axioms incidentCost
#print axioms neighbor_images_in_cut
#print axioms conflict_card_le_incident_cost
#print axioms conflict_of_not_agrees
#print axioms no_agree_near_sink_parent
#print axioms exists_cost_of_failed_pin
#print axioms pinned_of_cut_budget

end SumnerLowDegree.VirtualOrientation
