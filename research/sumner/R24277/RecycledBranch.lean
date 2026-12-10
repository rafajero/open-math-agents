import RemoteBranch
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.RemoteBranch
open Degrees HallCut
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}
    {n : ℕ} {p u : ↥(Lᶜ)} {v : V}

def reusable (pool : RemotePool.Pool D L G n p u v) (C : Finset W) : Finset ↥(Lᶜ) :=
  univ.filter fun b => b.val ∈ C ∧ G.Adj (pool.g b) (pool.g p)

/-- Count every old position of the branch that beats the retained parent;
none of those positions is the pivot or its reserved successor. -/
theorem restore_with_recycling (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (tour : G.IsTournament)
    (two : L.card=2) (P : LeafPlan D L) (siblings : ∀ l, P.parent l=p ∧ P.sink l=true)
    (pool : RemotePool.Pool D L G n p u v) (C : Finset W) (sub : C ⊆ Lᶜ)
    (uc : u.val ∈ C) (pc : p.val ∉ C)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b=p) ∧ ¬ D.Adj b.val a.val)
    (room : 2*C.card-2 ≤ n-1 + #(reusable pool C)) : Embeds D G := by
  classical
  let E := reusable pool C
  let old := E.image fun b => pool.g b
  let T := pool.R ∪ old
  have used (b : ↥(Lᶜ)) : pool.g b ∉ pool.R := by
    rw [pool.exactSet,mem_compl,not_not]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ b))
  have good (y : V) (hy : y ∈ old) : G.Adj y (pool.g p) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hb).2.2
  have total (y : V) (hy : y ∈ T) : G.Adj y (pool.g p) :=
    (mem_union.mp hy).elim (pool.toParent y) (good y)
  have noSlot (y : V) (edge : G.Adj (pool.g p) y) : y ∉ T := by
    intro hy
    have ne : pool.g p ≠ y := fun eq => tour.1 y (eq ▸ edge)
    exact (tour.2 _ _ ne).mp edge (total y hy)
  have dis : Disjoint pool.R old := by
    apply disjoint_left.mpr
    intro y hy ho
    obtain ⟨b,_,rfl⟩ := mem_image.mp ho
    exact used b hy
  have size : T.card=n-1+E.card := by
    rw [show T = pool.R ∪ old from rfl,card_union_of_disjoint dis,pool.size]
    rw [show old = E.image _ from rfl,card_image_of_injective _ pool.inj]
  have small := card_le_card sub
  rw [card_compl,pat,two] at small
  have cpos := card_pos.mpr (show C.Nonempty from ⟨_,uc⟩)
  apply restore two P p u siblings pool.g pool.inj v pool.q pool.root pool.vFree
    (fun eq => tour.1 pool.q (by simpa only [eq] using pool.vq)) pool.pv pool.pq C uc pc T
    (noSlot _ pool.pv) (noSlot _ pool.pq) _ cross total
  · apply embeds_induced_forest_of_ih ih tree (A:=C) (by omega) (by omega) tour (U:=T)
    · omega
    · change 2 * C.card-2 ≤ n-1+E.card at room
      omega
  · intro b nb h
    rcases mem_union.mp h with hr|ho
    · exact used _ hr
    · obtain ⟨a,ae,eq⟩ := mem_image.mp ho
      have ab := pool.inj eq
      exact nb (ab ▸ (mem_filter.mp ae).2.1)

omit [DecidableRel D.Adj] in
/-- A nonempty branch separated from p has an actual attachment to p: a
boundary dart exists by connectedness, and a removed sink can only meet p. -/
theorem attachment_vertex (tree : IsOrientedTree D) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l=p ∧ P.sink l=true)
    (C : Finset W) (sub : C ⊆ Lᶜ) (uc : u.val ∈ C) (pc : p.val ∉ C)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b=p) ∧ ¬ D.Adj b.val a.val) :
    ∃ a : ↥(Lᶜ), a.val ∈ C ∧ D.Adj a.val p.val := by
  classical
  obtain ⟨T,ht,orient⟩ := tree
  obtain ⟨walk⟩ := ht.connected.preconnected u.val p.val
  obtain ⟨⟨⟨a,b⟩,adj⟩,_,ac,bc⟩ := walk.exists_boundary_dart (C : Set W) uc pc
  change a ∈ C at ac
  change b ∉ C at bc
  have dir : D.Adj a b ∨ D.Adj b a := by
    by_cases ba : D.Adj b a
    · exact Or.inr ba
    · exact Or.inl ((orient.2 a b adj).mpr ba)
  have retained : b ∈ Lᶜ := by
    apply mem_compl.mpr
    intro bl
    let l : L := ⟨b,bl⟩
    rcases dir with ab|ba
    · have ap := ((P.arcs l a).1.mp ab).1.trans (congrArg Subtype.val (siblings l).1)
      exact pc (ap ▸ ac)
    · exact (sink_of_plan P l (siblings l).2).2 a ba
  let b' : ↥(Lᶜ) := ⟨b,retained⟩
  have rule := cross ⟨a,ac⟩ b' bc
  have ab := dir.resolve_right rule.2
  exact ⟨⟨a,sub ac⟩,ac,(rule.1 ab) ▸ ab⟩

theorem restore_half_plus_one_from_pool (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (tour : G.IsTournament)
    (two : L.card=2) (P : LeafPlan D L) (siblings : ∀ l, P.parent l=p ∧ P.sink l=true)
    (pool : RemotePool.Pool D L G n p u v) (C : Finset W) (sub : C ⊆ Lᶜ)
    (uc : u.val ∈ C) (pc : p.val ∉ C)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b=p) ∧ ¬ D.Adj b.val a.val)
    (room : C.card ≤ (n+2)/2) : Embeds D G := by
  obtain ⟨a,ac,ap⟩ := attachment_vertex tree P siblings C sub uc pc cross
  have ha : a ∈ reusable pool C := mem_filter.mpr ⟨mem_univ _,ac,pool.g.map_adj' ap⟩
  have one := card_pos.mpr (show (reusable pool C).Nonempty from ⟨_,ha⟩)
  exact restore_with_recycling hn ih pat tree tour two P siblings pool C sub uc pc cross (by omega)

theorem embeds_of_source_branch_half_plus_one (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (host : Fintype.card V=2*n-2)
    (tour : G.IsTournament) (two : L.card=2) (P : LeafPlan D L) (p : ↥(Lᶜ))
    (siblings : ∀ l, P.parent l=p ∧ P.sink l=true) (v : V) (four : #(out G.Adj univ v)=4)
    (width : ∀ x, G.Adj x v → #(out G.Adj (out G.Adj univ v) x) ≤ 3)
    (u : ↥(Lᶜ)) (t : W) (ut : D.Adj u.val t) (noIn : ∀ w, ¬ D.Adj w u.val)
    (only : ∀ w, D.Adj u.val w → w=t) (C : Finset W) (sub : C ⊆ Lᶜ)
    (uc : u.val ∈ C) (pc : p.val ∉ C)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b=p) ∧ ¬ D.Adj b.val a.val)
    (room : C.card ≤ (n+2)/2) : Embeds D G := by
  by_contra bad
  obtain ⟨pool⟩ := RemotePool.pool_of_source_leaf hn ih pat tree host tour two P p siblings v four
    width u t ut noIn only bad
  exact bad (restore_half_plus_one_from_pool hn ih pat tree tour two P siblings pool C sub uc pc cross room)

#print axioms restore_with_recycling
#print axioms attachment_vertex
#print axioms restore_half_plus_one_from_pool
#print axioms embeds_of_source_branch_half_plus_one
end SumnerLowDegree.RemoteBranch
