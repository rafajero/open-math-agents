import BranchRelocation
import RigidRoot
import RemotePool
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.RemoteBranch
open Degrees HallCut
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

omit [Fintype V] [DecidableRel D.Adj] [DecidableRel G.Adj] in
/-- Glue any independently realized branch of the pruned tree into a fresh
reservoir, keeping the complementary image fixed. -/
theorem relocate (g : ThreeLeafPin.Copy D L G) (gi : Function.Injective g)
    (C : Finset W) (R : Finset V) (p : ↥(Lᶜ))
    (fresh : ∀ b : ↥(Lᶜ), b.val ∉ C → g b ∉ R)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b=p) ∧ ¬ D.Adj b.val a.val)
    (toParent : ∀ z ∈ R, G.Adj z (g p))
    (localCopy : Embeds (RigidRoot.onSet D C) (RigidRoot.onSet G R)) :
    ∃ f : ThreeLeafPin.Copy D L G, Function.Injective f ∧
      (∀ a, a.val ∉ C → f a = g a) ∧ (∀ a, a.val ∈ C → f a ∈ R) := by
  classical
  obtain ⟨h,hi⟩ := localCopy
  let f (a : ↥(Lᶜ)) : V := if ha : a.val ∈ C then (h ⟨_,ha⟩).val else g a
  have sep (a : C) (b : ↥(Lᶜ)) (nb : b.val ∉ C) : (h a).val ≠ g b := fun e =>
    fresh b nb (e ▸ (h a).property)
  refine ⟨⟨f,?_⟩,?_,fun a ha => by change f a = _;simp [f,ha],fun a ha => ?_⟩
  · intro a b edge
    by_cases ha : a.val ∈ C <;> by_cases hb : b.val ∈ C
    · simpa [f,ha,hb] using h.map_adj' (u:=⟨_,ha⟩) (v:=⟨_,hb⟩) edge
    · have bp := (cross ⟨_,ha⟩ b hb).1 edge
      simp only [f,dif_pos ha,dif_neg hb]
      exact bp.symm ▸ toParent _ (h ⟨_,ha⟩).property
    · exact ((cross ⟨_,hb⟩ a ha).2 edge).elim
    · simpa [f,ha,hb] using g.map_adj' (u:=a) (v:=b) edge
  · intro a b eq
    change f a = f b at eq
    by_cases ha : a.val ∈ C <;> by_cases hb : b.val ∈ C <;> simp [f,ha,hb] at eq
    · exact Subtype.ext (congrArg (fun z : C => z.val) (hi eq))
    · exact (sep ⟨_,ha⟩ b hb eq).elim
    · exact (sep ⟨_,hb⟩ a ha eq.symm).elim
    · exact gi eq
  · change f a ∈ _
    simp [f,ha]

/-- Moving the piece containing u releases its old position q. The siblings
then occupy the pivot and q, with no constraint on the distance from u to p. -/
theorem restore (two : L.card=2) (P : LeafPlan D L) (p u : ↥(Lᶜ))
    (siblings : ∀ l, P.parent l=p ∧ P.sink l=true)
    (g : ThreeLeafPin.Copy D L G) (gi : Function.Injective g) (v q : V)
    (root : g u=q) (vFree : ∀ a, g a ≠ v) (vq : v ≠ q)
    (pv : G.Adj (g p) v) (pq : G.Adj (g p) q)
    (C : Finset W) (uc : u.val ∈ C) (pc : p.val ∉ C)
    (R : Finset V) (nrV : v ∉ R) (nrQ : q ∉ R)
    (fresh : ∀ b : ↥(Lᶜ), b.val ∉ C → g b ∉ R)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b=p) ∧ ¬ D.Adj b.val a.val)
    (toParent : ∀ z ∈ R, G.Adj z (g p))
    (localCopy : Embeds (RigidRoot.onSet D C) (RigidRoot.onSet G R)) : Embeds D G := by
  classical
  obtain ⟨f,fi,same,moved⟩ := relocate g gi C R p fresh cross toParent localCopy
  have free (x : V) (outside : x ∉ R) (spare : ∀ b : ↥(Lᶜ), b.val ∉ C → g b ≠ x) :
      x ∉ coreImage (fun a => f a) := by
    rintro hx
    obtain ⟨b,_,eq⟩ := mem_image.mp hx
    by_cases bc : b.val ∈ C
    · exact outside (eq ▸ moved b bc)
    · exact spare b bc ((same b bc).symm.trans eq)
  have vf := free v nrV (fun a _ => vFree a)
  have qf := free q nrQ (fun a ac e => ac ((gi (e.trans root.symm)).symm ▸ uc))
  have inSlots (x : V) (xf : x ∉ coreImage (fun a => f a)) (px : G.Adj (g p) x) :
      x ∈ out G.Adj (coreImage (fun a => f a))ᶜ (f p) :=
    mem_filter.mpr ⟨mem_compl.mpr xf,(same p pc).symm ▸ px⟩
  have slots : ({v,q} : Finset V) ⊆ out G.Adj (coreImage (fun a => f a))ᶜ (f p) :=
    insert_subset (inSlots v vf pv) (singleton_subset_iff.mpr (inSlots q qf pq))
  by_contra bad
  have cap := ThreeLeafPin.few_free P p siblings f fi bad
  have enough := card_le_card slots
  rw [card_pair vq] at enough
  omega

/-- The pool forced by a nonembedding retains the old parent and two
different free slots once the entire branch is relocated. -/
theorem restore_from_pool {n : ℕ} {p u : ↥(Lᶜ)} {v : V} (tour : G.IsTournament)
    (two : L.card=2) (P : LeafPlan D L) (siblings : ∀ l, P.parent l=p ∧ P.sink l=true)
    (pool : RemotePool.Pool D L G n p u v) (C : Finset W) (uc : u.val ∈ C) (pc : p.val ∉ C)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b=p) ∧ ¬ D.Adj b.val a.val)
    (localCopy : Embeds (RigidRoot.onSet D C) (RigidRoot.onSet G pool.R)) : Embeds D G := by
  classical
  have fresh (b : ↥(Lᶜ)) : pool.g b ∉ pool.R := by
    rw [pool.exactSet,mem_compl,not_not]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ b))
  have nrV : v ∉ pool.R := by rw [pool.exactSet,mem_compl,not_not];exact mem_insert_self _ _
  have nrQ : pool.q ∉ pool.R := pool.root ▸ fresh u
  exact restore two P p u siblings pool.g pool.inj v pool.q pool.root pool.vFree
    (fun eq => tour.1 pool.q (by simpa only [eq] using pool.vq)) pool.pv pool.pq C uc pc pool.R nrV nrQ
    (fun b _ => fresh b) cross pool.toParent localCopy

/-- Any branch with at most the induction capacity fits into the pool. -/
theorem restore_small_from_pool {n : ℕ} {p u : ↥(Lᶜ)} {v : V} (hn : 5 ≤ n)
    (ih : Induction.SmallerSumner n) (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (tour : G.IsTournament) (two : L.card=2) (P : LeafPlan D L)
    (siblings : ∀ l, P.parent l=p ∧ P.sink l=true)
    (pool : RemotePool.Pool D L G n p u v) (C : Finset W) (sub : C ⊆ Lᶜ)
    (uc : u.val ∈ C) (pc : p.val ∉ C)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b=p) ∧ ¬ D.Adj b.val a.val)
    (room : 2*C.card-2 ≤ n-1) : Embeds D G := by
  apply restore_from_pool tour two P siblings pool C uc pc cross
  have cpos := card_pos.mpr (show C.Nonempty from ⟨_,uc⟩)
  have small := card_le_card sub
  rw [card_compl,pat,two] at small
  have size := pool.size
  exact embeds_induced_forest_of_ih ih tree (A:=C) (by omega) (by omega)
    tour (U:=pool.R) (by omega) (by omega)

/-- A distant source leaf suffices whenever its piece is unavoidable on n-1
positions. Shape and distance do not enter the attachment condition. -/
theorem embeds_of_inevitable_source_branch {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (host : Fintype.card V=2*n-2)
    (tour : G.IsTournament) (two : L.card=2) (P : LeafPlan D L) (p : ↥(Lᶜ))
    (siblings : ∀ l, P.parent l=p ∧ P.sink l=true) (v : V) (four : #(out G.Adj univ v)=4)
    (width : ∀ x, G.Adj x v → #(out G.Adj (out G.Adj univ v) x) ≤ 3)
    (u : ↥(Lᶜ)) (t : W) (ut : D.Adj u.val t) (noIn : ∀ w, ¬ D.Adj w u.val)
    (only : ∀ w, D.Adj u.val w → w=t) (C : Finset W) (uc : u.val ∈ C) (pc : p.val ∉ C)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b=p) ∧ ¬ D.Adj b.val a.val)
    (fits : ∀ R : Finset V, R.card=n-1 → Embeds (RigidRoot.onSet D C) (RigidRoot.onSet G R)) :
    Embeds D G := by
  by_contra bad
  obtain ⟨pool⟩ := RemotePool.pool_of_source_leaf hn ih pat tree host tour two P p siblings v four
    width u t ut noIn only bad
  exact bad (restore_from_pool tour two P siblings pool C uc pc cross (fits _ pool.size))

/-- In the degree-four branch of color width at most three, arbitrary oriented
pieces up to the half-size threshold are covered, with a source leaf at any distance. -/
theorem embeds_of_small_source_branch {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (host : Fintype.card V=2*n-2)
    (tour : G.IsTournament) (two : L.card=2) (P : LeafPlan D L) (p : ↥(Lᶜ))
    (siblings : ∀ l, P.parent l=p ∧ P.sink l=true) (v : V) (four : #(out G.Adj univ v)=4)
    (width : ∀ x, G.Adj x v → #(out G.Adj (out G.Adj univ v) x) ≤ 3)
    (u : ↥(Lᶜ)) (t : W) (ut : D.Adj u.val t) (noIn : ∀ w, ¬ D.Adj w u.val)
    (only : ∀ w, D.Adj u.val w → w=t) (C : Finset W) (sub : C ⊆ Lᶜ)
    (uc : u.val ∈ C) (pc : p.val ∉ C)
    (cross : ∀ a : C, ∀ b : ↥(Lᶜ), b.val ∉ C →
      (D.Adj a.val b.val → b=p) ∧ ¬ D.Adj b.val a.val)
    (room : 2*C.card-2 ≤ n-1) : Embeds D G := by
  by_contra bad
  obtain ⟨pool⟩ := RemotePool.pool_of_source_leaf hn ih pat tree host tour two P p siblings v four
    width u t ut noIn only bad
  exact bad (restore_small_from_pool hn ih pat tree tour two P siblings pool C sub uc pc cross room)

#print axioms relocate
#print axioms restore
#print axioms restore_from_pool
#print axioms restore_small_from_pool
#print axioms embeds_of_inevitable_source_branch
#print axioms embeds_of_small_source_branch
end SumnerLowDegree.RemoteBranch
