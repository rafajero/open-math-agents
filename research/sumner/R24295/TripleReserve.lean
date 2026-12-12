import Ordered
import ThreeLeafPin
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.HallCut
open Degrees ThreeLeafPin
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq V]
  {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
  {L : Finset W} {n : ℕ}

omit [DecidableRel D.Adj] in
/-- The three leaves can have arbitrary parents. Failure forces one common
pair of free successors for ALL their parents in every ordinary copy. -/
theorem triple_common_pair (tour : G.IsTournament) (v : V)
    (common : ∀ y : V, ∃ q, G.Adj v q ∧ G.Adj y q)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true) (three : L.card = 3)
    (f : Copy D L G) (inj : Function.Injective f)
    (ordinary : ∀ a, f a ≠ v ∧ ¬ G.Adj v (f a))
    (bad : ¬ Embeds D G) :
    ∃ q, G.Adj v q ∧ ∀ l, out G.Adj (coreImage (fun a => f a))ᶜ (f (plan.parent l)) = {v,q} := by
  classical
  let U := (coreImage (fun a => f a))ᶜ
  let N := fun l : L => out G.Adj U (f (plan.parent l))
  have pair (l : L) : ∃ q, G.Adj v q ∧ ({v,q} : Finset V) ⊆ N l := by
    let a := plan.parent l
    obtain ⟨q,vq,aq⟩ := common (f a)
    have vf : v ∈ U := by
      apply mem_compl.mpr
      intro used
      obtain ⟨b,_,e⟩ := mem_image.mp used
      exact (ordinary b).1 e
    have qf : q ∈ U := by
      apply mem_compl.mpr
      intro used
      obtain ⟨b,_,e⟩ := mem_image.mp used
      exact (ordinary b).2 (e ▸ vq)
    exact ⟨q,vq,insert_subset (mem_filter.mpr ⟨vf,(tour.2 _ _ (ordinary a).1).mpr (ordinary a).2⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨qf,aq⟩))⟩
  obtain ⟨P,_,deficit,_,_⟩ := exists_minimal_weighted_deficiency (id : L → L) N (by
    rintro ⟨g,gi,ok⟩
    apply bad (extends_core_matching plan f inj g gi _)
    intro l
    simpa [slots,label,sink,N,U] using ok l)
  have de : demands (id : L → L) P = P := by ext; simp [demands]
  rw [de] at deficit
  have pos : 0 < P.card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨q,vq,sub⟩ := pair a
  have two : ({v,q} : Finset V).card = 2 := card_pair (fun e => tour.1 q (e ▸ vq))
  have low := card_le_card (sub.trans (subset_biUnion_of_mem N ha))
  have size : (univ : Finset L).card = 3 := by simp [three]
  have le := card_le_univ P
  rw [← card_univ] at le
  have allP := eq_of_subset_of_card_le (subset_univ P) (by omega)
  have eq := eq_of_subset_of_card_le (sub.trans (subset_biUnion_of_mem N ha)) (by omega)
  refine ⟨q,vq,fun l => ?_⟩
  have nu : N l ⊆ {v,q} := eq ▸ subset_biUnion_of_mem N (show l ∈ P by simp [allP])
  obtain ⟨r,vr,sr⟩ := pair l
  have cr := card_le_card sr
  rw [card_pair (show v ≠ r from fun e => tour.1 r (e ▸ vr))] at cr
  exact eq_of_subset_of_card_le nu (two.le.trans cr)

/-- All images of the parents must lie in a single class beaten by the
omitted vertex x. The criterion also applies to two or three siblings. -/
theorem embeds_of_small_classes (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (v x : V) (degree : #(out G.Adj univ v) = 4) (xv : G.Adj x v)
    (common : ∀ y : V, ∃ q, G.Adj v q ∧ G.Adj y q)
    (plan : LeafPlan D L) (sink : ∀ l, plan.sink l = true) (three : L.card = 3)
    (small : ∀ q, G.Adj v q →
      #(univ.filter (fun y => G.Adj y v ∧ G.Adj x y ∧
        out G.Adj (out G.Adj univ v) y = {q})) < #(univ.image plan.parent)) :
    Embeds D G := by
  classical
  by_contra bad
  obtain ⟨f,inj,ord⟩ := copy_omitting_one hn ih pat tree host tour three v x degree.le
  obtain ⟨q,vq,pair⟩ := triple_common_pair tour v common plan sink three f inj
    (fun a => ⟨(ord a).1,(ord a).2.1⟩) bad
  let P := univ.image plan.parent
  have sub : P.image (fun a => f a) ⊆ univ.filter (fun y => G.Adj y v ∧ G.Adj x y ∧
      out G.Adj (out G.Adj univ v) y = {q}) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨l,_,rfl⟩ := mem_image.mp ha
    have free (t : V) (ht : t = x ∨ G.Adj v t) : t ∈ (coreImage (fun a => f a))ᶜ := by
      apply mem_compl.mpr
      intro h
      obtain ⟨b,_,rfl⟩ := mem_image.mp h
      exact ht.elim (ord b).2.2 (ord b).2.1
    have xv' : x ≠ v := fun e => tour.1 v (e ▸ xv)
    have xq : x ≠ q := fun e => (tour.2 _ _ xv').mp xv (e.symm ▸ vq)
    refine mem_filter.mpr ⟨mem_univ _,(tour.2 _ _ (ord _).1).mpr (ord _).2.1,?_,?_⟩
    · apply (tour.2 _ _ (ord _).2.2.symm).mpr
      intro ax
      have h := mem_filter.mpr ⟨free x (Or.inl rfl),ax⟩
      rw [show (coreImage (fun a => f a))ᶜ.filter (G.Adj (f (plan.parent l))) = {v,q}
          from pair l] at h
      simp [xv',xq] at h
    · ext t
      simp only [out,mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨vt,at'⟩
        have h : t ∈ out G.Adj (coreImage (fun a => f a))ᶜ (f (plan.parent l)) :=
          mem_filter.mpr ⟨free t (Or.inr vt),at'⟩
        rw [pair l,mem_insert,mem_singleton] at h
        exact h.resolve_left (fun e => tour.1 v (e ▸ vt))
      · rintro rfl
        have h : t ∈ out G.Adj (coreImage (fun a => f a))ᶜ (f (plan.parent l)) := by
          rw [pair l]; simp
        exact ⟨vq,(mem_filter.mp h).2⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ inj] at le
  exact (not_le_of_gt (small q vq)) le

#print axioms triple_common_pair
#print axioms embeds_of_small_classes
end SumnerLowDegree.HallCut
