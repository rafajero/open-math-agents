import BPAvoid
namespace BurrP1.Batch.LocalMove.Distance
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {k n : ℕ} {V : Type}

theorem finishPath (D : Digraph V) (f : Idx n → V)
    (st : State D (line (n+4)) Set.univ true 0 (core n) (core n) f)
    (y : V) (fresh : y ∉ f '' core n) (e : D.Adj (f (parent n)) y) :
    ∃ g, full D g ∧ ∀ i ∈ core n, g i=f i := by
  let g (i : Idx n) := if i ∈ core n then f i else y
  have hold (i) (h : i ∈ core n) : g i=f i := if_pos h
  refine ⟨g,⟨?_,?_⟩,hold⟩
  · intro i j eq
    unfold g at eq
    split_ifs at eq with hi hj hj
    · exact st.1 hi hj eq
    · exact (fresh ⟨i,hi,eq⟩).elim
    · exact (fresh ⟨j,hj,eq.symm⟩).elim
    · change ¬ i.val<n+3 at hi
      change ¬ j.val<n+3 at hj
      apply Fin.ext;omega
  intro i j a
  change i.val+1=j.val at a
  have hi : i ∈ core n := show i.val<n+3 by omega
  rw [hold i hi]
  by_cases hj : j ∈ core n
  · rw [hold j hj];exact st.2.2.1 _ hi _ hj a
  rw [show g j=y from if_neg hj]
  change ¬ j.val<n+3 at hj
  rw [show i=parent n from Fin.ext (show i.val=n+2 by omega)]
  exact e

theorem trapped (i : Idx n) (h : i ∈ core n) (x : Island n)
    (a : (attach n).Adj (prior i) x) : x ∈ prior '' core n := by
  change i.val<n+3 at h
  rw [prior,dif_pos h] at a
  rcases x with j|j
  · refine ⟨⟨j.val,by omega⟩,j.isLt,?_⟩
    rw [prior,dif_pos j.isLt]
  exact False.elim a

theorem noEscape (hn : 0<n) : ¬ Escape (attach n) (line (n+4)) := by
  intro h
  have hp : parent n ∈ core n := show n+2<n+3 by omega
  have hb : back n ∈ core n := show n<n+3 by omega
  have hl : last n ∉ core n := show ¬ n+3<n+3 by omega
  have ne : core n ≠ Set.univ := fun e => hl (e.symm ▸ Set.mem_univ _)
  have miss : ¬ (fromRel (line (n+4)).Adj).Adj (parent n) (back n) := by
    intro e
    have : n+2+1=n ∨ n+1=n+2 := ((fromRel_adj _ _ _).mp e).2
    omega
  have a : (attach n).Adj (prior (parent n)) (prior (back n)) := by
    rw [prior,dif_pos (show (parent n).val<n+3 from hp),prior,dif_pos (show (back n).val<n+3 from hb)]
    change dom n (n+2) n;unfold dom;omega
  obtain ⟨f,st,ep,fresh⟩ := h Set.univ true 0 (core n) (core n) prior (Set.Subset.refl _)
    ne (connected (by omega) (by omega)) (priorState n) (parent n) hp (last n) hl rfl
    (fun y hy => trapped _ hp _ hy.2) (back n) hb miss a
  obtain ⟨g,ok,fix⟩ := finishPath (attach n) f st _ fresh (by rw [ep];exact a)
  obtain ⟨v,hv⟩ := avoid hn g ok (parent n)
  rw [fix _ hp,ep,prior,dif_pos (show (parent n).val<n+3 from hp)] at hv
  contradiction

theorem noMove (hn : 0<n) : ¬ CanMove (arena n) (line (n+4)) := by
  intro h
  apply frozen hn
  intro A b m B C f sub ne con st p hp z hz a sat w hw miss e
  exact .inl (h A b m B C f sub ne con st p hp z hz a sat w hw miss e)

theorem exactConnected (hn : 0<n) :
    (∀ x y,(attach n).Adj x y → ¬(attach n).Adj y x) ∧
    (fromRel (attach n).Adj).Connected ∧
    (fromRel (attach n).Adj).chromaticNumber = ((2*(n+4)-2 : ℕ) : ℕ∞) ∧
    State (attach n) (line (n+4)) Set.univ true 0 (core n) (core n) prior ∧
    (∃ g : Idx n → Island n, full (attach n) g) ∧
    (∀ g, full (attach n) g → changes prior g=n+3) ∧
    ¬ Escape (attach n) (line (n+4)) :=
  ⟨oriented n,linked n,attachedChi n,priorState n,outside n,allChanged hn,noEscape hn⟩

#print axioms finishPath
#print axioms trapped
#print axioms noEscape
#print axioms noMove
#print axioms exactConnected
end BurrP1.Batch.LocalMove.Distance
