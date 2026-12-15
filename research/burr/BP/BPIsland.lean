import BPExact
namespace BurrP1.Batch.LocalMove.Distance
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {k n : ℕ} {V : Type}

abbrev Island (n : ℕ) := Fin (n+3) ⊕ Room n
def attach (n : ℕ) : Digraph (Island n) :=
  ⟨fun x y => match x,y with
   | .inl i, .inl j => dom n i.val j.val
   | .inl _, .inr _ => False
   | .inr u, .inl j => u.val=0 ∧ j.val=n+2
   | .inr u, .inr v => u.val<v.val⟩
def prior (i : Idx n) : Island n :=
  if h : i.val<n+3 then .inl ⟨i.val,h⟩ else .inr 0

theorem oriented (n : ℕ) : ∀ x y, (attach n).Adj x y → ¬(attach n).Adj y x := by
  rintro (x|x) (y|y)
  · change dom n x.val y.val → ¬ dom n y.val x.val;unfold dom;omega
  · exact fun a => a.elim
  · exact fun _ a => a
  · exact fun h => Nat.not_lt_of_ge (Nat.le_of_lt h)

theorem linked (n : ℕ) : (fromRel (attach n).Adj).Connected := by
  let root : Island n := .inr 0
  let lastOld : Island n := .inl ⟨n+2,by omega⟩
  have toLast : (fromRel (attach n).Adj).Adj root lastOld :=
    (fromRel_adj _ _ _).mpr ⟨by simp [root,lastOld],.inl ⟨rfl,rfl⟩⟩
  have reach (i : Island n) : (fromRel (attach n).Adj).Reachable root i := by
    rcases i with j|j
    · by_cases h : j.val=n+2
      · rw [show Sum.inl j=lastOld from congrArg Sum.inl (Fin.ext h)]
        exact toLast.reachable
      apply toLast.reachable.trans
      apply Adj.reachable
      apply (fromRel_adj _ _ _).mpr
      refine ⟨?_,?_⟩
      · intro e;exact h (congrArg Fin.val (Sum.inl.inj e.symm))
      change dom n (n+2) j.val ∨ dom n j.val (n+2)
      unfold dom;omega
    by_cases h : j.val=0
    · rw [show Sum.inr j=root from congrArg Sum.inr (Fin.ext h)]
    apply Adj.reachable
    apply (fromRel_adj _ _ _).mpr
    exact ⟨fun e => h (congrArg Fin.val (Sum.inr.inj e.symm)),.inl (show 0<j.val by omega)⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

theorem attachedChi (n : ℕ) :
    (fromRel (attach n).Adj).chromaticNumber = ((2*(n+4)-2 : ℕ) : ℕ∞) := by
  let G := fromRel (attach n).Adj
  let color : Island n → Room n := Sum.elim (fun i => ⟨i.val,by omega⟩) id
  have up : G →g (⊤ : SimpleGraph (Room n)) := by
    refine ⟨color,?_⟩
    rintro (x|x) (y|y) e
    · intro eq
      have v : x.val=y.val := congrArg (fun a : Room n => a.val) eq
      exact ((fromRel_adj _ _ _).mp e).1 (congrArg Sum.inl (Fin.ext v))
    · intro eq
      have v : x.val=y.val := congrArg (fun a : Room n => a.val) eq
      have : False ∨ (y.val=0 ∧ x.val=n+2) := ((fromRel_adj _ _ _).mp e).2
      obtain ⟨a,b⟩ := this.resolve_left id;omega
    · intro eq
      have v : x.val=y.val := congrArg (fun a : Room n => a.val) eq
      have : (x.val=0 ∧ y.val=n+2) ∨ False := ((fromRel_adj _ _ _).mp e).2
      obtain ⟨a,b⟩ := this.resolve_right id;omega
    · exact fun h => ((fromRel_adj _ _ _).mp e).1 (congrArg Sum.inr h)
  have down : (⊤ : SimpleGraph (Room n)) →g G := by
    refine ⟨Sum.inr,?_⟩
    intro x y e
    rw [top_adj,ne_eq,Fin.ext_iff] at e
    exact (fromRel_adj _ _ _).mpr ⟨fun h => e (congrArg Fin.val (Sum.inr.inj h)),
      show x.val<y.val ∨ y.val<x.val by omega⟩
  have eq := le_antisymm (chromaticNumber_mono_of_hom up) (chromaticNumber_mono_of_hom down)
  rw [chromaticNumber_top] at eq
  simpa only [Room,G,Fintype.card_fin,show 2*(n+4)-2=2*n+6 by omega] using eq

theorem priorState (n : ℕ) :
    State (attach n) (line (n+4)) Set.univ true 0 (core n) (core n) prior := by
  refine ⟨?_,fun _ _ => trivial,?_,?_⟩
  · intro i hi j hj e
    change i.val<n+3 at hi
    change j.val<n+3 at hj
    simp only [prior,dif_pos hi,dif_pos hj,Sum.inl.injEq,Fin.ext_iff] at e
    exact Fin.ext e
  · intro i hi j hj a
    change i.val<n+3 at hi
    change j.val<n+3 at hj
    simp only [prior,dif_pos hi,dif_pos hj,attach]
    exact (stock n).2.2.1 _ hi _ hj a
  intro i hi
  change i.val<n+3 at hi
  unfold Ready
  apply (Set.ncard_pos (Set.toFinite _)).mpr
  by_cases h : i.val=n+2
  · refine ⟨.inl ⟨n,by omega⟩,trivial,?_⟩
    simp only [arc,if_true,prior,dif_pos hi];change dom n i.val n;unfold dom;omega
  refine ⟨.inl ⟨i.val+1,by omega⟩,trivial,?_⟩
  simp only [arc,if_true,prior,dif_pos hi,attach,dom];omega

#print axioms oriented
#print axioms linked
#print axioms attachedChi
#print axioms priorState
end BurrP1.Batch.LocalMove.Distance
