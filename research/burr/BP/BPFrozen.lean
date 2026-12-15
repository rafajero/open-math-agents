import BPLower
namespace BurrP1.Batch.LocalMove.Distance
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {k n : ℕ} {V : Type}

theorem occupied (x : Room n) : x ∈ old '' core n ↔ x.val<n+3 := by
  constructor
  · rintro ⟨i,h,rfl⟩;exact h
  intro h
  exact ⟨⟨x.val,by omega⟩,h,rfl⟩

theorem oldClosed (x y : Room n) (hx : x ∈ old '' core n) (a : (arena n).Adj x y) :
    y ∈ old '' core n := by
  rw [occupied] at hx ⊢
  change dom n x.val y.val at a
  unfold dom at a;omega

theorem stock (n : ℕ) :
    State (arena n) (line (n+4)) Set.univ true 0 (core n) (core n) old := by
  refine ⟨fun i _ j _ e => Fin.ext (congrArg (fun v : Room n => v.val) e),fun _ _ => trivial,?_,?_⟩
  · intro i hi j hj a
    change i.val+1=j.val at a
    change i.val<n+3 at hi
    change j.val<n+3 at hj
    change dom n i.val j.val
    unfold dom;omega
  intro x hx
  change x.val<n+3 at hx
  unfold Ready;apply (Set.ncard_pos (Set.toFinite _)).mpr
  by_cases e : x.val=n+2
  · refine ⟨old (back n),trivial,?_⟩
    change dom n x.val n;unfold dom;omega
  refine ⟨⟨x.val+1,by omega⟩,trivial,?_⟩
  change dom n x.val (x.val+1);unfold dom;omega

theorem blocked (n : ℕ) :
    {y | y ∈ (Set.univ : Set (Room n)) ∧ arc (arena n) true (old (parent n)) y} ⊆
      old '' core n := by
  intro y hy
  exact oldClosed _ _ ⟨_,show n+2<n+3 by omega,rfl⟩ hy.2

theorem frozen (hn : 0<n) : ¬ Flexible.Repair (arena n) (line (n+4)) := by
  intro repair
  have hp : parent n ∈ core n := show n+2<n+3 by omega
  have hb : back n ∈ core n := show n<n+3 by omega
  have hl : last n ∉ core n := show ¬ n+3<n+3 by omega
  have ne : core n ≠ Set.univ := fun h => hl (h.symm ▸ Set.mem_univ _)
  have miss : ¬ (fromRel (line (n+4)).Adj).Adj (parent n) (back n) := by
    intro h
    have : n+2+1=n ∨ n+1=n+2 := ((fromRel_adj _ _ _).mp h).2
    omega
  have a : arc (arena n) true (old (parent n)) (old (back n)) := by
    change dom n (n+2) n;unfold dom;omega
  rcases repair Set.univ true 0 (core n) (core n) old (Set.Subset.refl _)
    ne (connected (by omega) (by omega)) (stock n) (parent n) hp (last n) hl rfl
    (blocked n) (back n) hb miss a with
    ⟨y,_,fresh,links,_⟩ | ⟨y,_,fresh,links,_⟩ | ⟨X,t,ex,size,roles,few⟩
  · let i : Idx n := ⟨n-1,by omega⟩
    have hi : i ∈ core n := show n-1<n+3 by omega
    have e : (line (n+4)).Adj i (back n) := show n-1+1=n by omega
    exact fresh (oldClosed _ _ ⟨i,hi,rfl⟩ ((links i hi).2 e))
  · let i : Idx n := ⟨n+1,by omega⟩
    have hi : i ∈ core n := show n+1<n+3 by omega
    exact fresh (oldClosed _ _ ⟨i,hi,rfl⟩ ((links i hi).2 rfl))
  obtain ⟨g,_,eq,y,_,e,fresh⟩ :=
    orbit (arena n) (line (n+4)) (tourn n).1 (parent n) X ex size roles hp few
  rw [eq] at fresh
  exact fresh (oldClosed _ _ (eq ▸ show g (parent n) ∈ g '' core n from ⟨_,hp,rfl⟩) e)

theorem inBudget (n : ℕ) :
    Plan (line (n+4)) (core n) (n+3) ∧
    Group (line (n+4)) true (core n) Set.univ 0 ∧
    Plan (line (n+4)) Set.univ (n+4) ∧ n+4 ≤ 2*(n+4)-2 := by
  have all : seg (n+4) (n+4) = Set.univ := Set.eq_univ_of_forall (fun x => x.isLt)
  have start : Plan (line (n+4)) (core n) (n+3) := plan (by omega) (by omega)
  have step : Group (line (n+4)) true (core n) Set.univ 0 := by
    rw [← all];exact stepGroup (by omega) (by omega)
  exact ⟨start,step,Plan.step start (connected (by omega) (by omega)) (Set.subset_univ _) step,
    by omega⟩

#print axioms occupied
#print axioms oldClosed
#print axioms stock
#print axioms blocked
#print axioms frozen
#print axioms inBudget
end BurrP1.Batch.LocalMove.Distance
