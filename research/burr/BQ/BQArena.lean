import BQPath
namespace BurrP1.Batch.LocalMove.Replant
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {k m : ℕ}
variable {n : ℕ}
set_option maxHeartbeats 900000
def beats (x y : ℕ) :=
  (x=0 ∧ (y=1 ∨ y=2)) ∨ (x=1 ∧ 4≤y) ∨ (x=2 ∧ (y=1 ∨ 3≤y)) ∨
  (x=3 ∧ (y=0 ∨ y=1)) ∨ (4≤x ∧ (y=0 ∨ (3≤y ∧ y<x)))
def arena (n : ℕ) : Digraph (Room n) := ⟨fun x y => beats x.val y.val⟩
def old (i : Node n) : Room n := ⟨i.val,by omega⟩
def nxt (n i : ℕ) := if i=0 then 1 else if i=1 then n+4 else if i=n+4 then n+5 else i
def alt (i : Node n) : Room n := ⟨nxt n i.val,by unfold nxt;split_ifs <;> omega⟩
def Full (g : Node n → Room n) :=
  Function.Injective g ∧ ∀ i j,(path n).Adj i j → (arena n).Adj (g i) (g j)
def one (n : ℕ) : Node n := ⟨1,by omega⟩
def two (n : ℕ) : Node n := ⟨2,by omega⟩
def three (n : ℕ) : Node n := ⟨3,by omega⟩

theorem tournament (n : ℕ) :
    (∀ x y, (arena n).Adj x y → ¬(arena n).Adj y x) ∧ Complete (arena n) Set.univ := by
  constructor
  · intro x y;change beats x.val y.val → ¬beats y.val x.val;unfold beats;omega
  intro x _ y _ ne
  rw [Ne,Fin.ext_iff] at ne
  change beats x.val y.val ∨ beats y.val x.val;unfold beats;omega

theorem chromatic (n : ℕ) :
    (fromRel (arena n).Adj).chromaticNumber = ((2*(n+5)-2 : ℕ) : ℕ∞) := by
  have e : fromRel (arena n).Adj = ⊤ := by
    apply SimpleGraph.ext;funext x y;apply propext
    rw [fromRel_adj]
    exact ⟨fun h => h.1,fun h => ⟨h,(tournament n).2 x trivial y trivial h⟩⟩
  rw [e,chromaticNumber_top]
  simp only [Room,Fintype.card_fin,show 2*(n+5)-2=2*n+8 by omega]

theorem quota (i : Room n) : Ready (arena n) Set.univ true 1 i := by
  have aux (a b : ℕ) (ha : a≤5) (hb : b≤5) (ne : a≠b)
      (e : beats i.val a ∧ beats i.val b) : Ready (arena n) Set.univ true 1 i :=
    ready _ Set.univ (y:=⟨a,by omega⟩) (z:=⟨b,by omega⟩) trivial trivial
      (fun h => ne (congrArg Fin.val h)) e.1 e.2
  by_cases a : i.val=0
  · apply aux 1 2 (by decide) (by decide) (by decide);unfold beats;omega
  by_cases b : i.val=1
  · apply aux 4 5 (by decide) (by decide) (by decide);unfold beats;omega
  by_cases c : i.val=2
  · apply aux 1 3 (by decide) (by decide) (by decide);unfold beats;omega
  by_cases d : i.val=3
  · apply aux 0 1 (by decide) (by decide) (by decide);unfold beats;omega
  apply aux 0 3 (by decide) (by decide) (by decide);unfold beats;omega

theorem initial (n : ℕ) :
    State (arena n) (path n) Set.univ true 1 (core n) (core n) old := by
  refine ⟨fun _ _ _ _ e => Fin.ext (congrArg (fun t : Room n => t.val) e),fun _ _ => trivial,?_,fun _ _ => quota _⟩
  intro i _ j hj a
  change j.val<n+4 at hj
  change twig n i.val j.val at a
  change beats i.val j.val
  unfold twig at a;unfold beats;omega

theorem blocked (n : ℕ) :
    {y | y ∈ Set.univ ∧ arc (arena n) true (old (root n)) y} ⊆ old '' core n ∧
    ¬(fromRel (path n).Adj).Adj (root n) (two n) ∧
    arc (arena n) true (old (root n)) (old (two n)) := by
  refine ⟨?_,?_,show beats 0 2 by unfold beats;omega⟩
  · intro y hy
    have h : beats 0 y.val := hy.2
    unfold beats at h
    exact ⟨⟨y.val,by omega⟩,show y.val<n+4 by omega,rfl⟩
  intro a
  have h : twig n 0 2 ∨ twig n 2 0 := ((fromRel_adj _ _ _).mp a).2
  unfold twig at h;omega

theorem alternate (n : ℕ) :
    Full (alt (n:=n)) ∧ ∀ i ∈ core n, alt i ≠ old i ↔ i=root n ∨ i=one n := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j h
    have h' : nxt n i.val=nxt n j.val := congrArg Fin.val h
    apply Fin.ext;unfold nxt at h';split_ifs at h' <;> omega
  · intro i j a
    change twig n i.val j.val at a
    change beats (nxt n i.val) (nxt n j.val)
    unfold twig at a;unfold nxt beats;split_ifs <;> omega
  intro i hi
  change i.val<n+4 at hi
  simp only [Ne,Fin.ext_iff,alt,old,root,one,nxt];split_ifs <;> omega
#print axioms tournament
#print axioms chromatic
#print axioms quota
#print axioms initial
#print axioms blocked
#print axioms alternate
end BurrP1.Batch.LocalMove.Replant
