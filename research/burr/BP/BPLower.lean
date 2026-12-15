import BPLine
namespace BurrP1.Batch.LocalMove.Distance
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {k n : ℕ} {V : Type}

/-- A path in a closed subset of the host cannot outgrow it. -/
theorem tailInside (D : Digraph V) (S : Set V)
    (closed : ∀ x ∈ S, ∀ y, D.Adj x y → y ∈ S)
    (g : Fin k → V) (walk : ∀ i j,(line k).Adj i j → D.Adj (g i) (g j))
    (i : Fin k) (hi : g i ∈ S) :
    ∀ j : Fin k, i.val ≤ j.val → g j ∈ S := by
  rintro ⟨j,hj⟩ le
  change i.val≤j at le
  induction j, le using Nat.le_induction with
  | base => exact hi
  | succ j _ ih => exact closed _ (ih (by omega)) _ (walk _ _ rfl)

/-- No path of order k can use position i at the entrance to a closed
set contained in [i,k-1). -/
theorem tooShort {N : ℕ} (D : Digraph (Fin N)) (g : Fin k → Fin N)
    (inj : Function.Injective g) (_walk : ∀ i j,(line k).Adj i j → D.Adj (g i) (g j))
    (i : Fin k) (h : ∀ x : Fin k, i.val ≤ x.val → i.val ≤ (g x).val ∧ (g x).val < k-1) :
    False := by
  let u : Fin k → Fin (k-1) := fun j =>
    if a : i.val≤j.val then ⟨(g j).val,(h _ a).2⟩ else ⟨j.val,by omega⟩
  have ui : Function.Injective u := by
    intro x y e
    have v := congrArg Fin.val e
    simp only [u] at v
    split at v <;> split at v
    · exact inj (Fin.ext v)
    · rename_i a b;have := (h x a).1;simp at v;omega
    · rename_i a b;have := (h y b).1;simp at v;omega
    · exact Fin.ext v
  have := Fintype.card_le_of_injective u ui
  simp only [Fintype.card_fin] at this
  have := i.isLt
  omega

abbrev Room (n : ℕ) := Fin (2*n+6)
abbrev Idx (n : ℕ) := Fin (n+4)
/-- Free block, then a transitive n-set, then a directed triangle.
The old image is 0 through n+2. -/
def dom (n : ℕ) (x y : ℕ) : Prop :=
  (x<n+3 ∧ y<n+3 ∧ ((x<y ∧ ¬(x=n ∧ y=n+2)) ∨ (x=n+2 ∧ y=n))) ∨
  (n+3≤x ∧ y<x)
def arena (n : ℕ) : Digraph (Room n) := ⟨fun x y => dom n x.val y.val⟩
def old (i : Idx n) : Room n := ⟨i.val,by omega⟩
def core (n : ℕ) := seg (n+4) (n+3)
def parent (n : ℕ) : Idx n := ⟨n+2,by omega⟩
def last (n : ℕ) : Idx n := ⟨n+3,by omega⟩
def back (n : ℕ) : Idx n := ⟨n,by omega⟩

theorem tourn (n : ℕ) :
    (∀ x y, (arena n).Adj x y → ¬(arena n).Adj y x) ∧
    (∀ x y, x ≠ y → (arena n).Adj x y ∨ (arena n).Adj y x) := by
  constructor
  · intro x y;change dom n x.val y.val → ¬dom n y.val x.val;unfold dom;omega
  intro x y h
  change dom n x.val y.val ∨ dom n y.val x.val
  have : x.val ≠ y.val := fun e => h (Fin.ext e)
  unfold dom;omega

theorem sharpChi (n : ℕ) :
    (fromRel (arena n).Adj).chromaticNumber = ((2*(n+4)-2 : ℕ) : ℕ∞) := by
  have e : fromRel (arena n).Adj = ⊤ := by
    apply SimpleGraph.ext;funext x y;apply propext
    rw [fromRel_adj]
    exact ⟨fun h => h.1,fun h => ⟨h,(tourn n).2 x y h⟩⟩
  rw [e,chromaticNumber_top]
  simp only [Room,Fintype.card_fin,show 2*(n+4)-2=2*n+6 by omega]

theorem mustMove (g : Idx n → Room n)
    (inj : Function.Injective g)
    (walk : ∀ i j,(line (n+4)).Adj i j → (arena n).Adj (g i) (g j)) :
    ∀ i : Idx n, i.val≤n → g i ≠ old i := by
  intro i li fixed
  let S : Set (Room n) := {x | i.val≤x.val ∧ x.val<n+3}
  have closed : ∀ x ∈ S, ∀ y, (arena n).Adj x y → y ∈ S := by
    intro x hx y a
    change i.val≤x.val ∧ x.val<n+3 at hx
    change dom n x.val y.val at a
    change i.val≤y.val ∧ y.val<n+3
    unfold dom at a;omega
  have hi : g i ∈ S := by rw [fixed];exact ⟨le_rfl,by change i.val<n+3;omega⟩
  exact tooShort (arena n) g inj walk i (tailInside (arena n) S closed g walk i hi)

#print axioms tailInside
#print axioms tooShort
#print axioms tourn
#print axioms sharpChi
#print axioms mustMove
end BurrP1.Batch.LocalMove.Distance
