import BQKey
namespace BurrP1.Batch.LocalMove.Replant
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {k m : ℕ}
def sixRel (i j : ℕ) : Prop :=
  (i=0 ∧ (j=1 ∨ j=2)) ∨ (i=1 ∧ (j=3 ∨ j=5)) ∨ (i=2 ∧ (j=1 ∨ j=3 ∨ j=5)) ∨
  (i=3 ∧ (j=0 ∨ j=4 ∨ j=5)) ∨ (i=4 ∧ (j=0 ∨ j=1 ∨ j=2 ∨ j=5)) ∨ (i=5 ∧ j=0)
def six : Digraph (Fin 6) := ⟨fun x y => sixRel x.val y.val⟩
set_option maxHeartbeats 1500000

theorem startSix : Start six Set.univ 0 1 2 3 ∧ Complete six Set.univ ∧
    (∀ x y, six.Adj x y → ¬six.Adj y x) ∧
    (∀ i : Fin 6, 3 ≤ i.val → six.Adj i 0) := by
  refine ⟨⟨by decide,trivial,trivial,trivial,trivial,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact ready six Set.univ (y:=1) (z:=2) trivial trivial (by decide) (.inl ⟨rfl,.inl rfl⟩)
      (.inl ⟨rfl,.inr rfl⟩)
  · apply ready six Set.univ (y:=3) (z:=5) trivial trivial (by decide) <;> simp [six,sixRel]
  · apply ready six Set.univ (y:=1) (z:=3) trivial trivial (by decide) <;> simp [six,sixRel]
  · apply ready six Set.univ (y:=0) (z:=4) trivial trivial (by decide) <;> simp [six,sixRel]
  · simp [six,sixRel]
  · simp [six,sixRel]
  · simp [six,sixRel]
  · simp [six,sixRel]
  · intro i _ j _ ne; rw [Ne,Fin.ext_iff] at ne; simp only [six,sixRel];omega
  · intro i j; simp only [six,sixRel];omega
  · intro i h;change sixRel i.val 0;unfold sixRel;omega

theorem noSix {a : Fin 6} (pos : a=0 ∨ a=1) : ¬ Fixed six Set.univ a := by
  have no (i : Fin 6) (r : Ready six Set.univ true 1 i) : i.val ≠ 5 := by
    intro e
    apply (not_le.mpr r)
    apply (Set.ncard_le_one (Set.toFinite _)).mpr
    intro x hx y hy
    have u : sixRel i.val x.val := hx.2
    have v : sixRel i.val y.val := hy.2
    unfold sixRel at u v
    apply Fin.ext;omega
  rintro ⟨b,c,d,z,old,_,_,_,_,_,az,ab,cb,cd,_,rb,rc,rd⟩
  have := no b rb
  have := no c rc
  have := no d rd
  have pos' : a.val=0 ∨ a.val=1 := by rcases pos with rfl|rfl <;> decide
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil, or_false,not_or,Fin.ext_iff] at old
  simp only [six,sixRel] at az ab cb cd
  omega
#print axioms startSix
#print axioms noSix
end BurrP1.Batch.LocalMove.Replant
