import BPLine
import BQKey
namespace BurrP1.Batch.LocalMove.Replant
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {k m : ℕ}
variable {n : ℕ}
abbrev Node (n : ℕ) := Fin (n+5)
abbrev Room (n : ℕ) := Fin (2*n+8)
def root (n : ℕ) : Node n := ⟨0,by omega⟩
def pend (n : ℕ) : Node n := ⟨n+4,by omega⟩
def core (n : ℕ) := Distance.seg (n+5) (n+4)
def limb (n : ℕ) := {i : Node n | 1≤ i.val ∧ i.val<n+4}
def twig (n i j : ℕ) :=
  (i=0 ∧ (j=1 ∨ j=n+4)) ∨ (i=2 ∧ (j=1 ∨ j=3)) ∨ (4≤ i ∧ i<n+4 ∧ j+1=i)
def path (n : ℕ) : Digraph (Node n) := ⟨fun i j => twig n i.val j.val⟩
def prev (n i : ℕ) := if i=n+4 then 0 else i-1

theorem interval (S : Set (Node n)) (b : ℕ) (base : b≤1)
    (mem : ∀ i : Node n,b≤ i.val → i.val<n+4 → i∈S)
    (low : ∀ i ∈ S,b≤ i.val) (top : pend n ∈ S → b=0) :
    ((fromRel (path n).Adj).induce S).Connected := by
  let G := (fromRel (path n).Adj).induce S
  let o : ↥S := ⟨⟨b,by omega⟩,mem _ le_rfl (show b<n+4 by omega)⟩
  have reach (i : ↥S) : G.Reachable o i := by
    obtain ⟨⟨i,hi⟩,m⟩ := i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have h : b ≤ i := low _ m
      by_cases eq : i=b
      · subst i;exact .rfl
      have last : i=n+4 → b=0 := by intro e;subst i;exact top m
      let j := prev n i
      have bound : b≤j ∧ j< i ∧ j<n+4 := by unfold j prev;split <;> omega
      have a : j<n+5 := by omega
      have d : (⟨j,a⟩ : Node n) ∈ S := mem _ bound.1 bound.2.2
      apply (ih j bound.2.1 a d).trans
      apply Adj.reachable
      apply (fromRel_adj _ _ _).mpr
      refine ⟨fun e => (Nat.ne_of_lt bound.2.1) (congrArg Fin.val e),?_⟩
      change twig n j i ∨ twig n i j
      unfold twig j prev;split <;> omega
  let : Nonempty ↥S := ⟨o⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

theorem connected (n : ℕ) :
    ((fromRel (path n).Adj).induce (core n)).Connected ∧
    ((fromRel (path n).Adj).induce (limb n)).Connected ∧
    core n \ limb n = {root n} := by
  refine ⟨interval _ 0 (by decide) (fun _ _ h => h) (fun _ _ => Nat.zero_le _) (fun _ => rfl),
    interval _ 1 le_rfl (fun _ h h' => ⟨h,h'⟩) (fun _ h => h.1)
      (fun h => (lt_irrefl _ h.2).elim),?_⟩
  ext i
  change (i.val<n+4 ∧ ¬(1≤ i.val ∧ i.val<n+4)) ↔ i=root n
  rw [Fin.ext_iff];change _ ↔ i.val=0;omega

theorem oriented (n : ℕ) : IsOrientedTree (path n) := by
  refine ⟨fun i j => ?_,?_⟩
  · simp only [path,twig];omega
  let G := fromRel (path n).Adj
  have con : G.Connected := (induceUnivIso _).connected_iff.mp
    (interval _ 0 (by decide) (fun _ _ _ => trivial) (fun _ _ => Nat.zero_le _) (fun _ => rfl))
  apply isTree_iff_connected_and_card.mpr
  refine ⟨con,le_antisymm ?_ con.card_vert_le_card_edgeSet_add_one⟩
  let edge (j : Fin (n+4)) : Sym2 (Node n) :=
    s(⟨prev n (j.val+1),by unfold prev;split <;> omega⟩,⟨j.val+1,by omega⟩)
  have pair (x y : Node n) (h : x.val=prev n y.val ∧ 0<y.val) : s(x,y) ∈ Set.range edge := by
    refine ⟨⟨y.val-1,by omega⟩,?_⟩
    apply congrArg₂ Sym2.mk
    · apply Fin.ext;change prev n (y.val-1+1)=x.val;rw [Nat.sub_add_cancel h.2,h.1]
    · apply Fin.ext;change y.val-1+1=y.val;omega
  have sub : G.edgeSet ⊆ Set.range edge := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      have xy : G.Adj x y := h
      have d : twig n x.val y.val ∨ twig n y.val x.val := ((fromRel_adj _ _ _).mp xy).2
      have a : (x.val=prev n y.val ∧ 0<y.val) ∨ (y.val=prev n x.val ∧ 0<x.val) := by
        unfold twig at d;unfold prev;split_ifs <;> omega
      rcases a with a|a
      · exact pair _ _ a
      rw [Sym2.eq_swap];exact pair _ _ a
  rw [← Set.image_univ] at sub
  have h := (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  change G.edgeSet.ncard+1 ≤ Nat.card (Fin (n+5))
  rw [Nat.card_eq_fintype_card,Fintype.card_fin];omega

theorem batch (n : ℕ) : Group (path n) true (core n) Set.univ 1 := by
  intro z _ no
  change ¬z.val<n+4 at no
  refine ⟨root n,show 0<n+4 by omega,show twig n 0 z.val by unfold twig;omega,?_,?_⟩
  · intro x _ a
    have : twig n z.val x.val ∨ twig n x.val z.val := ((fromRel_adj _ _ _).mp a).2
    unfold twig at this;apply Fin.ext;change x.val=0;omega
  have sub : {x | x ∈ Set.univ ∧ arc (path n) true (root n) x} ⊆
      ({⟨1,by omega⟩,z} : Set (Node n)) := by
    intro x hx
    have : twig n 0 x.val := hx.2
    unfold twig at this
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Fin.ext_iff];omega
  apply (Set.ncard_le_ncard sub).trans
  apply (Set.ncard_insert_le _ _).trans
  simp
#print axioms interval
#print axioms connected
#print axioms oriented
#print axioms batch
end BurrP1.Batch.LocalMove.Replant
