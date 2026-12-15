import Orbit
namespace BurrP1.Batch.LocalMove.Distance
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {k n : ℕ} {V : Type}

def line (k : ℕ) : Digraph (Fin k) := ⟨fun i j => i.val+1=j.val⟩
def seg (k r : ℕ) : Set (Fin k) := {i | i.val<r}

theorem connected {r : ℕ} (hr : 0<r) (hk : 0<k) :
    ((fromRel (line k).Adj).induce (seg k r)).Connected := by
  let G := (fromRel (line k).Adj).induce (seg k r)
  let o : ↥(seg k r) := ⟨⟨0,hk⟩,hr⟩
  have reach (i : ↥(seg k r)) : G.Reachable o i := by
    obtain ⟨⟨i,hi⟩,m⟩ := i
    change i<r at m
    induction i with
    | zero => exact .rfl
    | succ i ih =>
      have a : i<k := by omega
      have b : i<r := by omega
      apply (ih a b).trans
      apply Adj.reachable
      apply (fromRel_adj _ _ _).mpr
      exact ⟨fun e => Nat.ne_of_lt (Nat.lt_succ_self i) (congrArg Fin.val e),.inl rfl⟩
  let : Nonempty ↥(seg k r) := ⟨o⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

theorem tree (hk : 0<k) : IsOrientedTree (line k) := by
  refine ⟨fun x y => ?_,?_⟩
  · change x.val+1=y.val → y.val+1=x.val → False
    omega
  let G := fromRel (line k).Adj
  have con : G.Connected := by
    have u := connected (r:=k) hk hk
    rw [show seg k k=Set.univ from Set.eq_univ_of_forall (fun x => x.isLt)] at u
    exact (induceUnivIso _).connected_iff.mp u
  apply isTree_iff_connected_and_card.mpr
  refine ⟨con,le_antisymm ?_ con.card_vert_le_card_edgeSet_add_one⟩
  let edge (j : Fin (k-1)) : Sym2 (Fin k) :=
    s(⟨j.val,by omega⟩,⟨j.val+1,by omega⟩)
  have sub : G.edgeSet ⊆ Set.range edge := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      have xy : G.Adj x y := h
      rcases ((fromRel_adj _ _ _).mp xy).2 with a|a
      · change x.val+1=y.val at a
        exact ⟨⟨x.val,by omega⟩,by simp only [edge,a]⟩
      · change y.val+1=x.val at a
        exact ⟨⟨y.val,by omega⟩,by simp only [edge,a];exact Sym2.eq_swap⟩
  rw [← Set.image_univ] at sub
  have h := (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  rw [Set.ncard_univ] at h
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at h
  change G.edgeSet.ncard+1 ≤ Nat.card (Fin k)
  rw [Nat.card_eq_fintype_card,Fintype.card_fin];omega

theorem stepGroup {r : ℕ} (hr : 0<r) (h : r<k) :
    Group (line k) true (seg k r) (seg k (r+1)) 0 := by
  intro z hz no
  change z.val<r+1 at hz
  change ¬ z.val<r at no
  let p : Fin k := ⟨r-1,by omega⟩
  have ep : p.val=r-1 := rfl
  refine ⟨p,show p.val<r by omega,show p.val+1=z.val by omega,?_,?_⟩
  · intro x hx a
    change x.val<r+1 at hx
    have : z.val+1=x.val ∨ x.val+1=z.val := ((fromRel_adj _ _ _).mp a).2
    apply Fin.ext;omega
  have sub : {x | x ∈ seg k (r+1) ∧ arc (line k) true p x} ⊆ {z} := by
    intro x hx
    have : p.val+1=x.val := hx.2
    exact Fin.ext (by omega)
  exact (Set.ncard_le_ncard sub).trans (by simp)

theorem plan {r : ℕ} (hr : 0<r) (h : r≤k) : Plan (line k) (seg k r) r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases e : r=0
    · subst r
      rw [show seg k 1 = {⟨0,by omega⟩} by
        ext x;change x.val<1 ↔ x=⟨0,_⟩
        rw [Fin.ext_iff];simp]
      exact .single _
    exact Plan.step (ih (by omega) (by omega)) (connected (by omega) (by omega))
      (fun _ hx => Nat.lt_succ_of_lt hx) (stepGroup (by omega) (by omega))

#print axioms connected
#print axioms tree
#print axioms stepGroup
#print axioms plan
end BurrP1.Batch.LocalMove.Distance
