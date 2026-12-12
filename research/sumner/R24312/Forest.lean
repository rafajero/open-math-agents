import ComponentPacking
import Parts
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.Branches
open Triple Degrees
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}


open Mixed FanResidual

def MapOn (D : Digraph W) (G : Digraph V) (A : Finset W) (f : W → V) :=
  (∀ i ∈ A, ∀ j ∈ A, f i = f j → i=j) ∧
  ∀ i ∈ A, ∀ j ∈ A, D.Adj i j → G.Adj (f i) (f j)

structure Plan (D : Digraph W) (o : W) (A B C : Finset W) : Prop where
  part : A ∪ B ∪ C = univ.erase o
  ab : Disjoint A B
  ac : Disjoint (A ∪ B) C
  pos : A.Nonempty
  hit : ∃ v ∈ B, D.Adj o v
  arcs : ∀ i j, D.Adj i j → (i ∈ A ∧ j=o) ∨ (i=o ∧ j ∈ B) ∨ (i=o ∧ j ∈ C) ∨
    (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨ (i ∈ C ∧ j ∈ C)

theorem pack {n m : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament)
    {A : Finset W} (sa : A.card < n) (small : HasSmallPieces D A m)
    (p : V) {U : Finset V} (room : A.card+(m-2) ≤ U.card) :
    ∃ f : W → V, MapOn D G A f ∧ ∀ i ∈ A, f i ∈ U := by
  classical
  obtain ⟨f,hf⟩ := pack_small_components ih tree tour A U sa small room
  let F (i : W) := if hi : i ∈ A then (f ⟨i,hi⟩).val else p
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro i hi j hj e
    simp only [F,dif_pos hi,dif_pos hj] at e
    exact congrArg Subtype.val (hf (Subtype.ext e))
  · intro i hi j hj e
    simp only [F,dif_pos hi,dif_pos hj]
    exact f.map_adj' (u:=⟨i,hi⟩) (v:=⟨j,hj⟩) e
  intro i hi
  simpa only [F,dif_pos hi] using (f ⟨i,hi⟩).property

set_option maxHeartbeats 1500000 in
theorem join {o : W} {A B C : Finset W} (plan : Plan D o A B C)
    {f g h : W → V} (p : V)
    (af : MapOn D G A f) (bg : MapOn D G B g) (ch : MapOn D G C h)
    (xy : Disjoint (A.image f) (B.image g)) (xz : Disjoint (A.image f) (C.image h))
    (yz : Disjoint (B.image g) (C.image h))
    (px : p ∉ A.image f) (py : p ∉ B.image g) (pz : p ∉ C.image h)
    (pr : ∀ i ∈ A, D.Adj i o → G.Adj (f i) p)
    (ps : ∀ i ∈ B, D.Adj o i → G.Adj p (g i))
    (pt : ∀ i ∈ C, D.Adj o i → G.Adj p (h i)) : Embeds D G := by
  classical
  obtain ⟨fi,fe⟩ := af
  obtain ⟨gi,ge⟩ := bg
  obtain ⟨hi,he⟩ := ch
  have fm (i : W) (m : i ∈ A) := mem_image_of_mem f m
  have gm (i : W) (m : i ∈ B) := mem_image_of_mem g m
  have hm (i : W) (m : i ∈ C) := mem_image_of_mem h m
  let F (i : W) := if i ∈ A then f i else if i ∈ B then g i else if i ∈ C then h i else p
  have fo : F o = p := by
    have k : o ∉ A ∪ B ∪ C := by rw [plan.part]; simp
    simp only [mem_union,not_or] at k
    simp [F,k.1.1,k.1.2,k.2]
  have fa (i : W) (a : i ∈ A) : F i = f i := by simp [F,a]
  have fb (i : W) (b : i ∈ B) : F i = g i := by
    have z : i ∉ A := fun a => disjoint_left.mp plan.ab a b
    simp [F,b,z]
  have fc (i : W) (d : i ∈ C) : F i = h i := by
    have z : i ∉ A ∪ B := fun e => disjoint_left.mp plan.ac e d
    simp only [mem_union,not_or] at z
    simp [F,z.1,z.2,d]
  refine ⟨⟨F,?_⟩,?_⟩
  · intro i j arc

    rcases plan.arcs i j arc with ⟨l,rfl⟩|⟨rfl,m⟩|⟨rfl,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
    · rw [fo,fa _ l]; exact pr _ l arc
    · rw [fo,fb _ m]; exact ps _ m arc
    · rw [fo,fc _ m]; exact pt _ m arc
    · rw [fa i l,fa j m]; exact fe i l j m arc
    · rw [fb i l,fb j m]; exact ge i l j m arc
    · rw [fc i l,fc j m]; exact he i l j m arc
  have split (i : W) : i=o ∨ i ∈ A ∨ i ∈ B ∨ i ∈ C := by
    by_cases e : i=o
    · exact Or.inl e
    have h' : i ∈ A ∪ B ∪ C := by rw [plan.part]; exact mem_erase.mpr ⟨e,mem_univ _⟩
    simp only [mem_union] at h'
    tauto
  have d1 := disjoint_left.mp xy
  have d2 := disjoint_left.mp xz
  have d3 := disjoint_left.mp yz
  intro i j eq
  change F i = F j at eq
  have l := split i
  have m := split j
  grind (splits := 24)

#print axioms join
#print axioms pack
end SumnerLowDegree.Branches
