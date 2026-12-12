import Embed
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.Mixed
open Triple Degrees
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

theorem fit {n : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament)
    {A : Finset W} {u : W} (hu : u ∈ A) (sa : A.card < n)
    {U : Finset V} (room : max 1 (2*A.card-2) ≤ U.card) :
    ∃ X ⊆ U, X.card=A.card ∧ ∃ x ∈ X, Copy D G A u X x := by
  classical
  have pos := card_pos.mpr (show A.Nonempty from ⟨u,hu⟩)
  obtain ⟨f,hf⟩ := embeds_induced_forest_of_ih ih tree (A:=A) pos sa tour (U:=U)
    (by omega) (by omega)
  let g (x : A) : V := (f x).val
  have inj : Function.Injective g := fun _ _ h => hf (Subtype.ext h)
  let X := univ.image g
  have gx (x : A) : g x ∈ X := mem_image_of_mem g (mem_univ x)
  have sub : X ⊆ U := by
    rintro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact (f x).property
  let F (i : W) := if hi : i ∈ A then g ⟨i,hi⟩ else g ⟨u,hu⟩
  refine ⟨X,sub,by simp [X,card_image_of_injective _ inj],g ⟨u,hu⟩,gx _,F,by simp [F,hu],?_,?_,?_⟩
  · intro i hi
    simpa only [F,dif_pos hi] using gx ⟨i,hi⟩
  · intro i hi j hj e
    simp only [F,dif_pos hi,dif_pos hj] at e
    exact congrArg Subtype.val (inj e)
  intro i hi j hj e
  simp only [F,dif_pos hi,dif_pos hj]
  exact f.map_adj' (u:=⟨i,hi⟩) (v:=⟨j,hj⟩) e

structure Layout (D : Digraph W) (o u v w : W) (A B C : Finset W) : Prop where
  part : A ∪ B ∪ C = univ.erase o
  ab : Disjoint A B
  ac : Disjoint (A ∪ B) C
  enter : D.Adj u o
  exitB : D.Adj o v
  exitC : D.Adj o w
  left : u ∈ A
  mid : v ∈ B
  right : w ∈ C
  arcs : ∀ i j, D.Adj i j → (i=u ∧ j=o) ∨ (i=o ∧ j=v) ∨ (i=o ∧ j=w) ∨
    (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨ (i ∈ C ∧ j ∈ C)

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem inside {o : W} {A B : Finset W} {p : V} {f : W → V}
    (sub : A ⊆ B) (sep : o ∉ A) (fo : f o = p)
    (fi : ∀ i ∈ B, ∀ j ∈ B, f i = f j → i=j)
    (fe : ∀ i ∈ B, ∀ j ∈ B, D.Adj i j → G.Adj (f i) (f j))
    (ob : o ∈ B) {u : W} (hu : u ∈ A) :
    (A.image f).card=A.card ∧ f u ∈ A.image f ∧ p ∉ A.image f ∧
    Copy D G A u (A.image f) (f u) := by
  refine ⟨card_image_of_injOn (fun i hi j hj => fi i (sub hi) j (sub hj)),
    mem_image_of_mem f hu,?_, f,rfl,fun _ hi => mem_image_of_mem f hi,
    fun i hi j hj => fi i (sub hi) j (sub hj),fun i hi j hj => fe i (sub hi) j (sub hj)⟩
  rintro m
  obtain ⟨i,h,e⟩ := mem_image.mp m
  exact sep ((fi i (sub h) o ob (e.trans fo.symm)) ▸ h)

omit [Fintype V] in
theorem avoid {U X : Finset V} {r : V} (m : r ∈ X) (free : r ∉ U) :
    U.card+1 ≤ (U \ X).card+X.card := by
  have eq : U \ X = U \ (X.erase r) := by
    ext x
    by_cases h : x=r
    · subst x; simp [free]
    simp [h]
  rw [eq]
  have := diff_room U (X.erase r)
  have := card_erase_add_one m
  omega

#print axioms fit
#print axioms inside
#print axioms avoid
end SumnerLowDegree.Mixed
