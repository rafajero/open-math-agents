import Three
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.Triple
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}

def Copy (D : Digraph W) (G : Digraph V) (A : Finset W) (u : W) (X : Finset V) (r : V) :=
  ∃ f : W → V, f u = r ∧ (∀ i ∈ A, f i ∈ X) ∧
    (∀ i ∈ A, ∀ j ∈ A, f i = f j → i=j) ∧
    ∀ i ∈ A, ∀ j ∈ A, D.Adj i j → G.Adj (f i) (f j)

theorem supply {n : ℕ} (ih : Induction.SmallerSumner n)
    (tree : IsOrientedTree D) (tour : G.IsTournament)
    {A : Finset W} {u : W} (hu : u ∈ A) (sa : A.card < n) :
    Supply univ A.card (Copy D G A u) := by
  classical
  intro U _ room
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

structure Fork (D : Digraph W) (o u v w : W) (A B C : Finset W) : Prop where
  part : A ∪ B ∪ C = univ.erase o
  ab : Disjoint A B
  ac : Disjoint (A ∪ B) C
  left : u ∈ A
  mid : v ∈ B
  right : w ∈ C
  arcs : ∀ i j, D.Adj i j → (i=o ∧ j=u) ∨ (i=o ∧ j=v) ∨ (i=o ∧ j=w) ∨
    (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨ (i ∈ C ∧ j ∈ C)

set_option maxHeartbeats 1200000 in
theorem embeds {n : ℕ} (hn : 39358 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    {o u v w : W} {A B C : Finset W} (plan : Fork D o u v w A B C)
    (large : n-1 ≤ 3*A.card) (small : 2*A.card ≤ n) : Embeds D G := by
  classical
  have size : A.card+B.card+C.card=n-1 := by
    rw [← card_union_of_disjoint plan.ab,← card_union_of_disjoint plan.ac,plan.part,
      card_erase_of_mem (mem_univ _),card_univ,pat]
  have sz : (univ : Finset V).card=2*n-2 := by rw [card_univ,host]
  obtain ⟨X,Y,Z,xy,xz,yz,r,x,y,p,⟨f,fu,fm,fi,fe⟩,⟨g,gv,gm,gi,ge⟩,
      ⟨h,hw,hm,hi,he⟩,px,py,pz,pr,ps,pt⟩ :=
    three G.Adj tour univ (a:=A.card) (b:=B.card) (c:=C.card)
      (by omega) (by omega) (by omega) (by omega)
      (supply ih tree tour plan.left (by omega))
      (supply ih tree tour plan.mid (by omega))
      (supply ih tree tour plan.right (by omega))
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
    rcases plan.arcs i j arc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
    · rw [fo,fa _ plan.left,fu]; exact pr
    · rw [fo,fb _ plan.mid,gv]; exact ps
    · rw [fo,fc _ plan.right,hw]; exact pt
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

#print axioms supply
#print axioms embeds
end SumnerLowDegree.Triple
