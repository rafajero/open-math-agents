import Parts
open Finset SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4 (embeds_induced_forest_of_ih)
namespace SumnerLowDegree.Mixed
open Triple Degrees
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} {G : Digraph V}


def need (a : ℕ) := max 1 (2*a-2)
def width (b c : ℕ) := max (need b) (b+need c)
def Budget (a b c : ℕ) := need a + width b c + max a b ≤ 2*(a+b+c)+1 ∧
  need a + need c + b + c ≤ 2*(a+b+c)+1

def Ready (D : Digraph W) (G : Digraph V) (u v w : W) (A B C : Finset W) :=
  ∃ X Y Z : Finset V, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
    ∃ r x y p : V, Copy D G A u X r ∧ Copy D G B v Y x ∧ Copy D G C w Z y ∧
      p ∉ X ∧ p ∉ Y ∧ p ∉ Z ∧ G.Adj r p ∧ G.Adj p x ∧ G.Adj p y

set_option maxHeartbeats 1200000 in
theorem glue {o u v w : W} {A B C : Finset W} (plan : Layout D o u v w A B C)
    (ok : Ready D G u v w A B C) : Embeds D G := by
  classical
  obtain ⟨X,Y,Z,xy,xz,yz,r,x,y,p,⟨f,fu,fm,fi,fe⟩,⟨g,gv,gm,gi,ge⟩,
      ⟨h,hw,hm,hi,he⟩,px,py,pz,pr,ps,pt⟩ :=
    ok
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

#print axioms glue
end SumnerLowDegree.Mixed
