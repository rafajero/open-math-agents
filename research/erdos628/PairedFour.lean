import EdgePatterns
/- Erdős 628 P57. Rafael Jerônimo (@rafajero) with Codex.
   Delete, in each of the two colourings, the class of the other
   omitted vertex. The remaining graph has rank four in every six-core. -/
namespace E628.PairedFour
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.PinnedEdge
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K D J A B C I : Finset V} {u v : V} {f g : V → Fin 5}

def block (J : Finset V) (u v : V) (f : V → Fin 5) :=
  (J.erase u).filter fun x => f x = f v
def both (J : Finset V) (u v : V) (f g : V → Fin 5) :=
  block J u v f ∪ block J v u g
def left (J : Finset V) (u v : V) (f g : V → Fin 5) :=
  J \ both J u v f g

omit [Fintype V] in
theorem side (vj : v ∈ J) (ne : v ≠ u)
    (hf : TihanySeparator.Proper G (J.erase u) f) :
    v ∈ block J u v f ∧ Stable G (block J u v f) := by
  refine ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne,vj⟩,rfl⟩,?_⟩
  intro x hx y hy e
  obtain ⟨a,i⟩ := mem_filter.mp hx
  obtain ⟨b,j⟩ := mem_filter.mp hy
  exact hf _ a _ b e (i.trans j.symm)

omit [Fintype V] in
theorem omitLabel (uj : u ∈ J) (ne : u ≠ v) :
    (left J u v f g).image f ⊆ univ.erase (f v) := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨xj,n⟩ := mem_sdiff.mp hx
  have xu : x ≠ u := by
    rintro rfl
    exact n (mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,uj⟩,rfl⟩))
  exact mem_erase.mpr ⟨fun h => n (mem_union_left _
    (mem_filter.mpr ⟨mem_erase.mpr ⟨xu,xj⟩,h⟩)),mem_univ _⟩

theorem low (uj : u ∈ J) (ne : u ≠ v)
    (hf : TihanySeparator.Proper G (J.erase u) f) :
    rk G (left J u v f g) ≤ 4 := by
  have sub : left J u v f g ⊆ J.erase u := by
    intro x hx
    obtain ⟨j,n⟩ := mem_sdiff.mp hx
    refine mem_erase.mpr ⟨?_,j⟩
    rintro rfl
    exact n (mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,uj⟩,rfl⟩))
  have h : rk G (left J u v f g) ≤ ((left J u v f g).image f).card :=
    TihanyCompression.lower G (fun _ i _ j => hf _ (sub i) _ (sub j))
  exact h.trans ((card_le_card (omitLabel uj ne)).trans (by simp))

theorem balance (uj : u ∈ J) (vj : v ∈ J) (ne : u ≠ v)
    (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    (cj : C ⊆ J) (high : 6 ≤ rk G C) :
    rk G (C ∩ left J u v f g) = 4 ∧ rk G (C ∩ both J u v f g) = 2 ∧
    (C ∩ left J u v f g).image f = univ.erase (f v) ∧
    (C ∩ left J u v f g).image g = univ.erase (g u) := by
  have a := side G vj ne.symm hf
  have b := side G uj ne hg
  have h : rk G (both J u v f g) ≤ 2 := (runion G _ _).trans
    (Nat.add_le_add (stableLow G a.2) (stableLow G b.2))
  have l := low G (g:=g) uj ne hf
  have d := rmono G (show C ∩ left J u v f g ⊆ left J u v f g from inter_subset_right)
  have e := rmono G (show C ∩ both J u v f g ⊆ both J u v f g from inter_subset_right)
  have sub : C ⊆ (C ∩ left J u v f g) ∪ (C ∩ both J u v f g) := by
    intro x hx
    by_cases k : x ∈ both J u v f g
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,k⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨cj hx,k⟩⟩)
  have r := (rmono G sub).trans (runion G _ _)
  have q : rk G (C ∩ left J u v f g) = 4 := by omega
  have dx : C ∩ left J u v f g ⊆ J.erase u := by
    intro x hx
    obtain ⟨j,n⟩ := mem_sdiff.mp (mem_inter.mp hx).2
    exact mem_erase.mpr ⟨fun t => n (mem_union_right _ (t.symm ▸ b.1)),j⟩
  have dy : C ∩ left J u v f g ⊆ J.erase v := by
    intro x hx
    obtain ⟨j,n⟩ := mem_sdiff.mp (mem_inter.mp hx).2
    exact mem_erase.mpr ⟨fun t => n (mem_union_left _ (t.symm ▸ a.1)),j⟩
  have r1 : rk G (C ∩ left J u v f g) ≤ ((C ∩ left J u v f g).image f).card :=
    TihanyCompression.lower G (fun _ i _ j => hf _ (dx i) _ (dx j))
  have r2 : rk G (C ∩ left J u v f g) ≤ ((C ∩ left J u v f g).image g).card :=
    TihanyCompression.lower G (fun _ i _ j => hg _ (dy i) _ (dy j))
  have eq : left J u v f g = left J v u g f := by rw [left,left,both,both,union_comm]
  have col : (left J u v f g).image g ⊆ univ.erase (g u) := by
    rw [eq];exact omitLabel vj ne.symm
  refine ⟨q,by omega,eq_of_subset_of_card_le ((image_subset_image inter_subset_right).trans
    (omitLabel uj ne)) ?_,eq_of_subset_of_card_le
    ((image_subset_image inter_subset_right).trans col) ?_⟩ <;>
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] <;> omega

theorem cover (rank : rk G W = 8) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (uj : u ∈ W \ K) (vj : v ∈ W \ K) (ne : u ≠ v)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (hg : TihanySeparator.Proper G ((W \ K).erase v) g) :
    rk G (K ∪ both (W \ K) u v f g) = 4 ∧
    rk G (K ∪ left (W \ K) u v f g) = 6 := by
  let A := both (W \ K) u v f g
  let D := left (W \ K) u v f g
  have b : rk G A ≤ 2 := (runion G _ _).trans
    (Nat.add_le_add (stableLow G (side G vj ne.symm hf).2) (stableLow G (side G uj ne hg).2))
  have l : rk G D ≤ 4 := low G uj ne hf
  have cov : W ⊆ K ∪ (A ∪ D) := by
    intro x hx
    by_cases k : x ∈ K
    · exact mem_union_left _ k
    by_cases y : x ∈ A
    · exact mem_union_right _ (mem_union_left _ y)
    exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,k⟩,y⟩))
  have low1 := runion G K A
  have low2 := runion G K D
  rw [clRank G ck,two] at low1 low2
  have r := rmono G cov
  rw [← union_assoc] at r
  have r1 := r.trans (runion G _ _)
  rw [union_assoc, union_comm A D,← union_assoc] at r
  have r2 := r.trans (runion G _ _)
  change rk G (K ∪ A) = 4 ∧ rk G (K ∪ D) = 6
  omega
#print axioms side
#print axioms omitLabel
#print axioms low
#print axioms balance
#print axioms cover
end E628.PairedFour
