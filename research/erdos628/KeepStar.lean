import OverlapSlot
namespace E628.Trans78
open Finset E628.Block E628.Partners
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C D E I P Q R S U X Y : Finset V} {x y v w z : V}
open E628.Faces76 E628.Cross E628.Mixed E628.Plateau E628.Global
variable {h : V} {g : V → ℕ}
variable (d : Frame G W Q A C)
include d
theorem keepPalette (cap : ∀ B ⊆ W, G.IsClique (B : Set V) → B.card ≤ 4)
    (hc : h ∈ common G W Q) (q : x ∈ Q)
    (r : ∀ B ∈ pins G W Q h, ∀ z ∈ B, z ∉ U →
       ∃ T ⊆ W, G.IsClique (T : Set V) ∧ x ∈ T ∧ z ∉ common G W T ∧
       (T \ Q).card = (B \ common G W T).card ∧ T \ Q ⊆ U)
    (p : E628.Block.Proper G (W \ Q) g) (k : ((W \ Q).image g).card ≤ 5) :
    ∀ i ∈ (W \ Q).image g, ∃ v ∈ W \ Q, v ∈ U ∧ G.Adj x v ∧ g v = i := by
  obtain ⟨B,w,a,b⟩ := repin G d.rank cap d.tri hc p k
  intro i l
  rw [← w.full] at l
  obtain ⟨z,m,rfl⟩ := mem_image.mp l
  by_cases t : z ∈ U
  · obtain ⟨j,u⟩ := (commonMem G).mp (w.inside m)
    exact ⟨z,j,t,(u x q).symm,rfl⟩
  obtain ⟨T,s,c,u,n,e,o⟩ := r B (mem_filter.mpr ⟨b,a⟩) z m t
  obtain ⟨v,⟨j,a'⟩,_⟩ := E628.Tight77.partner G w s c e (mem_sdiff.mpr ⟨m,n⟩)
  obtain ⟨f,l⟩ := mem_sdiff.mp j
  exact ⟨v,mem_sdiff.mpr ⟨s f,l⟩,o j,c u f (fun t => l (t ▸ q)),a'⟩

theorem keepStar (cap : ∀ B ⊆ W, G.IsClique (B : Set V) → B.card ≤ 4)
    (hc : h ∈ common G W Q) (q : x ∈ Q)
    (r : ∀ B ∈ pins G W Q h, ∀ z ∈ B, z ∉ U →
       ∃ T ⊆ W, G.IsClique (T : Set V) ∧ x ∈ T ∧ z ∉ common G W T ∧
       (T \ Q).card = (B \ common G W T).card ∧ T \ Q ⊆ U)
    (p : E628.Block.Proper G (W \ Q) g) (k : ((insert x (W \ Q)).image g).card ≤ 5)
    (j : ∀ v ∈ W \ Q, v ∈ U → G.Adj x v → g x ≠ g v) : False := by
  have low := (card_le_card (image_subset_image (subset_insert x (W \ Q)) (f:=g))).trans k
  have eq := (allLabels G (s:=5) d.rank d.tri.1 d.tri.2.1 d.tri.2.2 p low).1
  have a := eq_of_subset_of_card_le (image_subset_image (subset_insert x (W \ Q)) (f:=g))
    (k.trans eq.ge)
  have m : g x ∈ (W \ Q).image g := by rw [a];exact mem_image_of_mem _ (mem_insert_self _ _)
  obtain ⟨v,t,u,e,l⟩ := keepPalette G d cap hc q r p low _ m
  exact j v t u e l.symm

#print axioms keepPalette
#print axioms keepStar
end E628.Trans78
