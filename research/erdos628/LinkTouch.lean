import LinkCeiling
/- Erdős 628 P59. Rafael Jerônimo (@rafajero) with Codex. Auxiliary. -/
namespace E628.Link
open Finset E628.Block E628.Partners E628.Escape E628.ShortSide E628.PinnedEdge
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {R T A B H : Finset V} {u v z x y : V}

def Pressure (R : Finset V) := ∀ y ∈ R, (nb G R y).card = 5 →
    3 ≤ (high G R (nb G R y)).card

theorem touches (h : Rich G R 6) (thin : Thin G R)
    (zr : z ∈ R) (small : (R \ nb G R z).card = 8)
    (ur : u ∈ R) (touch : (nb G R u ∩ nb G R z).Nonempty) :
    3 ≤ (nb G R u ∩ nb G R z).card ∧
    ((nb G R u ∩ nb G R z).card = 3 →
      (nb G R u).card = 5 ∧ (high G R (nb G R u ∩ nb G R z)).card ≤ 1) := by
  let A := nb G R z
  let T := (R \ A) \ nb G R u
  have sub : ∀ x ∈ nb G R u ∩ A, nb G R x ⊆ T := by
    intro x hx t ht
    obtain ⟨p,q⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨included G ht,
      fun i => disjoint_left.mp (apart G thin zr (included G q) ((nbMem G).mp q).2) i ht⟩,
      fun i => disjoint_left.mp (apart G thin ur (included G p) ((nbMem G).mp p).2) i ht⟩
  have d := (h u ur).1
  have b : (nb G R u \ A) ⊆ R \ A := fun _ p =>
    mem_sdiff.mpr ⟨included G (mem_sdiff.mp p).1,(mem_sdiff.mp p).2⟩
  have eq : T = (R \ A) \ (nb G R u \ A) := by
    ext t; simp only [T,mem_sdiff];tauto
  have count : T.card + (nb G R u \ A).card = (R \ A).card := by
    rw [eq,card_sdiff_add_card_eq_card b]
  obtain ⟨x,hx⟩ := touch
  have m := (h x (included G (mem_inter.mp hx).1)).1
  have n := card_le_card (sub x hx)
  have total := card_sdiff_add_card_inter (nb G R u) A
  change (R \ A).card = 8 at small
  have big : 6 ≤ T.card := by
    by_contra! bad
    have lim : (nb G R u ∩ A).card ≤ 1 := card_le_one.mpr (by
      intro i hi j hj
      exact ShortSide.unique G h (included G (mem_inter.mp hi).1) (included G (mem_inter.mp hj).1)
        (sub i hi) (sub j hj) (by omega))
    omega
  change 3 ≤ (nb G R u ∩ A).card ∧ ((nb G R u ∩ A).card = 3 → _)
  refine ⟨by omega,fun e => ⟨by omega,?_⟩⟩
  exact oneHigh G h (inter_subset_left.trans (included G)) (by omega) sub

theorem stable (h : Rich G R 6) (thin : Thin G R) (pr : Pressure G R)
    (zr : z ∈ R) (deg : (nb G R z).card = 6) (small : (R \ nb G R z).card = 8)
    (ur : u ∈ R) (ut : (nb G R u ∩ nb G R z).Nonempty)
    (vr : v ∈ R) (vt : (nb G R v ∩ nb G R z).Nonempty) : ¬ G.Adj u v := by
  intro uv
  obtain ⟨a,p⟩ := touches G h thin zr small ur ut
  obtain ⟨b,q⟩ := touches G h thin zr small vr vt
  have dis : Disjoint (nb G R u ∩ nb G R z) (nb G R v ∩ nb G R z) :=
    (apart G thin ur vr uv).mono inter_subset_left inter_subset_left
  have c := card_le_card (union_subset
    (show nb G R u ∩ nb G R z ⊆ nb G R z from inter_subset_right)
    (show nb G R v ∩ nb G R z ⊆ nb G R z from inter_subset_right))
  rw [card_union_of_disjoint dis] at c
  obtain ⟨du,hu⟩ := p (by omega)
  have dv := (q (by omega)).1
  have vn : v ∈ nb G R u \ nb G R z := by
    obtain ⟨t,ht⟩ := vt
    exact mem_sdiff.mpr ⟨(nbMem G).mpr ⟨vr,uv⟩,fun i =>
      disjoint_left.mp (apart G thin vr zr ((nbMem G).mp i).2.symm)
        (mem_inter.mp ht).1 (mem_inter.mp ht).2⟩
  have sub : high G R (nb G R u) ⊆ high G R (nb G R u ∩ nb G R z) ∪
      ((nb G R u \ nb G R z).erase v) := by
    intro t ht
    obtain ⟨tu,td⟩ := mem_filter.mp ht
    by_cases e : t ∈ nb G R z
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨tu,e⟩,td⟩)
    exact mem_union_right _ (mem_erase.mpr ⟨fun eq => by subst t;omega,
      mem_sdiff.mpr ⟨tu,e⟩⟩)
  have l := (pr u ur du).trans ((card_le_card sub).trans (card_union_le _ _))
  rw [card_erase_of_mem vn] at l
  have := card_sdiff_add_card_inter (nb G R u) (nb G R z)
  omega

#print axioms touches
#print axioms stable
end E628.Link
