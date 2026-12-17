import ForcedLists
namespace E628.Faces76
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W Q T B C A X U : Finset V} {h b u x y z : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {f : V → Fin 5} {S : Finset (Fin 5)} {J L I : Finset (Finset V)} {g : V → ℕ}
open E628.Sync
variable [Fintype V] {c : V → Fin 5} {i : Fin 5}
variable (d : Frame G W Q A C) (pc : TihanySeparator.Proper G C c)
include d

theorem faceSet (q : x ∈ Q) (m : z ∈ A) :
    W \ insert z (Q.erase x) = insert x (C ∪ A.erase z) := by
  have a := d.cut
  have e : z ∉ C := fun l => disjoint_left.mp d.dj l m
  have l := d.tri.1 q
  have k : z ∈ W \ Q := a ▸ mem_union_right C m
  have n := (mem_sdiff.mp k).2
  ext y
  have t := Finset.ext_iff.mp a y
  simp only [mem_sdiff,mem_insert,mem_union,mem_erase] at t ⊢
  grind

theorem star (q : x ∈ Q) :
    x ∉ C ∧ x ∉ A ∧ ∀ y ∈ A, G.Adj x y := by
  have k : x ∉ C ∪ A := by rw [d.cut];exact fun r => (mem_sdiff.mp r).2 q
  refine ⟨fun m => k (mem_union_left _ m),fun m => k (mem_union_right _ m),?_⟩
  rw [d.whole]
  exact fun _ w => (((commonMem G).mp w).2 _ q).symm

include pc
theorem transfer (q : x ∈ Q) (m : z ∈ A) :
    (∃ g, TihanySeparator.Proper G (W \ insert z (Q.erase x)) g ∧
      (∀ y ∈ C, g y = c y) ∧ g x = i) ↔ Reach G C A c x z i := by
  obtain ⟨a,b,v⟩ := star G d q
  rw [faceSet G d q m]
  exact faceIff G pc d.st d.dj a b v

theorem locked (q : x ∈ Q) (r : Reach G C A c x z i) :
    avail G C c z ⊆ {i} := by
  intro j a
  by_contra bad
  obtain ⟨nc,na,v⟩ := star G d q
  have t : Reach G C A c x x i := by
    refine ⟨r.1,?_⟩
    rw [erase_eq_of_notMem na]
    intro y l
    by_cases e : y = z
    · exact e.symm ▸ (show ∃ k ∈ avail G C c z, k ≠ i from ⟨j,a,fun b => bad (mem_singleton.mpr b)⟩)
    exact r.2 _ (mem_erase.mpr ⟨e,l⟩)
  obtain ⟨g,w,_⟩ := (faceIff G pc d.st d.dj nc na v).mpr t
  rw [erase_eq_of_notMem na,d.cut] at w
  have l := runion G (Q.erase x) (insert x (W \ Q))
  have co : Q.erase x ∪ insert x (W \ Q) = W := by
    rw [union_insert,insert_union_distrib]; simp [q,d.tri.1]
  have cl : G.IsClique (↑(Q.erase x) : Set V) := fun ⦃a⦄ i ⦃b⦄ j => d.tri.2.1 (mem_erase.mp i).2 (mem_erase.mp j).2
  rw [co,clRank G cl,card_erase_of_mem q,d.tri.2.2,d.rank] at l
  have n : rk G (insert x (W \ Q)) ≤ 5 := TihanySeparator.lower G w
  omega

theorem single (q : x ∈ Q) (m : z ∈ A) (fit : Fit G C A c) :
    Reach G C A c x z i ↔ i ∈ avail G C c x ∧ avail G C c z = {i} ∧
      ∀ y ∈ A, avail G C c y = {i} → y = z := by
  constructor
  · intro l
    refine ⟨l.1,eq_of_subset_of_card_le (locked G d pc q l)
      (by rw [card_singleton];exact card_pos.mpr (fit _ m)),?_⟩
    intro y k e
    by_contra n
    obtain ⟨j,u,v⟩ := l.2 _ (mem_erase.mpr ⟨n,k⟩)
    rw [e,mem_singleton] at u
    exact v u
  rintro ⟨l,_,v⟩
  refine ⟨l,?_⟩
  intro y k
  obtain ⟨n,a⟩ := mem_erase.mp k
  by_contra! b
  exact n (v _ a (eq_of_subset_of_card_le (fun _ u => mem_singleton.mpr (b _ u))
    (by rw [card_singleton];exact card_pos.mpr (fit _ a))))

theorem fiveTransfer (q : x ∈ Q) (fit : Fit G C A c) (n : A.card = 5) :
    i ∈ avail G C c x ↔ ∃! z, z ∈ A ∧ Reach G C A c x z i := by
  obtain ⟨a,h,k,b⟩ := tight G d pc fit n
  have v : a i ∈ A := k ▸ mem_image_of_mem a (mem_univ i)
  have e (y) (m : y ∈ A) (l : avail G C c y = {i}) : y = a i := by
    rw [← k] at m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    rw [b] at l
    exact congrArg a (singleton_inj.mp l)
  exact ⟨fun u => ⟨a i,⟨v,(single G d pc q v fit).mpr ⟨u,b _,e⟩⟩,
    fun y r => e _ r.1 ((single G d pc q r.1 fit).mp r.2).2.1⟩,
    fun l => l.exists.choose_spec.2.1⟩
#print axioms faceSet
#print axioms star
#print axioms transfer
#print axioms locked
#print axioms single
#print axioms fiveTransfer
end E628.Faces76
