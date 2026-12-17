import StarTransfer
namespace E628.Faces76
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W Q T B C A X U : Finset V} {h b u x y z : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {f : V → Fin 5} {S : Finset (Fin 5)} {J L I : Finset (Finset V)} {g : V → ℕ}
open E628.Sync
variable [Fintype V] {c : V → Fin 5} {i j : Fin 5} {v : V}
variable (d : Frame G W Q A C) (pc : TihanySeparator.Proper G C c)
include d
theorem turned (q : x ∈ Q) (m : z ∈ A) :
    Target G W 3 (insert z (Q.erase x)) ∧ x ∈ common G W (insert z (Q.erase x)) := by
  have a := (commonMem G).mp (show z ∈ common G W Q by rw [← d.whole];exact m)
  obtain ⟨w,n⟩ := mem_sdiff.mp a.1
  have zn : z ∉ Q.erase x := fun l => n (mem_erase.mp l).2
  refine ⟨⟨insert_subset w ((erase_subset _ _).trans d.tri.1),?_,by
    rw [card_insert_of_notMem zn,card_erase_of_mem q,d.tri.2.2]⟩,
    (commonMem G).mpr ⟨mem_sdiff.mpr ⟨d.tri.1 q,?_⟩,?_⟩⟩
  · intro y l v k e
    rcases mem_insert.mp l with rfl|l₁ <;> rcases mem_insert.mp k with rfl|k₁
    · exact (e rfl).elim
    · exact a.2 _ (mem_erase.mp k₁).2
    · exact (a.2 _ (mem_erase.mp l₁).2).symm
    exact d.tri.2.1 (mem_erase.mp l₁).2 (mem_erase.mp k₁).2 e
  · intro l
    exact (mem_insert.mp l).elim (fun e => n (e ▸ q)) (notMem_erase _ _)
  intro y l
  rcases mem_insert.mp l with rfl|k
  · exact (a.2 _ q).symm
  exact d.tri.2.1 q (mem_erase.mp k).2 (Ne.symm (mem_erase.mp k).1)

theorem satellite (q : x ∈ Q) (m : z ∈ A)
    (w : v ∈ common G W (insert z (Q.erase x))) (n : v ≠ x) : v ∈ C := by
  obtain ⟨u,l⟩ := (commonMem G).mp w
  rw [faceSet G d q m] at u
  exact (mem_union.mp ((mem_insert.mp u).resolve_left n)).resolve_right fun a =>
    d.st _ (mem_erase.mp a).2 z m (l _ (mem_insert_self _ _))

include pc
theorem fan (q : x ∈ Q) (m : z ∈ A) (r : Reach G C A c x z i) (ne : j ≠ i) :
    ∃ v ∈ C, c v = j ∧ v ∈ common G W (insert z (Q.erase x)) := by
  obtain ⟨g,w,k,t⟩ := (transfer G d pc q m).mpr r
  have a := spectrum G d.rank (turned G d q m).1 w
  obtain ⟨v,l,p⟩ := mem_image.mp (show j ∈ (common G W (insert z (Q.erase x))).image g
    by rw [a];exact mem_univ _)
  have u := satellite G d q m l (fun e => ne (p.symm.trans ((congrArg g e).trans t)))
  exact ⟨v,u,(k v u).symm.trans p,l⟩

theorem sameColour (q : x ∈ Q) (m : z ∈ A) (r : Reach G C A c x z i)
    (yq : y ∈ Q) (n : y ≠ x) (a : j ∈ avail G C c y) : j = i := by
  by_contra l
  obtain ⟨v,u,e,k⟩ := fan G d pc q m r l
  exact (allowed G).mp a v u (((commonMem G).mp k).2 y
    (mem_insert_of_mem (mem_erase.mpr ⟨n,yq⟩))).symm e.symm

theorem sameLeaf (q : x ∈ Q) (m : z ∈ A) (r : Reach G C A c x z i)
    (l : Reach G C A c y v i) : z = v := by
  by_contra ne
  obtain ⟨j,a,n⟩ := l.2 z (mem_erase.mpr ⟨ne,m⟩)
  exact n (mem_singleton.mp (locked G d pc q r a))

theorem cross (q : x ∈ Q) (m : z ∈ A) (r : Reach G C A c x z i)
    (yq : y ∈ Q) (l : Reach G C A c y v j) : x = y ∨ z = v := by
  by_cases e : y = x
  · exact Or.inl e.symm
  have b := sameColour G d pc q m r yq e l.1
  subst j
  exact Or.inr (sameLeaf G d pc q m r l)

omit d pc [Fintype V] in
theorem blocked (r : Reach G C A c x z i)
    (no : ¬ Fit G C A c) :
    ∀ j, ∃ v ∈ C, G.Adj z v ∧ c v = j := by
  have n : ¬ (avail G C c z).Nonempty := by
    intro l
    apply no
    intro y m
    by_cases e : y = z
    · rwa [e]
    obtain ⟨k,a,_⟩ := r.2 _ (mem_erase.mpr ⟨e,m⟩)
    exact ⟨k,a⟩
  intro j
  by_contra! k
  exact n ⟨j,(allowed G).mpr fun y l a => Ne.symm (k y l a)⟩

theorem witnessMiss (q : x ∈ Q) (m : z ∈ A) (r : Reach G C A c x z i)
    (no : ¬ Fit G C A c) (n : (common G W (insert z (Q.erase x))).card = 5) :
    ∃ v ∈ C, c v = i ∧ G.Adj z v ∧ ¬ G.Adj x v ∧ ∃ y ∈ Q.erase x, ¬ G.Adj v y := by
  obtain ⟨v,l,e,b⟩ := blocked G r no i
  refine ⟨v,l,b,e,fun a => (allowed G).mp r.1 _ l a b.symm,?_⟩
  by_contra! all
  obtain ⟨g,w,k,t⟩ := (transfer G d pc q m).mpr r
  obtain ⟨tri,xm⟩ := turned G d q m
  have p := spectrum G d.rank tri w
  have inj := card_image_iff.mp (show ((common G W (insert z (Q.erase x))).image g).card =
      (common G W (insert z (Q.erase x))).card by rw [p,n];simp)
  have vm : v ∈ common G W (insert z (Q.erase x)) := by
    apply (commonMem G).mpr
    rw [faceSet G d q m]
    refine ⟨mem_insert_of_mem (mem_union_left _ l),?_⟩
    intro y a
    exact (mem_insert.mp a).elim (fun f => f.symm ▸ e.symm) (all y)
  exact (star G d q).1 ((inj vm xm ((k _ l).trans (b.trans t.symm))) ▸ l)
#print axioms turned
#print axioms satellite
#print axioms fan
#print axioms sameColour
#print axioms sameLeaf
#print axioms cross
#print axioms blocked
#print axioms witnessMiss
end E628.Faces76
