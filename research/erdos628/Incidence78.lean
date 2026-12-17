import ThreeFaces
namespace E628.Trans78
open Finset E628.Block E628.Partners
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C D E I P Q R S U X Y : Finset V} {x y v w z : V}
open E628.Faces76 E628.Tight77 E628.Sync
variable {c : V → Fin 5} {F : Finset V → Finset V} {p : Finset V → V → ℕ}
variable (d : Frame G W Q A C) (pc : TihanySeparator.Proper G C c)
include d pc

theorem triples (sys : System G W 5 3 p F)
    (cap : ∀ B ⊆ W, G.IsClique (B : Set V) → B.card ≤ 4)
    (L : Finset (V × V × Fin 5))
    (ok : ∀ t ∈ L, t.1 ∈ Q ∧ t.2.1 ∈ A ∧ Reach G C A c t.1 t.2.1 t.2.2)
    (big : 3 ≤ L.card) :
    L.card = 3 ∧ ∃ z ∈ A, ∃ i, (∀ t ∈ L, t.2 = (z,i)) ∧
      ∀ x ∈ Q, Reach G C A c x z i := by
  obtain ⟨r,l⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨q,m,h⟩ := ok r l
  have diff : ∃ t ∈ L, t.1 ≠ r.1 := by
    by_contra! same
    let f := fun a : V × V × Fin 5 => a.2.2
    have sub : L.image f ⊆ avail G C c r.1 := by
      refine image_subset_iff.mpr fun t a => ?_
      rw [← same t a]
      exact (ok t a).2.2.1
    have inj : Set.InjOn f (↑L : Set (V × V × Fin 5)) := by
      intro t a u b e
      change t.2.2 = u.2.2 at e
      exact Prod.ext ((same t a).trans (same u b).symm)
        (Prod.ext (sameLeaf G d pc (ok t a).1 (ok t a).2.1 (ok t a).2.2
          (e.symm ▸ (ok u b).2.2)) e)
    have n := (card_le_card sub).trans (few G d pc sys cap q)
    rw [card_image_iff.mpr inj] at n
    omega
  obtain ⟨t,b,n⟩ := diff
  obtain ⟨u,k,g⟩ := ok t b
  have eq := sameColour G d pc q m h u n g.1
  have same (y) (a : y ∈ L) : y.2 = (r.2.1,r.2.2) := by
    obtain ⟨j,_,w⟩ := ok y a
    have e : y.2.2 = r.2.2 := by
      by_cases s : y.1 = r.1
      · exact (sameColour G d pc u k g j (fun f => n (f.symm.trans s)) w.1).trans eq
      exact sameColour G d pc q m h j s w.1
    exact Prod.ext (sameLeaf G d pc q m h (e ▸ w)).symm e
  have inj : Set.InjOn Prod.fst (↑L : Set (V × V × Fin 5)) :=
    fun y a v j e => Prod.ext e ((same y a).trans (same v j).symm)
  have sub : L.image Prod.fst ⊆ Q := image_subset_iff.mpr fun y a => (ok y a).1
  have all := eq_of_subset_of_card_le sub (by rw [card_image_iff.mpr inj,d.tri.2.2];exact big)
  refine ⟨by rw [← card_image_iff.mpr inj,all,d.tri.2.2],r.2.1,m,r.2.2,same,?_⟩
  intro y a
  obtain ⟨v,j,rfl⟩ := mem_image.mp (all.symm ▸ a : y ∈ L.image Prod.fst)
  have w := (ok v j).2.2
  rw [same v j] at w
  exact w

omit d pc [Fintype V] [DecidableEq V] in
theorem incidence {α : Type} (L : Finset α) (i f : α → ℕ)
    (a : ∀ t ∈ L, 3 ≤ i t → i t = 3 ∧ 1 ≤ f t) :
    (∑ t ∈ L, i t) ≤ 2 * L.card + ∑ t ∈ L, f t := by
  have l (t) (m : t ∈ L) : i t ≤ 2 + f t := by
    have := a t m
    omega
  have b := sum_le_sum l
  rw [sum_add_distrib] at b
  simpa [mul_comm] using b

#print axioms triples
#print axioms incidence
end E628.Trans78
