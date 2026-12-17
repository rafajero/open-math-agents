import CoreHit
namespace E628.Tight77
open Finset E628.Global E628.Block E628.Partners E628.Cross E628.Sync E628.Faces76
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C Q T U : Finset V} {g : V → ℕ} {x y r h : V}
variable {J I : Finset (Finset V)}
variable {c : V → Fin 5} {F : Finset V → Finset V} {P : Finset V → V → ℕ}
variable (d : Frame G W Q A C) (pc : TihanySeparator.Proper G C c)
variable (sys : System G W 5 3 P F)
variable (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
include d sys cap pc
theorem few (q : x ∈ Q) : (avail G C c x).card ≤ 2 := by
  obtain ⟨v,l,w,m,z,k,a,b,e,vw,vz,wz⟩ := innerTriangle G d sys cap q
  have i := pc v l w m vw
  have j := pc v l z k vz
  have t := pc w m z k wz
  let R := ({c v,c w,c z} : Finset (Fin 5))
  have h : R.card = 3 := by simp [R,i,j,t]
  have sub : avail G C c x ⊆ univ \ R := by
    intro y p
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    have r := (allowed G).mp p
    simp [R,r v l a,r w m b,r z k e]
  have u := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h] at u
  exact u

theorem fullColumn (R : Finset (V × V)) (big : 3 ≤ R.card)
    (s : ∀ r ∈ R, r.1 ∈ Q ∧ r.2 ∈ A ∧ ∃ i, Reach G C A c r.1 r.2 i) :
    ∃ z ∈ A, ∃ i, (∀ r ∈ R, r.2 = z) ∧ ∀ x ∈ Q, Reach G C A c x z i := by
  classical
  obtain ⟨r,u⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨q,m,i,a⟩ := s r u
  have diff : ∃ t ∈ R, t.1 ≠ r.1 := by
    by_contra! same
    have ex (w) (l : w ∈ R) : ∃ i, Reach G C A c r.1 w.2 i := by
      rw [← same w l]
      exact (s w l).2.2
    choose! f b using ex
    have sub : R.image f ⊆ avail G C c r.1 :=
      image_subset_iff.mpr fun w l => (b w l).1
    have inj : Set.InjOn f (↑R : Set (V × V)) := by
      intro y l z k h
      have eq : f y = f z := h
      exact Prod.ext ((same y l).trans (same z k).symm)
        (sameLeaf G d pc q (s y l).2.1 (b y l) (eq.symm ▸ b z k))
    have lim := (card_le_card sub).trans (few G d pc sys cap q)
    rw [card_image_iff.mpr inj] at lim
    omega
  obtain ⟨t,v,n⟩ := diff
  obtain ⟨tq,tm,j,b⟩ := s t v
  have e := sameColour G d pc q m a tq n b.1
  subst j
  have same (y) (l : y ∈ R) : Reach G C A c y.1 y.2 i := by
    obtain ⟨yq,_,k,w⟩ := s y l
    have f : k = i := by
      by_cases g : y.1 = r.1
      · exact sameColour G d pc tq tm b yq (g.symm ▸ n.symm : y.1 ≠ t.1) w.1
      exact sameColour G d pc q m a yq g w.1
    exact f ▸ w
  have h (y) (l : y ∈ R) : y.2 = r.2 := (sameLeaf G d pc q m a (same y l)).symm
  have inj : Set.InjOn Prod.fst (↑R : Set (V × V)) :=
    fun y l z k e => Prod.ext e ((h y l).trans (h z k).symm)
  have sub : R.image Prod.fst ⊆ Q := image_subset_iff.mpr fun y l => (s y l).1
  have all := eq_of_subset_of_card_le sub (by rw [card_image_iff.mpr inj,d.tri.2.2];exact big)
  refine ⟨r.2,m,i,h,?_⟩
  intro y l
  obtain ⟨w,k,rfl⟩ := mem_image.mp (all.symm ▸ l : y ∈ R.image Prod.fst)
  exact h w k ▸ same w k

#print axioms few
#print axioms fullColumn
end E628.Tight77
