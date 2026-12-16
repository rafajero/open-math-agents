import Detour
/- Erdős 628 P47. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.PinFour
open Finset E628.Block E628.Partners
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {S P : Finset V} {v s t : V} {f g : V → ℕ} {R B : Finset ℕ}

omit [Fintype V] in
theorem representatives (sz : R.card = 5) (c : f v ∈ R)
    (hit : (nb G P s).image f = R)
    (miss : ∀ t ∈ S, t ≠ s → f t ∈ R ∧ f t ≠ f v ∧ f t ∉ (nb G P t).image f) :
    5 ≤ (nb G P s).card ∧ ∃ U ⊆ nb G P s, U.card = 4 ∧
      U.image f = R.erase (f v) ∧ ∀ t ∈ S, U ⊆ nb G P t → t = s := by
  classical
  let _ : Nonempty V := ⟨s⟩
  let D := R.erase (f v)
  have all : ∀ i ∈ D, ∃ u ∈ nb G P s, f u = i := by
    intro i h
    exact mem_image.mp (hit ▸ (mem_erase.mp h).2 : i ∈ (nb G P s).image f)
  choose! p hp ep using all
  have im : (D.image p).image f = D := by
    ext i
    constructor
    · intro a
      obtain ⟨u,b,rfl⟩ := mem_image.mp a
      obtain ⟨j,d,rfl⟩ := mem_image.mp b
      rwa [ep j d]
    · exact fun h => mem_image.mpr ⟨p i,mem_image_of_mem p h,ep i h⟩
  have five : ((nb G P s).image f).card ≤ (nb G P s).card := card_image_le
  rw [hit,sz] at five
  refine ⟨five,D.image p,?_,?_,im,?_⟩
  · intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact hp i h
  · have low : D.card ≤ (D.image p).card := (congrArg Finset.card im.symm).le.trans card_image_le
    have up : (D.image p).card ≤ D.card := card_image_le
    have z : D.card = 4 := by unfold D; rw [card_erase_of_mem c,sz]
    omega
  · intro t ht sub
    by_contra ne
    obtain ⟨a,b,h⟩ := miss t ht ne
    apply h
    have k := image_subset_image (f:=f) sub
    rw [im] at k
    exact k (mem_erase.mpr ⟨b,a⟩)

omit [Fintype V] [DecidableEq V] in
theorem distinguish (hit : (nb G P s).image f = R) (all : P.image f ⊆ R)
    (other : (nb G P t).image g = B) {j : ℕ}
    (jb : j ∈ B) (jm : j ∉ (nb G P s).image g) :
    ∃ u ∈ P, ∃ w ∈ P, f u = f w ∧ g u ≠ g w := by
  rw [← other] at jb
  obtain ⟨u,ut,rfl⟩ := mem_image.mp jb
  have up := ((nbMem G).mp ut).1
  rw [← hit] at all
  obtain ⟨w,ws,eq⟩ := mem_image.mp (all (mem_image_of_mem f up))
  exact ⟨u,up,w,((nbMem G).mp ws).1,eq.symm,fun h => jm (mem_image.mpr ⟨w,ws,h.symm⟩)⟩
#print axioms representatives
#print axioms distinguish
end E628.PinFour
