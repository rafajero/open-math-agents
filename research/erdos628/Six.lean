import Faces
import Nine

/- Erdős 628 P26. Rafael Jerônimo (@rafajero) with Codex.
   The spare colour test uses P19 and the separator colour interface
   of @rautej1 in R3.H2. -/
namespace E628.Six
open Finset E628.Block E628.Rain
open TihanySeparator (paint)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B S T I : Finset V} {k : ℕ}

/-- If one colour is unused on the outside, some point on the low
side must see every other colour on the boundary. -/
theorem seeAll (hard : k < rk G W) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (lo : rk G A ≤ 2) {f : V → Fin k} (hf : TihanySeparator.Proper G (W \ A) f)
    {c : Fin k} (fresh : c ∉ (W \ A).image f) :
    ∃ r ∈ A, (univ.erase c) ⊆ (nb G (W \ (A ∪ B)) r).image f := by
  let S := W \ (A ∪ B)
  obtain ⟨h,ph,_,_⟩ := paint G (by decide : 0 < 2) univ
    (S:=A) (by simpa [rk] using lo)
  by_contra! bad
  have pick : ∀ x ∈ A, ∃ d : Fin k, d ≠ c ∧ d ∉ (nb G S x).image f := by
    intro x xa
    obtain ⟨d,hd,no⟩ := not_subset.mp (bad x xa)
    exact ⟨d,(mem_erase.mp hd).1,no⟩
  let : Nonempty (Fin k) := ⟨c⟩
  choose! d other miss using pick
  let a := fun x => if h x = 0 then c else d x
  have same {x : V} (xa : x ∈ A) : a x = c ↔ h x = 0 := by
    by_cases eq : h x = 0
    · simp [a,eq]
    · simp [a,eq,other x xa]
  have cross {x y : V} (xa : x ∈ A) (yw : y ∈ W) (ya : y ∉ A)
      (e : G.Adj x y) : a x ≠ f y := by
    have ys : y ∈ S := mem_sdiff.mpr ⟨yw,
      fun m => (mem_union.mp m).elim ya (fun yb => anti x xa y yb e)⟩
    unfold a
    split
    · exact fun eq => fresh (mem_image.mpr ⟨y,mem_sdiff.mpr ⟨yw,ya⟩,eq.symm⟩)
    · exact fun eq => miss x xa (mem_image.mpr ⟨y,(nbMem G).mpr ⟨ys,e⟩,eq.symm⟩)
  apply hard.not_ge
  apply TihanySeparator.lower G (f:=fun x => if x ∈ A then a x else f x)
  intro x hx y hy e
  by_cases xa : x ∈ A <;> by_cases ya : y ∈ A
  · simp only [if_pos xa,if_pos ya]
    intro eq
    have ne := ph x xa y ya e
    have iff : h x = 0 ↔ h y = 0 := by rw [← same xa,← same ya,eq]
    omega
  · simpa only [if_pos xa,if_neg ya] using cross xa hy ya e
  · simpa only [if_neg xa,if_pos ya] using (cross ya hx xa e.symm).symm
  · simpa only [if_neg xa,if_neg ya] using
      hf x (mem_sdiff.mpr ⟨hx,xa⟩) y (mem_sdiff.mpr ⟨hy,ya⟩) e

omit [Fintype V] in
/-- Recolour an arbitrary stable set with the spare label. The number of
boundary colours is then at most one plus the number of old labels on the uncovered boundary. -/
theorem paintStable (st : Stable G I) {f : V → Fin k}
    (hf : TihanySeparator.Proper G T f) {c : Fin k} (fresh : c ∉ T.image f)
    (S : Finset V) : ∃ g : V → Fin k, TihanySeparator.Proper G T g ∧
      (S.image g).card ≤ ((S \ I).image f).card + 1 := by
  let g := fun x => if x ∈ I then c else f x
  have outside {x : V} (hx : x ∈ T) : f x ≠ c :=
    fun eq => fresh (mem_image.mpr ⟨x,hx,eq⟩)
  refine ⟨g,?_,?_⟩
  · intro x hx y hy e
    by_cases xi : x ∈ I <;> by_cases yi : y ∈ I
    · exact False.elim (st _ xi _ yi e)
    · simpa only [g,if_pos xi,if_neg yi] using (outside hy).symm
    · simpa only [g,if_neg xi,if_pos yi] using outside hx
    · simpa only [g,if_neg xi,if_neg yi] using hf _ hx _ hy e
  · have sub : S.image g ⊆ insert c ((S \ I).image f) := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      by_cases xi : x ∈ I
      · simp [g,xi]
      · simp only [g,if_neg xi]
        exact mem_insert_of_mem (mem_image_of_mem f (mem_sdiff.mpr ⟨hx,xi⟩))
    exact (card_le_card sub).trans (card_insert_le _ _)

#print axioms seeAll
#print axioms paintStable

/-- A nonedge cannot join two distinct points whose labels are both
unique on the boundary. Recolouring that pair leaves only five labels. -/
theorem uniqueEdge (rank : rk G W = 8) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (lo : rk G A ≤ 2) {f : V → Fin 7} (hf : TihanySeparator.Proper G (W \ A) f)
    {c : Fin 7} (fresh : c ∉ (W \ A).image f)
    {x y : V} (xs : x ∈ W \ (A ∪ B)) (ys : y ∈ W \ (A ∪ B)) (ne : x ≠ y)
    (ux : ∀ z ∈ W \ (A ∪ B), f z = f x → z = x)
    (uy : ∀ z ∈ W \ (A ∪ B), f z = f y → z = y) : G.Adj x y := by
  let S := W \ (A ∪ B)
  have sx : S ⊆ W \ A := by
    intro z hz
    simp only [S,mem_sdiff,mem_union] at hz ⊢
    tauto
  have cx : c ≠ f x := fun e => fresh (mem_image.mpr ⟨x,sx xs,e.symm⟩)
  have cy : c ≠ f y := fun e => fresh (mem_image.mpr ⟨y,sx ys,e.symm⟩)
  have xy : f x ≠ f y := fun e => ne (uy x xs e)
  by_contra miss
  have st : Stable G {x,y} := by
    intro u hu v hv e
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact e.ne rfl
    · exact miss e
    · exact miss e.symm
    · exact e.ne rfl
  have inc : (S \ {x,y}).image f ⊆ univ \ {c,f x,f y} := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨zs,no⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at no ⊢
    exact fun h => h.elim (fun e => fresh (mem_image.mpr ⟨z,sx zs,e⟩))
      (fun e => no (e.imp (ux z zs) (uy z zs)))
  have top := card_le_card inc
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at top
  simp [cx,cy,xy] at top
  obtain ⟨g,hg,b⟩ := paintStable G st hf fresh S
  have lower : 6 ≤ (S.image g).card := sixUsed G rank anti lo hg
  omega

/-- A spare label would force a stable boundary neighbourhood of size
at least six. Recolour *all* of it, leaving at least five points outside it. -/
theorem largeBoundary (rank : rk G W = 8) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (lo : rk G A ≤ 2)
    (nt : ∀ r ∈ A, ∀ u ∈ W, ∀ v ∈ W, G.Adj r u → G.Adj r v → ¬ G.Adj u v)
    {f : V → Fin 7} (hf : TihanySeparator.Proper G (W \ A) f)
    {c : Fin 7} (fresh : c ∉ (W \ A).image f) :
    11 ≤ (W \ (A ∪ B)).card := by
  let S := W \ (A ∪ B)
  obtain ⟨r,ra,sub⟩ := seeAll G (by omega) anti lo hf fresh
  let I := nb G S r
  have size : 6 ≤ I.card := by
    have h := (card_le_card sub).trans card_image_le
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
    exact h
  have inside : I ⊆ S := fun _ h => ((nbMem G).mp h).1
  have st : Stable G I := by
    intro u hu v hv
    exact nt r ra u (mem_sdiff.mp (inside hu)).1 v (mem_sdiff.mp (inside hv)).1
      ((nbMem G).mp hu).2 ((nbMem G).mp hv).2
  obtain ⟨g,hg,b⟩ := paintStable G st hf fresh S
  have lower : 6 ≤ (S.image g).card := sixUsed G rank anti lo hg
  have high := lower.trans (b.trans (Nat.add_le_add_right card_image_le 1))
  rw [card_sdiff_of_subset inside] at high
  change 11 ≤ S.card
  omega

/-- No clique or criticality hypothesis is needed once triangles
touching A have been excluded. -/
theorem outside (rank : rk G W = 8) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (lo : rk G A ≤ 2) (sz : (W \ (A ∪ B)).card ≤ 10)
    (nt : ∀ r ∈ A, ∀ u ∈ W, ∀ v ∈ W, G.Adj r u → G.Adj r v → ¬ G.Adj u v) :
    7 ≤ rk G (W \ A) := by
  by_contra! small
  let c : Fin 7 := 0
  have fit : rk G (W \ A) ≤ ((univ : Finset (Fin 7)).erase c).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨f,hf,sub,_⟩ := paint G (by decide : 0 < 7) _ fit
  have fresh : c ∉ (W \ A).image f := fun m => notMem_erase _ _ (sub m)
  have big := largeBoundary G rank anti lo nt hf fresh
  omega

#print axioms uniqueEdge
#print axioms largeBoundary
#print axioms outside
end E628.Six
