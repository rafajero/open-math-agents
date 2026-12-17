import FaceTest
import ChainOutside
namespace E628.Trans78
open Finset E628.Block E628.Partners
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C D E I P Q R S U X Y : Finset V} {x y v w z : V}
open E628.Faces76 E628.Cross E628.Mixed E628.Plateau E628.Global
variable {h : V} {T : Finset V}
variable (d : Frame G W Q A C)
include d
theorem rootSlot (m : z ∈ A) (a : Slot G C (C ∪ A) {x} z D)
    (silent : ∀ v ∈ D, ¬ G.Adj z v) :
    ∃ g : V → ℕ, E628.Block.Proper G (W \ Q) g ∧ ((W \ Q).image g).card ≤ 5 ∧
      ∀ v ∈ W \ Q, g v = g z ↔ v ∈ insert z D := by
  obtain ⟨c,p,e,r⟩ := buildPaint G a d.dj m
  have fill (y) (t : y ∈ A) : ∃ j ∈ avail G C c y, j = 0 ↔ y = z := by
    by_cases u : y = z
    · subst y
      exact ⟨0,(allowed G).mpr fun v b edge f => silent v
        (e ▸ mem_filter.mpr ⟨b,f.symm⟩) edge,by simp⟩
    obtain ⟨j,b,k⟩ := (r x (mem_singleton_self _)).2 y (mem_erase.mpr ⟨u,t⟩)
    exact ⟨j,b,by simp [k,u]⟩
  choose! f l n using fill
  obtain ⟨u,b,hc,ha⟩ := paintLeaves G p d.st d.dj l
  rw [d.cut] at b
  refine ⟨Fin.val ∘ u,fun _ s _ t h i => b _ s _ t h (Fin.ext i),?_,?_⟩
  · rw [← image_image]
    exact card_image_le.trans (by simpa using card_le_univ ((W \ Q).image u))
  · intro v t
    change (u v).val = (u z).val ↔ _
    rw [Fin.val_inj,ha z m,(n z m).mpr rfl,mem_insert]
    rw [← d.cut] at t
    rcases mem_union.mp t with j|j
    · have ne : v ≠ z := fun q => disjoint_left.mp d.dj j (q.symm ▸ m)
      rw [hc v j,← e,mem_filter];simp [ne,j]
    · have out : v ∉ D := fun k => disjoint_left.mp d.dj (a.1 k) j
      rw [ha v j,n v j];simp [out]

theorem blockedByOverlap (cap : ∀ B ⊆ W, G.IsClique (B : Set V) → B.card ≤ 4)
    (hc : h ∈ common G W Q) (m : z ∈ A) (a : Slot G C (C ∪ A) {x} z D)
    (s : T ⊆ W) (l : G.IsClique (T : Set V)) (t : x ∈ T) (q : x ∈ Q)
    (o : z ∉ T) (b : z ∉ common G W T)
    (tight : ∀ B ∈ pins G W Q h, z ∈ B →
      (T \ Q).card = (B \ common G W T).card) : ∃ v ∈ D, G.Adj z v := by
  by_contra! nn
  obtain ⟨g,p,k,e⟩ := rootSlot G d m a nn
  obtain ⟨B,w,i,f⟩ := repin G d.rank cap d.tri hc p k
  have az : z ∈ common G W Q := d.whole ▸ m
  have col : g z ∈ B.image g := by
    rw [w.full]
    exact mem_image_of_mem _ ((commonMem G).mp az).1
  obtain ⟨y,j,r⟩ := mem_image.mp col
  have ya : y ∈ A := by rw [d.whole];exact w.inside j
  have yz := (mem_insert.mp ((e y ((commonMem G).mp (w.inside j)).1).mp r)).resolve_right
    (fun v => disjoint_left.mp d.dj (a.1 v) ya)
  subst y
  obtain ⟨v,⟨u,hv⟩,_⟩ := E628.Tight77.partner G w s l
    (tight B (mem_filter.mpr ⟨f,i⟩) j) (mem_sdiff.mpr ⟨j,b⟩)
  obtain ⟨vt,vq⟩ := mem_sdiff.mp u
  have vd := (mem_insert.mp ((e v (mem_sdiff.mpr ⟨s vt,vq⟩)).mp hv)).resolve_left
    (fun y => o (y ▸ vt))
  exact a.2.2.1 _ (mem_singleton_self _) _ vd (l t vt fun y => vq (y ▸ q))

#print axioms rootSlot
#print axioms blockedByOverlap
end E628.Trans78
