import SyncMass
/- Erdős 628 P61. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Sync
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

/-- If at most seven vertices are outside the neighbourhood of z,
every edge there must meet s, for any s adjacent to a second neighbour t. -/
theorem star (h : Rich G R 6) (thin : Thin G R)
    (zr : z ∈ R) (small : (R \ nb G R z).card ≤ 7)
    (tr : a ∈ R) (touch : (nb G R a ∩ nb G R z).Nonempty)
    (ab : G.Adj a b) (bt : b ∈ R \ nb G R z)
    (xt : x ∈ R \ nb G R z) (yt : y ∈ R \ nb G R z)
    (xy : G.Adj x y) : x = b ∨ y = b := by
  classical
  let S := nb G R a ∩ nb G R z
  let T := (R \ nb G R z).erase b
  have big : 4 ≤ S.card := reach G h thin zr small tr touch
  have sub (w) (i : w ∈ S) : nb G R w ⊆ T := by
    obtain ⟨wa,wz⟩ := mem_inter.mp i
    obtain ⟨wr,zw⟩ := (nbMem G).mp wz
    intro p hp
    exact mem_erase.mpr ⟨fun e => thin a tr w wr b (mem_sdiff.mp bt).1
      ((nbMem G).mp wa).2 ab (e ▸ ((nbMem G).mp hp).2),mem_sdiff.mpr
        ⟨included G hp,fun k => disjoint_left.mp (apart G thin zr wr zw) k hp⟩⟩
  have one (p) (pt : p ∈ T) : (S.filter fun w => ¬ G.Adj w p).card ≤ 1 := by
    have bound : (T.erase p).card ≤ 5 := by
      rw [card_erase_of_mem pt];unfold T;rw [card_erase_of_mem bt];omega
    have go (w) (i : w ∈ S.filter fun w => ¬ G.Adj w p) : nb G R w ⊆ T.erase p := by
      obtain ⟨ws,np⟩ := mem_filter.mp i
      exact fun _ k => mem_erase.mpr ⟨fun e => np (e ▸ ((nbMem G).mp k).2),sub w ws k⟩
    exact card_le_one.mpr fun w i v j => ShortSide.unique G h
      (included G (mem_inter.mp (mem_filter.mp i).1).1)
      (included G (mem_inter.mp (mem_filter.mp j).1).1) (go w i) (go v j) bound
  by_contra! no
  have sx := one x (mem_erase.mpr ⟨no.1,xt⟩)
  have sy := one y (mem_erase.mpr ⟨no.2,yt⟩)
  have cover : S ⊆ (S.filter fun w => ¬ G.Adj w x) ∪ (S.filter fun w => ¬ G.Adj w y) := by
    intro w i
    by_cases e : G.Adj w x
    · exact mem_union_right _ (mem_filter.mpr ⟨i,fun l =>
        thin w (included G (mem_inter.mp i).1) x (mem_sdiff.mp xt).1 y
          (mem_sdiff.mp yt).1 e l xy⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨i,e⟩)
  have := (card_le_card cover).trans (card_union_le _ _)
  omega

#print axioms star
end E628.Sync
