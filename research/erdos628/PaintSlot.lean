import TransversalRank
import CoreLists
namespace E628.Trans78
open Finset E628.Block E628.Partners
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C D E I P Q R S U X Y : Finset V} {x y v w z : V}
open E628.Faces76
variable {c : V → Fin 5} {i : Fin 5}

omit [DecidableEq V] in
theorem peel (pc : TihanySeparator.Proper G X c)
    (e : ∀ v ∈ X, c v ≠ i) : rk G X ≤ 4 := by
  let g := Fin.val ∘ c
  have l : X.image c ⊆ univ.erase i := image_subset_iff.mpr fun v m =>
    mem_erase.mpr ⟨e v m,mem_univ _⟩
  have t : rk G X ≤ (X.image g).card :=
    (OMA.R_Erdos628_erdos_628_R2.color_minimum G X).2
      ⟨g,fun a h b k r q => pc _ h _ k r (Fin.ext q),rfl⟩
  unfold g at t
  rw [← image_image] at t
  exact (t.trans card_image_le).trans (by simpa using card_le_card l)

theorem ofReach (st : Stable G A) (pc : TihanySeparator.Proper G C c)
    (r : ∀ x ∈ S, Reach G C A c x z i) (n : S.Nonempty)
    (dis : Disjoint C A) :
    Slot G C (C ∪ A) S z (C.filter fun v => c v = i) := by
  obtain ⟨x,l⟩ := n
  choose f b k using (r x l).2
  let g := fun v => if t : v ∈ A.erase z then f v t else c v
  have ga (v) (m : v ∈ A.erase z) : g v = f v m := dif_pos m
  obtain ⟨p,h,u,w⟩ := paintLeaves G pc (fun _ a _ d => st _ (mem_erase.mp a).2 _ (mem_erase.mp d).2)
    (dis.mono_right (erase_subset z A))
    (r:=g) (fun v m => (ga v m).symm ▸ b v m)
  refine ⟨filter_subset _ _,?_,?_,peel G (i:=i) (TihanySeparator.restrict G h ?_) ?_⟩
  · intro a j v m e
    obtain ⟨d,t⟩ := mem_filter.mp j
    obtain ⟨o,s⟩ := mem_filter.mp m
    exact pc _ d _ o e (t.trans s.symm)
  · intro y q v m
    obtain ⟨d,t⟩ := mem_filter.mp m
    exact fun e => (allowed G).mp (r y q).1 v d e t.symm
  · intro v m
    obtain ⟨ne,j⟩ := mem_erase.mp (mem_sdiff.mp m).1
    exact (mem_union.mp j).elim (mem_union_left _) (fun t => mem_union_right _ (mem_erase.mpr ⟨ne,t⟩))
  · intro v m
    obtain ⟨a,d⟩ := mem_sdiff.mp m
    obtain ⟨ne,j⟩ := mem_erase.mp a
    rcases mem_union.mp j with t|t
    · rw [u v t]
      exact fun h => d (mem_filter.mpr ⟨t,h⟩)
    · have s := mem_erase.mpr ⟨ne,t⟩
      rw [w v s,ga v s]
      exact k v s

#print axioms peel
#print axioms ofReach
end E628.Trans78
