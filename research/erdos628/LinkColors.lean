import LinkParts
/- Erdős 628 P59. Rafael Jerônimo (@rafajero) with Codex. Auxiliary. -/
namespace E628.Link
open Finset E628.Block E628.Partners E628.Escape E628.ShortSide E628.PinnedEdge
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {R T A B H : Finset V} {u v z x y : V}

variable {X Y : Finset V} {f : V → Fin 5}

theorem freeClass (h : Rich G R 6) (ar : A ⊆ R) (br : B ⊆ R)
    (sa : A.card = 7) (sb : B.card = 7)
    (ab : ∀ a ∈ A, nb G R a ⊆ B) (ba : ∀ b ∈ B, nb G R b ⊆ A)
    (xa : X ⊆ A) (yb : Y ⊆ B) (ne : Y.Nonempty) (small : Y.card ≤ 3)
    (cross : ∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b) : X.card + Y.card ≤ 3 := by
  obtain ⟨t,ty⟩ := ne
  have lim : nb G R t ⊆ A \ X := by
    intro a ha
    exact mem_sdiff.mpr ⟨ba t (yb ty) ha,fun i => cross a i t ty ((nbMem G).mp ha).2.symm⟩
  have d := ((h t (br (yb ty))).1).trans (card_le_card lim)
  rw [card_sdiff_of_subset xa] at d
  have go : ∀ a ∈ X, nb G R a ⊆ B \ Y := by
    intro a i b hb
    exact mem_sdiff.mpr ⟨ab a (xa i) hb,fun j => cross a i b j ((nbMem G).mp hb).2⟩
  by_cases e : 2 ≤ Y.card
  · have m : X.card ≤ 1 := card_le_one.mpr (by
      intro a ha b hb
      exact ShortSide.unique G h (ar (xa ha)) (ar (xa hb)) (go a ha) (go b hb)
        (by rw [card_sdiff_of_subset yb];omega))
    by_cases u : X.Nonempty
    · obtain ⟨a,i⟩ := u
      have l := ((h a (ar (xa i))).1).trans (card_le_card (go a i))
      rw [card_sdiff_of_subset yb] at l
      omega
    rw [not_nonempty_iff_eq_empty.mp u,card_empty];omega
  omega

/-- Each high neighbour is paired with a unique opposite vertex
in its colour class. -/
theorem tightClass (h : Rich G R 6) (ar : A ⊆ R) (br : B ⊆ R)
    (sa : A.card = 7) (sb : B.card = 7) (ba : ∀ b ∈ B, nb G R b ⊆ A)
    (zb : z ∉ B) (hf : TihanySeparator.Proper G (R.erase z) f)
    (all : ∀ i, ∃ x ∈ R, G.Adj z x ∧ f x = i)
    (az : nb G R z ⊆ B) (tb : u ∈ B) (zt : G.Adj z u)
    (big : 6 ≤ (nb G R u).card) :
    ((A.erase z).filter fun a => f a = f u).card ≤ 1 ∧
    (B.filter fun b => f b = f u).card ≤ 1 := by
  obtain ⟨w,wa,uw⟩ := absent G h br (by omega : 1 < B.card) ba tb
  have wz : w ≠ z := fun e => uw (e.symm ▸ zt.symm)
  have eq : nb G R u = A.erase w := eq_of_subset_of_card_le
    (fun x i => mem_erase.mpr ⟨fun e => uw (e ▸ ((nbMem G).mp i).2),ba u tb i⟩)
    (by rw [card_erase_of_mem wa,sa];omega)
  have only : ∀ b ∈ B, ¬ G.Adj b w → b = u := by
    intro b hb n
    exact anti G h (br hb) (br tb) (by
      rw [eq]
      exact fun t i => mem_erase.mpr ⟨fun e => n (e ▸ ((nbMem G).mp i).2),ba b hb i⟩)
  have opp : ∀ b ∈ B, f b = f w → b = u := fun b hb e => only b hb
    (fun k => hf b (mem_erase.mpr ⟨fun q => zb (q ▸ hb),br hb⟩)
      w (mem_erase.mpr ⟨wz,ar wa⟩) k e)
  obtain ⟨x,xr,zx,fx⟩ := all (f w)
  have fu : f u = f w := (congrArg f (opp x (az ((nbMem G).mpr ⟨xr,zx⟩)) fx)).symm.trans fx
  constructor
  · apply card_le_one.mpr
    have row : ∀ a ∈ (A.erase z).filter (fun a => f a = f u), a = w := by
      intro a i
      obtain ⟨ha,e⟩ := mem_filter.mp i
      obtain ⟨n,aa⟩ := mem_erase.mp ha
      by_contra aw
      have ua := (nbMem G).mp (show a ∈ nb G R u by rw [eq];exact mem_erase.mpr ⟨aw,aa⟩)
      exact hf a (mem_erase.mpr ⟨n,ar aa⟩) u (mem_erase.mpr ⟨zt.ne.symm,br tb⟩) ua.2.symm e
    exact fun a i b j => (row a i).trans (row b j).symm
  · apply card_le_one.mpr
    intro a i b j
    exact (opp a (mem_filter.mp i).1 ((mem_filter.mp i).2.trans fu)).trans
      (opp b (mem_filter.mp j).1 ((mem_filter.mp j).2.trans fu)).symm

#print axioms freeClass
#print axioms tightClass
end E628.Link
