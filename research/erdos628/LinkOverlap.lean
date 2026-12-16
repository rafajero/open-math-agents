import LinkBudget
/- Erdős 628 P59. Rafael Jerônimo (@rafajero) with Codex. Auxiliary. -/
namespace E628.Link
open Finset E628.Block E628.Partners E628.Escape E628.ShortSide E628.PinnedEdge
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {R T A B H : Finset V} {u v z x y : V}

noncomputable def outside (H : Finset V) (x y : V) := H \ (nb G H x ∪ nb G H y)

structure System (H : Finset V) : Prop where
  large : ∀ x ∈ H, 14 ≤ (nb G H x).card
  rich : ∀ x ∈ H, Rich G (nb G H x) 6
  thin : ∀ x ∈ H, Thin G (nb G H x)
  paint : ∀ x ∈ H, Paint G (nb G H x)
  two : ∀ x ∈ H, ∀ y ∈ nb G H x, ∀ z ∈ nb G (nb G H x) y,
    2 ≤ (nb G (outside G H x y) z).card
  miss : ∀ x ∈ H, ∀ y ∈ nb G H x, ∀ w ∈ outside G H x y,
    ∃ z ∈ nb G (nb G H x) y, ¬ G.Adj z w

theorem overlap (H : Finset V) (x y : V) :
    (outside G H x y).card + (nb G H x).card + (nb G H y).card =
      H.card + (nb G (nb G H x) y).card := by
  have e : nb G (nb G H x) y = nb G H x ∩ nb G H y := by
    ext z; simp only [mem_inter,nbMem];tauto
  have t := card_union_add_card_inter (nb G H x) (nb G H y)
  have s := card_sdiff_add_card_eq_card (union_subset (included G (R:=H) (u:=x))
    (included G (R:=H) (u:=y)))
  rw [e,outside];omega

theorem three (h : System G H) (xh : x ∈ H) (yx : y ∈ nb G H x) :
    3 ≤ (outside G H x y).card := by
  have d := (h.rich x xh y yx).1
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (nb G (nb G H x) y).card by omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nb G (outside G H x y) z).card from
    lt_of_lt_of_le (by decide) (h.two x xh y yx z hz))
  obtain ⟨t,ht,tw⟩ := h.miss x xh y yx w (included G hw)
  have b : nb G (outside G H x y) t ⊆ (outside G H x y).erase w :=
    fun _ i => mem_erase.mpr ⟨fun e => tw (e ▸ ((nbMem G).mp i).2),included G i⟩
  have k := (h.two x xh y yx t ht).trans (card_le_card b)
  rw [card_erase_of_mem (included G hw)] at k
  omega

theorem minimum (h : System G H) (size : H.card ≤ 26) (ne : H.Nonempty) :
    ∃ x ∈ H, (nb G H x).card = 14 := by
  obtain ⟨x,xh,m⟩ := exists_min_image H (fun t => (nb G H t).card) ne
  have d := h.large x xh
  have r := h.rich x xh
  have thin := h.thin x xh
  obtain ⟨y,yx⟩ := card_pos.mp (show 0 < (nb G H x).card by omega)
  obtain ⟨z,zx,yz,_⟩ := anotherNeighbor G (by decide : 3 ≤ 6) r yx y
  have sub := union_subset (included G (R:=nb G H x) (u:=y)) (included G (R:=nb G H x) (u:=z))
  have b := pairCost G (by decide : 3 ≤ 6) r thin yx zx yz
    (T:=outside G (nb G H x) y z) (by
      intro p pr a c
      exact mem_sdiff.mpr ⟨pr,fun i => (mem_union.mp i).elim
        (fun q => a ((nbMem G).mp q).2) (fun q => c ((nbMem G).mp q).2)⟩)
  rw [outside,card_sdiff_of_subset sub,card_union_of_disjoint (apart G thin yx zx yz)] at b
  change 2 ≤ _ at b
  have my := m y (included G yx)
  have mz := m z (included G zx)
  have ty := three G h xh yx
  have tz := three G h xh zx
  have ey := overlap G H x y
  have ez := overlap G H x z
  exact ⟨x,xh,by omega⟩

#print axioms overlap
#print axioms three
#print axioms minimum
end E628.Link
