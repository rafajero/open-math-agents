import LinkOverlap
/- Erdős 628 P59. Rafael Jerônimo (@rafajero) with Codex. Auxiliary. -/
namespace E628.Link
open Finset E628.Block E628.Partners E628.Escape E628.ShortSide E628.PinnedEdge
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {R T A B H : Finset V} {u v z x y : V}

theorem pressure (h : System G H) (size : H.card ≤ 26)
    (xh : x ∈ H) (d : (nb G H x).card = 14) : Pressure G (nb G H x) := by
  intro y yx low
  let C := outside G H x y
  have yh := included G yx
  have t := three G h xh yx
  have l := h.large y yh
  have e := overlap G H x y
  have dy : (nb G H y).card = 14 := by omega
  have c : C.card = 3 := by unfold C; omega
  choose! g gm gn using h.miss x xh y yx
  have small (w) (hw : w ∈ C) : nb G C (g w) ⊆ C.erase w :=
    fun _ i => mem_erase.mpr ⟨fun i' => gn w hw (i' ▸ ((nbMem G).mp i).2),included G i⟩
  have full (w) (hw : w ∈ C) : nb G C (g w) = C.erase w := by
    refine eq_of_subset_of_card_le (small w hw) ?_
    rw [card_erase_of_mem hw,c]
    exact h.two x xh y yx _ (gm w hw)
  rw [← c]
  apply card_le_card_of_injOn g
  · intro w hw
    have z := gm w hw
    have zx := included G z
    have zy := (nbMem G).mpr ⟨included G zx,((nbMem G).mp z).2⟩
    have up := ceiling G (h.rich y yh) (h.thin y yh) (h.paint y yh) zy dy.le
    have lo := h.large _ (included G zx)
    have sub : nb G H (g w) ⊆ (nb G (nb G H x) (g w) ∪ nb G (nb G H y) (g w)) ∪
        C.erase w := by
      intro u hu
      obtain ⟨a,b⟩ := (nbMem G).mp hu
      by_cases i : u ∈ nb G H x
      · exact mem_union_left _ (mem_union_left _ ((nbMem G).mpr ⟨i,b⟩))
      by_cases j : u ∈ nb G H y
      · exact mem_union_left _ (mem_union_right _ ((nbMem G).mpr ⟨j,b⟩))
      have k : u ∈ C := mem_sdiff.mpr ⟨a,fun i' => (mem_union.mp i').elim i j⟩
      exact mem_union_right _ (small w hw ((nbMem G).mpr ⟨k,b⟩))
    have r := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl))
    rw [card_erase_of_mem (show w ∈ C from hw)] at r
    exact mem_filter.mpr ⟨z,by omega⟩
  intro w hw t' ht' eq
  by_contra ne
  have m : w ∈ C.erase t' := mem_erase.mpr ⟨ne,hw⟩
  rw [← full t' ht',← eq] at m
  exact gn w hw ((nbMem G).mp m).2

theorem twentySeven (h : System G H) (ne : H.Nonempty) : 27 ≤ H.card := by
  by_contra! bad
  obtain ⟨x,xh,d⟩ := minimum G h (by omega) ne
  exact impossible G (h.rich x xh) (h.thin x xh) (h.paint x xh)
    (pressure G h (by omega) xh d) d

#print axioms pressure
#print axioms twentySeven
end E628.Link
