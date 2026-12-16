import TurnLift
/- Erdős 628, P63. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Turn
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}

/-- Fourteen-point link. A vertex of degree five has a non-neighbour
of degree five. No assumption of regularity or bipartiteness. -/
theorem remoteLow (h : Rich G R 6) (thin : Thin G R) (n : R.card = 14)
    (yr : y ∈ R) (d : (nb G R y).card = 5) :
    ∃ v ∈ R, v ≠ y ∧ ¬ G.Adj y v ∧ (nb G R v).card = 5 := by
  by_contra! no
  let A := nb G R y
  let B := (R \ A).erase y
  have ar : A ⊆ R := included G
  have yr' : y ∈ R \ A := mem_sdiff.mpr ⟨yr,fun i => ((nbMem G).mp i).2.ne rfl⟩
  have bn : B.card = 8 := by
    unfold B
    rw [card_erase_of_mem yr',card_sdiff_of_subset ar,n]
    change 14 - (nb G R y).card - 1 = 8
    rw [d]
  have br : B ⊆ R := (erase_subset _ _).trans sdiff_subset
  have hi (t) (i : t ∈ B) : (nb G R t).card = 6 := by
    have l := (h t (br i)).1
    have r := Sync.eight G h thin (br i) n.ge
    have ne := no t (br i) (mem_erase.mp i).1 (fun e =>
      (mem_sdiff.mp (mem_erase.mp i).2).2 ((nbMem G).mpr ⟨br i,e⟩))
    omega
  have touch (t) (i : t ∈ B) (m : (nb G R t ∩ A).Nonempty) :
      3 ≤ (nb G R t ∩ A).card := by
    have e : (R \ nb G R t).card = 8 := by
      rw [card_sdiff_of_subset (included G),n,hi t i]
    rw [inter_comm]
    exact (Link.touches G h thin (br i) e yr (by rwa [inter_comm])).1
  obtain ⟨x,xr,yx,_⟩ := anotherNeighbor G (by decide : 3 ≤ 6) h yr y
  obtain ⟨z,zr,xz,zy⟩ := anotherNeighbor G (by decide : 3 ≤ 6) h xr y
  have zb : z ∈ B := mem_erase.mpr ⟨zy,mem_sdiff.mpr ⟨zr,fun i =>
    thin x xr y yr z zr yx.symm xz ((nbMem G).mp i).2⟩⟩
  have hit := touch z zb ⟨x,mem_inter.mpr ⟨(nbMem G).mpr ⟨xr,xz.symm⟩,
    (nbMem G).mpr ⟨xr,yx⟩⟩⟩
  let L := nb G R z \ A
  have large : 2 ≤ L.card := by
    obtain ⟨w,wa,zw⟩ := (h y yr).2 z zr zy
    have sub : nb G R z ∩ A ⊆ A.erase w := by
      intro t i
      exact mem_erase.mpr ⟨fun e => zw (e ▸ ((nbMem G).mp (mem_inter.mp i).1).2),
        (mem_inter.mp i).2⟩
    have s := card_le_card sub
    rw [card_erase_of_mem (show w ∈ A from wa)] at s
    have q := card_sdiff_add_card_inter (nb G R z) A
    have b := hi z zb
    change A.card = 5 at d
    unfold L
    omega
  have lb : L ⊆ B := by
    intro t i
    obtain ⟨p,q⟩ := mem_sdiff.mp i
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp (mem_erase.mp zb).2).2
      ((nbMem G).mpr ⟨zr,(e ▸ ((nbMem G).mp p).2 : G.Adj z y).symm⟩),
      mem_sdiff.mpr ⟨included G p,q⟩⟩
  have small : (B \ L).card ≤ 6 := by rw [card_sdiff_of_subset lb,bn];omega
  have sub : ∀ w ∈ L, nb G R w ⊆ B \ L := by
    intro w l t i
    have wt := ((nbMem G).mp i).2
    have zw := ((nbMem G).mp (mem_sdiff.mp l).1).2
    have tr := included G i
    have ty : t ≠ y := fun e => (mem_sdiff.mp l).2
      ((nbMem G).mpr ⟨br (lb l),(e ▸ wt : G.Adj w y).symm⟩)
    have ta : t ∉ A := by
      intro m
      have b := touch w (lb l) ⟨t,mem_inter.mpr ⟨i,m⟩⟩
      have dis : Disjoint (nb G R z ∩ A) (nb G R w ∩ A) :=
        (ShortSide.apart G thin zr (br (lb l)) zw).mono inter_subset_left inter_subset_left
      have c := card_le_card (union_subset
        (show nb G R z ∩ A ⊆ A from inter_subset_right)
        (show nb G R w ∩ A ⊆ A from inter_subset_right))
      rw [card_union_of_disjoint dis] at c
      change A.card = 5 at d
      omega
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ty,mem_sdiff.mpr ⟨tr,ta⟩⟩,fun e =>
      thin z zr w (br (lb l)) t tr zw ((nbMem G).mp (mem_sdiff.mp e).1).2 wt⟩
  have b := Link.oneHigh G h (lb.trans br) small sub
  have s : L ⊆ Link.high G R L := fun t i => mem_filter.mpr ⟨i,(hi t (lb i)).ge⟩
  have bad := (card_le_card s).trans b
  omega

#print axioms remoteLow
end E628.Turn
