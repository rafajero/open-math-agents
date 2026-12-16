import TurnLeaves
/- Erdős 628, P63. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Turn
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

theorem gap (h : Hit G W K u T) (j : Hit G W K u U) (ak : a ∈ K)
    (at' : a ∈ T) (au : a ∈ U)
    (n : T ≠ U) (st : ∀ x ∈ T \ U, ∀ y ∈ U \ T, ¬ G.Adj x y)
    (zt : z ∈ common G W T) (vu : v ∈ common G W U) (ne : z ≠ v) :
    2 ≤ (rotate K T z \ rotate K U v).card ∧ 2 ≤ (T \ rotate K U v).card := by
  obtain ⟨x,i⟩ : (T \ U).Nonempty := by
    by_contra! no
    exact n (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp no)
      (by rw [h.1.2.2,j.1.2.2]))
  obtain ⟨y,k⟩ : (U \ T).Nonempty := by
    by_contra! no
    exact n (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp no)
      (by rw [h.1.2.2,j.1.2.2])).symm
  obtain ⟨p,q,b,m⟩ := mark G h
  obtain ⟨xt,xu⟩ := mem_sdiff.mp i
  have xk : x ∉ K := fun ik => xu
    ((((coord G m).2.2 x xt ik).trans ((coord G m).2.2 a at' ak).symm).symm ▸ au)
  have xv : x ≠ v := fun e => st _ i _ k (e.symm ▸
    ((commonMem G).mp vu).2 _ (mem_sdiff.mp k).1)
  have zu : z ∉ U := by
    intro m
    have c := (commonMem G).mp zt
    exact st _ i _ (mem_sdiff.mpr ⟨m,(mem_sdiff.mp c.1).2⟩) (c.2 _ xt).symm
  have xq : x ∉ rotate K U v := fun r => xu
    (mem_sdiff.mp ((mem_insert.mp r).resolve_left xv)).1
  have zq : z ∉ rotate K U v := fun r => zu
    (mem_sdiff.mp ((mem_insert.mp r).resolve_left ne)).1
  have aq : a ∉ rotate K U v := fun r => (mem_sdiff.mp ((mem_insert.mp r).resolve_left
    (((commonMem G).mp vu).2 a au).ne.symm)).2 ak
  have d : ∀ {A : Finset V} {w : V}, x ∈ A → w ∈ A → w ≠ x → 2 ≤ A.card := by
    intro A w ix iw wx
    have l := card_le_card (insert_subset iw (singleton_subset_iff.mpr ix))
    rwa [card_pair wx] at l
  exact ⟨d (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨xt,xk⟩),xq⟩)
    (mem_sdiff.mpr ⟨mem_insert_self _ _,zq⟩) (((commonMem G).mp zt).2 x xt).ne,
    d (mem_sdiff.mpr ⟨xt,xq⟩) (mem_sdiff.mpr ⟨at',aq⟩)
      (fun e => xk (e ▸ ak))⟩

#print axioms gap
end E628.Turn
