import CrossFixed
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

/-- Minimum size of a vertex cover on T, via its stable complement. -/
noncomputable def cost (T : Finset V) : ℕ := by
  classical
  exact T.card - (T.powerset.filter (Stable G)).sup Finset.card

omit [DecidableEq V] in
theorem price (sub : I ⊆ T) (st : Stable G I) : cost G T + I.card ≤ T.card := by
  classical
  have member : I ∈ T.powerset.filter (Stable G) := mem_filter.mpr ⟨mem_powerset.mpr sub,st⟩
  have bound := Finset.le_sup (f:=Finset.card) member
  have card := card_le_card sub
  unfold cost
  omega

theorem monotone (ab : A ⊆ B) : cost G A ≤ cost G B := by
  classical
  have h : (B.powerset.filter (Stable G)).sup Finset.card + cost G A ≤ B.card := by
    have le : cost G A ≤ B.card := (Nat.sub_le _ _).trans (card_le_card ab)
    suffices s : (B.powerset.filter (Stable G)).sup Finset.card ≤ B.card - cost G A by omega
    apply Finset.sup_le_iff.mpr
    intro t ht
    obtain ⟨m,st⟩ := mem_filter.mp ht
    have sub := mem_powerset.mp m
    have e := price G (show t ∩ A ⊆ A from inter_subset_right)
      (fun _ i _ j => st _ (mem_inter.mp i).1 _ (mem_inter.mp j).1)
    have z := card_le_card (union_subset sub ab)
    have c := card_union_add_card_inter t A
    omega
  unfold cost at *
  omega

/-- Both endpoints pay their own forbidden classes. On the intersection
of their remaining choices they must also pay for a vertex cover. -/
theorem account (xa : A ⊆ C) (yb : B ⊆ D) (st : Stable G (A ∩ B)) :
    A.card + B.card + cost G (C ∩ D) ≤ C.card + D.card := by
  have p := price G (show A ∩ B ⊆ C ∩ D from inter_subset_inter xa yb) st
  have b := card_le_card (union_subset_union xa yb)
  have l := card_union_add_card_inter A B
  have r := card_union_add_card_inter C D
  omega

variable [Fintype V]

theorem bill (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (aw : a ∈ W) (jw : J ⊆ W) (rj : R ⊆ J) (ar : R ⊆ nb G W a)
    (fam : Family G J R F) (hy : y ∈ J \ R) (hz : z ∈ J \ R)
    (ay : G.Adj a y) (az : G.Adj a z) (yz : G.Adj y z) :
    (nb G R y).card + (nb G R z).card + cost G (room R F y ∩ room R F z)
      ≤ (room R F y).card + (room R F z).card :=
  account G (supports G fam rj hy) (supports G fam rj hz)
    (independent G cap aw (jw (mem_sdiff.mp hy).1) (jw (mem_sdiff.mp hz).1) ay az yz ar)

theorem total (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (aw : a ∈ W) (jw : J ⊆ W) (rj : R ⊆ J) (ar : R ⊆ nb G W a)
    (fam : Family G J R F) (dy : D ⊆ J \ R) (da : D ⊆ nb G W a)
    (w : V → V → ℕ) :
    ∑ y ∈ D, ∑ z ∈ nb G D y, w y z *
      ((nb G R y).card + (nb G R z).card + cost G (room R F y ∩ room R F z))
    ≤ ∑ y ∈ D, ∑ z ∈ nb G D y, w y z * ((room R F y).card + (room R F z).card) := by
  apply sum_le_sum
  intro y yd
  apply sum_le_sum
  intro z i
  obtain ⟨zd,yz⟩ := (nbMem G).mp i
  exact Nat.mul_le_mul_left _ (bill G cap aw jw rj ar fam (dy yd) (dy zd)
    ((nbMem G).mp (da yd)).2 ((nbMem G).mp (da zd)).2 yz)

#print axioms price
#print axioms monotone
#print axioms account
#print axioms bill
#print axioms total
end E628.Cross
