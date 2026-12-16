import CrossLabels
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

open E628.SameRow
variable [Fintype V] {Q U : Finset V} {s t : ℕ} {g h : V → ℕ}

/-- No vertex of the comparison domain can complete a t-clique there. -/
theorem beyond (cap : ∀ D ⊆ Q, G.IsClique (D : Set V) → D.card ≤ t)
    (tq : T ⊆ Q) (cl : G.IsClique (T : Set V)) (size : T.card = t) :
    common G W T ⊆ W \ Q := by
  intro x hx
  obtain ⟨xw,xt⟩ := mem_sdiff.mp ((commonMem G).mp hx).1
  refine mem_sdiff.mpr ⟨xw,fun xq => ?_⟩
  have l := cap _ (insert_subset xq tq) (cliqueAdd G cl hx)
  rw [card_insert_of_notMem xt,size] at l
  omega

/-- Moving the deleted clique by q vertices forces at least q mergers
on the old common neighbourhood. -/
theorem loss (qw : Q ⊆ W) (tq : T ⊆ Q) (uq : U ⊆ Q)
    (cl : G.IsClique (T : Set V)) (out : common G W T ⊆ W \ Q)
    (hg : Proper G (W \ U) g) (sz : ((W \ U).image g).card ≤ s) :
    ((common G W T).image g).card + (T \ U).card ≤ s := by
  have sub := out.trans (sdiff_subset_sdiff (Subset.refl _) uq)
  have inc := sdiff_subset_sdiff (tq.trans qw) (Subset.refl U)
  have c : G.IsClique (↑(T \ U) : Set V) := fun _ i _ j => cl (mem_sdiff.mp i).1 (mem_sdiff.mp j).1
  have low : rk G (T \ U) ≤ ((T \ U).image g).card :=
    (OMA.R_Erdos628_erdos_628_R2.color_minimum G _).2
      ⟨g,fun _ i _ j => hg _ (inc i) _ (inc j),rfl⟩
  rw [clRank G c] at low
  have dis : Disjoint ((common G W T).image g) ((T \ U).image g) := by
    apply disjoint_left.mpr
    intro i h k
    obtain ⟨x,hx,ex⟩ := mem_image.mp h
    obtain ⟨y,hy,ey⟩ := mem_image.mp k
    exact hg x (sub hx) y (inc hy) (((commonMem G).mp hx).2 y (mem_sdiff.mp hy).1)
      (ex.trans ey.symm)
  have b := (card_le_card (union_subset (image_subset_image (f:=g) sub)
    (image_subset_image (f:=g) inc))).trans sz
  rw [card_union_of_disjoint dis] at b
  omega

omit [Fintype V] in
theorem traceBound (tr : trace D g = trace D h) (id' : I ⊆ D) :
    (I.image h).card ≤ (I.image g).card := by
  by_cases e : (I.image h).Nonempty
  · obtain ⟨B,bi,m,im⟩ := Ink.select e
    have inj := card_image_iff.mp (show (B.image h).card = B.card by rw [m,im])
    have n : Set.InjOn g (↑B : Set V) := fun _ i _ j a =>
      inj i j (transport tr (id' (bi i)) (id' (bi j)) a)
    rw [← m,← card_image_iff.mpr n]
    exact card_le_card (image_subset_image bi)
  rw [not_nonempty_iff_eq_empty.mp e,card_empty]
  omega

#print axioms beyond
#print axioms loss
#print axioms traceBound
end E628.Cross
