import Peel
import EqualEdge

/-!
# A complete bipartite subgraph forced by a tight charged tree
LKS-19, @rafajero with Codex, following Root.md §4.
-/
open SimpleGraph Erdos548 Finset LKS_H2 LKS.Moving
namespace LKS.Boundary
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {U : Type} [Fintype U] [DecidableEq U] {n : ℕ}

/-- If there is a positive demand at a terminal vertex, a high vertex
with a high neighbor can see only one type of low neighborhood. -/
theorem common (F : SimpleGraph U) (tree : F.IsTree) (R : Finset U)
    (part : ∀ x y, F.Adj x y → (x ∈ R ↔ y ∉ R)) (two : 3 ≤ Fintype.card U)
    (hC : 2 ≤ Rᶜ.card) (r s : U) (hr : r ∈ R) (adj : F.Adj r s)
    (tip : ∀ z, F.Adj s z → z=r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (t : U → ℕ)
    (zero : ∀ i ∈ R, t i = 0)
    (eq : (∑ x ∈ H, G.degree x) =
      (Rᶜ.card-1)*H.card + (R.card-1)*n + (∑ i,t i)*Hᶜ.card)
    (fail : ¬ Charged.valid F R G H univ Hᶜ t) (pos : 0 < t s)
    (x : Fin n) (hx : x ∈ H) (w : Fin n) (hw : w ∈ H) (xw : G.Adj x w) :
    ∀ y ∈ Hᶜ, G.Adj x y → ∀ z ∈ Hᶜ, G.Adj x z → ∀ v ∈ H, G.Adj y v → G.Adj z v := by
  classical
  let A : Set U := {s}ᶜ
  let B : Set U := Aᶜ ∪ {r}
  let a : B := ⟨r,Or.inr rfl⟩
  let b : B := ⟨s,by simp [B,A]⟩
  let c : B → Bool := fun i => decide (i.val ∈ R)
  let d : B → ℕ := fun i => t i.val
  have e : (F.induce B).Adj a b := adj
  have nr := (part r s adj).mp hr
  have cr : c a = true := by simp [c,a,hr]
  have cs : c b = false := by simp [c,b,nr]
  have size : Fintype.card B = 2 := by
    have uv : (univ : Finset B) = {a,b} := by
      ext i
      have hi : i.val = r ∨ i.val = s := by simpa [B,A] using i.property
      simp only [mem_univ,mem_insert,mem_singleton,true_iff]
      exact hi.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
    rw [← card_univ,uv,card_pair e.ne]
  let l : List (Fin n) := univ.toList
  have hl : l.Nodup := nodup_toList _
  have hall (y) : y ∈ l := by simp [l]
  have bound := forced F tree R part two hC r s hr adj tip G H t zero eq fail l hl hall
  exact EqualEdge.twins (F.induce B) a b e size c cr cs G H d (zero r hr) pos l hl hall
    bound x hx w hw xw

/-- A family of identical low neighborhoods around a high vertex
produces the two disjoint sides needed by the embedding argument. -/
theorem block {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {H : Finset (Fin n)}
    (hn : 1 ≤ n) (bal : Hᶜ.card = H.card)
    (inside : ∀ x ∈ H, 1 ≤ degIn G H x)
    {b : ℕ} (cross : ∀ y ∈ Hᶜ, b+1 ≤ degIn G H y)
    (same : ∀ x ∈ H, ∀ w ∈ H, G.Adj x w →
      ∀ y ∈ Hᶜ, G.Adj x y → ∀ z ∈ Hᶜ, G.Adj x z → ∀ v ∈ H, G.Adj y v → G.Adj z v) :
    ∃ X Y : Finset (Fin n), X ⊆ H ∧ Y ⊆ Hᶜ ∧ b+1 ≤ X.card ∧ b+1 ≤ Y.card ∧
      ∀ v ∈ X, ∀ y ∈ Y, G.Adj v y := by
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have existsX : ∃ x ∈ H, b+1 ≤ degIn G Hᶜ x := by
    by_contra! no
    have upper := sum_le_sum (s := H) (f := degIn G Hᶜ) (g := fun _ => b)
      (fun x hx => Nat.le_of_lt_succ (no x hx))
    have lower := sum_le_sum (s := Hᶜ) (f := fun _ => b+1) (g := degIn G H) cross
    rw [sum_degIn_comm,sum_const,smul_eq_mul] at upper
    rw [sum_const,smul_eq_mul,bal,Nat.mul_add,mul_one] at lower
    omega
  obtain ⟨x,hx,many⟩ := existsX
  let Y := G.neighborFinset x ∩ Hᶜ
  have cy : b+1 ≤ Y.card := many
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (G.neighborFinset x ∩ H).card from inside x hx)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨wy,yh⟩ := mem_inter.mp hy
  obtain ⟨wx,wh⟩ := mem_inter.mp hw
  have law := same x hx w wh ((G.mem_neighborFinset _ _).mp wx) y yh
    ((G.mem_neighborFinset _ _).mp wy)
  refine ⟨G.neighborFinset y ∩ H,Y,inter_subset_right,inter_subset_right,cross y yh,cy,?_⟩
  intro v hv z hz
  obtain ⟨yv,vh⟩ := mem_inter.mp hv
  obtain ⟨xz,zh⟩ := mem_inter.mp hz
  exact (law z zh ((G.mem_neighborFinset _ _).mp xz) v vh
    ((G.mem_neighborFinset _ _).mp yv)).symm

end LKS.Boundary
