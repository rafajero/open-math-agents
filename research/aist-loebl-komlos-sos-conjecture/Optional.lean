import Fibers
import Charged

/-!
# Turning missing copies into a single obstruction for all lists
LKS-17, @rafajero with Codex. A retained subtree may include any number of
the original leaves. The list on its first color consists of high vertices.
-/
open SimpleGraph Finset
namespace LKS.Demand
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]

/-- Filter the leaves once by the image of their parent. -/
theorem filter_fiber {I J V : Type} [DecidableEq J] [DecidableEq V]
    (S : Finset I) (p : I → J) (f : J → V) (L : Finset V) (i : J) :
    ((S.filter fun v => f (p v) ∈ L).filter fun v => p v = i).card =
      if f i ∈ L then (S.filter fun v => p v = i).card else 0 := by
  by_cases h : f i ∈ L
  · rw [if_pos h]
    congr 1
    ext v
    by_cases e : p v = i <;> simp [e,h]
  rw [if_neg h,card_eq_zero]
  ext v
  by_cases e : p v = i <;> simp [e,h]

/-- A single system of demands attached to the second color works for
every choice of the allowed lists. In particular we can remove a vertex
from the list without changing the demands. -/
theorem requirements (ht : T.IsTree) {D A : Finset (Fin (k+1))} (ne : D.Nonempty)
    (leaf : ∀ w, w ∉ D → T.degree w ≤ 1)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    {R : Finset ↥(D : Set (Fin (k+1)))} (memR : ∀ i, i ∈ R ↔ i.val ∈ A)
    (fail : ¬ Nonempty (T.Copy G)) :
    ∃ t : ↥(D : Set (Fin (k+1))) → ℕ, (∀ i ∈ R, t i = 0) ∧
      (∑ i, t i) = (A \ D).card ∧
      ∀ X Y H : Finset (Fin n), X ⊆ H → (∀ x ∈ H, k ≤ G.degree x) →
       ¬ Charged.valid (T.induce (D : Set (Fin (k+1)))) R G X Y Hᶜ t := by
  classical
  let U := (D : Set (Fin (k+1)))
  obtain ⟨p,hp⟩ := parent ht ne leaf
  let S := A \ D
  let t (i : U) := (S.filter fun w => p w = i).card
  refine ⟨t,?_,?_,?_⟩
  · intro i hi
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨mem,rfl⟩ := mem_filter.mp hw
    obtain ⟨wa,wd⟩ := mem_sdiff.mp mem
    exact (part _ _ (hp w wd).1).mp wa ((memR _).mp hi)
  · exact (card_eq_sum_card_fiberwise (f := p) (s := S) (t := univ)
      (fun _ _ => mem_univ _)).symm
  intro X Y H sub high allow
  obtain ⟨f,ok,_,W,size,edge,apart⟩ := allow
  let B := S.filter fun w => f (p w) ∈ Hᶜ
  refine fail (complete p (fun w h => (hp w h).2) f B ?_ ?_ W ?_ ?_ apart)
  · exact fun w hw => (mem_sdiff.mp (mem_filter.mp hw).1).2
  · intro w wd wb
    apply high
    by_cases a : w ∈ A
    · by_contra nl
      exact wb (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,wd⟩,mem_compl.mpr nl⟩)
    have ap : (p w).val ∈ A := (part _ _ (hp w wd).1.symm).mpr a
    exact sub (ok _ ((memR _).mpr ap))
  · intro i
    rw [size i]
    exact filter_fiber S p (fun i => f i) Hᶜ i
  · exact fun i v hv => (edge i v hv).2

/-- Size of the first color on a restricted tree, and of the
complementary list of removed positions of that color. -/
theorem sizes {D A : Finset (Fin (k+1))}
    {R : Finset ↥(D : Set (Fin (k+1)))} (memR : ∀ i, i ∈ R ↔ i.val ∈ A) :
    R.card = (A.filter fun i => i ∈ D).card ∧
    R.card + Rᶜ.card = D.card ∧ R.card + (A \ D).card = A.card := by
  have same : R.card = (A.filter fun i => i ∈ D).card := by
    apply card_bij (fun i _ => i.val)
    · exact fun i h => mem_filter.mpr ⟨(memR i).mp h,i.property⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro a ha
      obtain ⟨aa,ad⟩ := mem_filter.mp ha
      exact ⟨⟨a,ad⟩,(memR _).mpr aa,rfl⟩
  refine ⟨same,?_,?_⟩
  · simpa using card_add_card_compl R
  have eq : A.filter (fun i => i ∈ D) = A ∩ D := by ext; simp
  rw [same,eq,add_comm]
  exact card_sdiff_add_card_inter _ _

end LKS.Demand
