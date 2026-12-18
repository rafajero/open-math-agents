import Mathlib

/-! A limitation of a dense-host approach to near-spanning tree packing.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The host is the direct product of complete graphs. Adjacency requires
inequality in every coordinate. The obstruction is for a prescribed host. -/
namespace E743.DenseHost
open Finset
variable {r m : ℕ}

def edge (x y : Option (Fin r) → Fin m) : Prop := ∀ i, x i ≠ y i

theorem degree (x : Option (Fin r) → Fin m) :
    (Fintype.piFinset (fun i => univ.erase (x i))).card = (m-1)^(r+1) ∧
    ∀ y, y ∈ Fintype.piFinset (fun i => univ.erase (x i)) ↔ edge x y := by
  constructor
  · simp [Fintype.card_piFinset]
  · intro y
    simp [Fintype.mem_piFinset,edge,ne_comm]

theorem outside (hm : r < m) (centers : Fin r → Option (Fin r) → Fin m) :
    ∃ y, ∀ j, y ≠ centers j ∧ ¬ edge (centers j) y := by
  let S := univ.image fun j => centers j none
  have small : S.card < (univ : Finset (Fin m)).card :=
    card_image_le.trans_lt (by simpa using hm)
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card small
  let y : Option (Fin r) → Fin m := fun i => i.elim b (fun j => centers j (some j))
  refine ⟨y,fun j => ⟨?_,fun h => h (some j) rfl⟩⟩
  intro eq
  apply hb
  exact mem_image.mpr ⟨j,mem_univ _,(congrFun eq none).symm⟩

theorem obstruction {V : Type} (hm : r < m) (A : V → V → Prop) (C : Fin r → V)
    (dom : ∀ v, ∃ j, v = C j ∨ A (C j) v)
    (f : V → Option (Fin r) → Fin m) (onto : Function.Surjective f) :
    ¬ ∀ u v, A u v → edge (f u) (f v) := by
  obtain ⟨y,hy⟩ := outside hm (f ∘ C)
  obtain ⟨v,hv⟩ := onto y
  obtain ⟨j,hj⟩ := dom v
  intro h
  rcases hj with he | ha
  · exact (hy j).1 (hv.symm.trans (congrArg f he))
  · exact (hy j).2 (hv ▸ h _ _ ha)

end E743.DenseHost
