import Peel
import Aligned
/- Erdős 628 P54. Rafael Jerônimo (@rafajero) with Codex.
   Minimise the unprocessed set. If the next layer is empty, restart
   at a vertex of a remaining component. -/
namespace E628.FirstEdge
open Finset E628.Block E628.Second
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B X : Finset V} {a : ℕ}

def Valid (W X : Finset V) : Prop :=
  ∃ A B : Finset V, A ⊆ W ∧ B ⊆ W ∧ Stable G A ∧ Stable G B ∧
    X = W \ (A ∪ B) ∧ (∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t) ∧ Aligned.Sync G A B X

/-- Choose the first point of another component when no edge leaves
the processed region. Only the new point can touch the remainder. -/
theorem restart (aw : A ⊆ W) (bw : B ⊆ W) (sa : Stable G A) (sb : Stable G B)
    (he : X = W \ (A ∪ B)) (anti : ∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t)
    (empty : ¬ (layer G B X).Nonempty) {x : V} (xx : x ∈ X) :
    Valid G W (X.erase x) := by
  have xw : X ⊆ W := he ▸ sdiff_subset
  have no : ∀ b ∈ B, ∀ z ∈ X, ¬ G.Adj b z := fun b bb z zx e =>
    empty ⟨z,(Second.mem G).mpr ⟨zx,b,bb,e⟩⟩
  have one : Stable G {x} := by simp [Stable]
  have st := Peel.unite G sb one (fun b bb z hz =>
    no b bb z ((mem_singleton.mp hz).symm ▸ xx))
  refine ⟨A,B ∪ {x},aw,union_subset bw (singleton_subset_iff.mpr (xw xx)),sa,st,?_,
    fun u hu t ht => anti u hu t (mem_erase.mp ht).2,?_⟩
  · rw [he]
    ext z
    simp only [mem_erase,mem_sdiff,mem_union,mem_singleton]
    tauto
  · have eq {u : V} (h : u ∈ layer G (X.erase x) (B ∪ {x})) : u = x := by
      obtain ⟨ub,z,zx,zu⟩ := (Second.mem G).mp h
      exact mem_singleton.mp ((mem_union.mp ub).resolve_left
        (fun hu => no u hu z (mem_erase.mp zx).2 zu.symm))
    exact fun f _ u hu t ht => congrArg f ((eq hu).trans (eq ht).symm)

/-- If the next layer is stable, add it to the first side and exchange
the roles of the two sides. -/
theorem move (aw : A ⊆ W) (bw : B ⊆ W) (sa : Stable G A) (sb : Stable G B)
    (he : X = W \ (A ∪ B)) (anti : ∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t)
    (sync : Aligned.Sync G A B X) (st : Stable G (layer G B X)) :
    Valid G W (X \ layer G B X) := by
  let M := layer G B X
  have mx : M ⊆ X := fun _ h => ((Second.mem G).mp h).1
  have xw : X ⊆ W := he ▸ sdiff_subset
  have both := Peel.unite G sa st (fun u hu t ht => anti u hu t (mx ht))
  refine ⟨B,A ∪ M,bw,union_subset aw (mx.trans xw),sb,both,?_,?_,
    Aligned.advance G sync anti⟩
  · change X \ M = W \ (B ∪ (A ∪ M))
    rw [he]
    ext z
    simp only [mem_sdiff,mem_union]
    tauto
  · intro b bb z hz e
    exact (mem_sdiff.mp hz).2 ((Second.mem G).mpr ⟨(mem_sdiff.mp hz).1,b,bb,e⟩)

variable [Fintype V]
theorem findEdge (rank : rk G W = a + 2) (ha : 2 ≤ a) :
    ∃ A B X : Finset V, A ⊆ W ∧ B ⊆ W ∧ Stable G A ∧ Stable G B ∧
      X = W \ (A ∪ B) ∧ (∀ u ∈ A, ∀ t ∈ X, ¬ G.Adj u t) ∧ Aligned.Sync G A B X ∧
      ∃ x ∈ layer G B X, ∃ y ∈ layer G B X, G.Adj x y := by
  classical
  let D := (univ : Finset (Finset V)).filter (Valid G W)
  have start : Valid G W W := by
    refine ⟨∅,∅,empty_subset _,empty_subset _,by simp [Stable],by simp [Stable],
      by simp,by simp,?_⟩
    intro f _ u hu
    exact False.elim (notMem_empty u ((Second.mem G).mp hu).1)
  obtain ⟨X,hx,mn⟩ := exists_min_image D Finset.card
    ⟨W,mem_filter.mpr ⟨mem_univ _,start⟩⟩
  have least {Y : Finset V} (h : Valid G W Y) : X.card ≤ Y.card :=
    mn _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨A,B,aw,bw,sa,sb,he,anti,sync⟩ := (mem_filter.mp hx).2
  have non : X.Nonempty := by
    by_contra empty
    have high := Peel.outside G rank (by omega) sa sb he anti
    have st : Stable G X := by rw [not_nonempty_iff_eq_empty.mp empty]; simp [Stable]
    have low := stableLow G st
    omega
  have next : (layer G B X).Nonempty := by
    by_contra empty
    obtain ⟨z,zx⟩ := non
    exact (card_erase_lt_of_mem zx).not_ge
      (least (restart G aw bw sa sb he anti empty zx))
  refine ⟨A,B,X,aw,bw,sa,sb,he,anti,sync,?_⟩
  by_contra! st
  have h := least (move G aw bw sa sb he anti sync st)
  have sub : layer G B X ⊆ X := fun _ m => ((Second.mem G).mp m).1
  have z := card_pos.mpr next
  have b := card_le_card sub
  rw [card_sdiff_of_subset sub] at h
  omega

#print axioms Valid
#print axioms restart
#print axioms move
#print axioms findEdge
end E628.FirstEdge
