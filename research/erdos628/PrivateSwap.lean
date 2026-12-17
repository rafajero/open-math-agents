import TransversalRank
namespace E628.Trans78
open Finset E628.Block E628.Partners
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
variable {W A B C D E I P Q R S U X Y : Finset V} {x y v w z : V}
def Sole (C R S : Finset V) (z : V) (D : Finset V) :=
  Slot G C R S z D ∧ ∀ E, Slot G C R S z E → E = D

omit [Fintype V] in
theorem trade (l : Sole G C R S z D) (a : E ⊆ C) (b : Stable G E)
    (c : ∀ x ∈ S, ∀ v ∈ E, ¬ G.Adj x v) (e : E ≠ D) :
    5 ≤ rk G (R.erase z \ E) := by
  by_contra! lo
  exact e (l.2 _ ⟨a,b,c,by omega⟩)

omit [Fintype V] in
theorem priceSwap (l : Sole G C R S z D) (p : P ⊆ D) (t : D ⊆ R.erase z)
    (h : P.Nonempty) (i : I ⊆ C) (j : Disjoint I D) (s : Stable G I)
    (n : ∀ x ∈ S, ∀ v ∈ I, ¬ G.Adj x v)
    (u : ∀ x ∈ D \ P, ∀ v ∈ I, ¬ G.Adj x v) :
    5 ≤ rk G (((R.erase z \ D) ∪ P) \ I) := by
  have e : ((R.erase z \ D) ∪ P) \ I = R.erase z \ ((D \ P) ∪ I) := by
    ext v
    have := fun b : v ∈ P => t (p b)
    simp only [mem_sdiff,mem_union]; tauto
  rw [e]
  apply trade G l (union_subset (sdiff_subset.trans l.1.1) i)
  · intro x m y k
    rcases mem_union.mp m with a|a <;> rcases mem_union.mp k with b|b
    · exact l.1.2.1 _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp b).1
    · exact u _ a _ b
    · exact fun e => u _ b _ a e.symm
    · exact s _ a _ b
  · intro x q v m
    exact (mem_union.mp m).elim (fun b => l.1.2.2.1 x q v (mem_sdiff.mp b).1) (n x q v)
  · obtain ⟨v,b⟩ := h
    intro k
    have m : v ∈ (D \ P) ∪ I := k.symm ▸ p b
    exact (mem_union.mp m).elim (fun a => (mem_sdiff.mp a).2 b) (fun a => disjoint_left.mp j a (p b))

omit [Fintype V] in
theorem privateRank (l : Sole G C R S z D) (t : D ⊆ R.erase z) (m : v ∈ D) :
    5 ≤ rk G (insert v (R.erase z \ D)) := by
  simpa using priceSwap G l (singleton_subset_iff.mpr m) t (singleton_nonempty v)
    (empty_subset C) (disjoint_empty_left D) (by simp [Stable]) (by simp) (by simp)

theorem demands (l : Sole G C R S z D) (m : v ∈ C) (n : v ∉ D)
    (q : ∀ x ∈ S, ¬ G.Adj x v) : ∃ y ∈ D, G.Adj v y := by
  by_contra! a
  have s : Stable G (insert v D) := by
    intro y b x e r
    rcases mem_insert.mp b with rfl|t <;> rcases mem_insert.mp e with rfl|u
    · exact r.ne rfl
    · exact a _ u r
    · exact a _ t r.symm
    · exact l.1.2.1 _ t _ u r
  have k := l.2 _ (expands G l.1 (subset_insert v D) (insert_subset m l.1.1) s
    (fun x h y b => (mem_insert.mp b).elim (fun e => e.symm ▸ q x h) (l.1.2.2.1 x h y)))
  exact n (k ▸ mem_insert_self v D)

#print axioms trade
#print axioms priceSwap
#print axioms privateRank
#print axioms demands
end E628.Trans78
