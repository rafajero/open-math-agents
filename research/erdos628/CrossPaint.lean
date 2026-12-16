import CrossSix
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

variable [Fintype V] {P : Finset (Set (V × V))} {i j : Fin k}

def band (A : Finset V) (f : V → Fin k) (i : Fin k) := A.filter fun x => f x = i

omit [Fintype V] in
theorem bandStable (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (s : A ⊆ (W \ K).erase u) : Stable G (band A f i) := by
  intro x h y l e
  exact hf _ (s (mem_filter.mp h).1) _ (s (mem_filter.mp l).1) e
    ((mem_filter.mp h).2.trans (mem_filter.mp l).2.symm)

theorem farSub (ur : u ∈ common G W K) : far G W K ⊆ (W \ K).erase u := by
  intro x h
  obtain ⟨xj,n⟩ := mem_sdiff.mp h
  exact mem_erase.mpr ⟨fun e => n (e.symm ▸ ur),xj⟩

noncomputable def region (G : SimpleGraph V) (W K : Finset V) (u : V) (f : V → Fin k) (i j : Fin k) :=
  band ((W \ K).erase u) f i ∪ (band (far G W K) f j ∪ K)

theorem perPair (rank : rk G W = k + 3) (ns : ¬ Split G W (k+1) 3)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (ne : j ≠ i) (cov : Covers G (W \ region G W K u f i j) k P) :
    (∑ x ∈ band ((W \ K).erase u) f i, (aligned G K (band (far G W K) f j) x).card) +
      (band ((W \ K).erase u) f i ∩ common G W K).card ≤ P.card := by
  apply joint G rank ns kw ck two ((filter_subset _ _).trans (erase_subset _ _))
    (filter_subset _ _) (bandStable G hf (Subset.refl _))
    (bandStable G hf (farSub G ur)) _ cov
  exact disjoint_left.mpr fun _ a b => ne ((mem_filter.mp b).2.symm.trans (mem_filter.mp a).2)

theorem across (ur : u ∈ common G W K)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (h : x ∈ band ((W \ K).erase u) f i) :
    ∑ j ∈ univ.erase i, (aligned G K (band (far G W K) f j) x).card =
      (aligned G K (far G W K) x).card := by
  have per (j : Fin k) : aligned G K (band (far G W K) f j) x =
      (aligned G K (far G W K) x).filter fun z => f z = j := by
    ext y
    simp only [entry,band,mem_filter];tauto
  simp_rw [per]
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  intro y hy
  obtain ⟨a,b,_⟩ := (entry G).mp hy
  exact mem_erase.mpr ⟨fun e => hf x (mem_filter.mp h).1 y (farSub G ur a)
    b ((mem_filter.mp h).2.trans e.symm),mem_univ _⟩

#print axioms bandStable
#print axioms farSub
#print axioms perPair
#print axioms across
end E628.Cross
