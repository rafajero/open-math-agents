import Trim79
namespace E628.Six79
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W S E : Finset V} {x v a b : V} {k : ℕ} {f : V → Fin k}

theorem starRank (r : rk G (W \ E) ≤ k+1) (pos : 0 < k)
    (xw : x ∈ W \ E)
    (rain : ∀ g : V → Fin k, TihanySeparator.Proper G ((W \ E).erase x) g →
      ∀ i : Fin k, ∃ w ∈ S \ E, w ∈ (W \ E).erase x ∧ G.Adj x w ∧ g w = i) :
    rk (trim G x S) (W \ E) = k+1 := by
  apply le_antisymm ((smaller G _).trans r)
  by_contra! h
  obtain ⟨g,p,_,_⟩ := TihanySeparator.paint (trim G x S) pos univ
    (S:=W \ E) (by rw [card_univ,Fintype.card_fin];exact Nat.le_of_lt_succ h)
  have d : TihanySeparator.Proper G ((W \ E).erase x) g := by
    intro i hi j hj e
    obtain ⟨m,n⟩ := mem_erase.mp hi
    obtain ⟨u,z⟩ := mem_erase.mp hj
    exact p i n j z ⟨e,fun l => False.elim (m l),fun l => False.elim (u l)⟩
  obtain ⟨w,a,b,c,t⟩ := rain g d (g x)
  have u := mem_erase.mp b
  exact p x xw w u.2 ⟨c,fun _ => (mem_sdiff.mp a).1,fun l => False.elim (u.1 l)⟩ t.symm

theorem oneGraph (r : rk G (W.erase x) = k+2)
    (p : TihanySeparator.Proper G ((W \ {a,b}).erase x) f)
    (st : Stable G {a,v})
    (privateColour : ∀ y ∈ S \ ({a,b} : Finset V), y ≠ v → f y ≠ f v) :
    rk (trim G x S) W = k+2 := by
  let Y := (W \ {a,v}) \ {b}
  let g := fun w => if w = x then f v else f w
  have sub : ∀ w ∈ Y, w ≠ x → w ∈ (W \ {a,b}).erase x := by
    intro w hw ne
    simp only [Y,mem_sdiff,mem_insert,mem_singleton] at hw
    simp only [mem_sdiff,mem_erase,mem_insert,mem_singleton]
    tauto
  have free : ∀ w ∈ Y, (trim G x S).Adj x w → f w ≠ f v := by
    intro w hw e
    simp only [Y,mem_sdiff,mem_insert,mem_singleton] at hw
    apply privateColour w
    · exact mem_sdiff.mpr ⟨e.2.1 rfl,by simp only [mem_insert,mem_singleton]; tauto⟩
    tauto
  have col : TihanySeparator.Proper (trim G x S) Y g := by
    intro i hi j hj e
    by_cases d : i = x
    · subst i
      simpa [g,e.ne.symm] using (free j hj e).symm
    by_cases l : j = x
    · subst j
      simpa [g,d] using free i hi e.symm
    simpa [g,d,l] using p i (sub i hi d) j (sub j hj l) e.1
  have lo := rmono (trim G x S) (erase_subset x W)
  rw [away G (notMem_erase _ _),r] at lo
  have st' : Stable (trim G x S) {a,v} := fun _ i _ j e => st _ i _ j e.1
  have a1 := stableLoss _ W _ st'
  have a2 := stableLoss (trim G x S) (W \ {a,v}) {b} (by simp [Stable])
  have h : rk (trim G x S) ((W \ {a,v}) \ {b}) ≤ k := TihanySeparator.lower _ col
  omega

#print axioms starRank
#print axioms oneGraph
end E628.Six79
