import RimTriangle
/- Erdős 628 P55. Rafael Jerônimo (@rafajero) with Codex.
   Combine RimTriangle.existsTriangle (P54) with the common-neighbour
   count Escape.faceDegree (P4) to treat the K₄-free case. -/
namespace E628.ThreeSplit
open Finset E628.Block E628.Partners E628.Escape
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W : Finset V} {a : ℕ}

/-- Failure to split forces a four-clique and at least a−1 possible
extensions of every triangle to a four-clique. -/
theorem extensions (rank : rk G W = a + 2) (ha : 2 ≤ a) (ns : ¬ Split G W a 3) :
    (∃ Q ⊆ W, G.IsClique (Q : Set V) ∧ Q.card = 4) ∧
    ∀ T ⊆ W, G.IsClique (T : Set V) → T.card = 3 → a - 1 ≤ (common G W T).card := by
  have per : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card = 3 →
      a - 1 ≤ (common G W T).card := by
    intro T tw cl sz
    have low := lowOutside G ns tw (show 3 ≤ rk G T by rw [clRank G cl,sz])
    exact faceDegree G (by omega) (by decide) tw cl sz low
  obtain ⟨T,tw,cl,sz⟩ := RimTriangle.existsTriangle G rank ha ns
  have many := per T tw cl sz
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (common G W T).card by omega)
  obtain ⟨xw,xt⟩ := mem_sdiff.mp ((commonMem G).mp hx).1
  exact ⟨⟨insert x T,insert_subset xw tw,cliqueAdd G cl hx,
    by rw [card_insert_of_notMem xt,sz]⟩,per⟩

/-- Both orientations of the (a,3) partition in a K₄-free graph. -/
theorem split (rank : rk G W = a + 2) (ha : 2 ≤ a)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 3) :
    Split G W a 3 ∧ Split G W 3 a := by
  have first : Split G W a 3 := by
    by_contra ns
    obtain ⟨Q,qw,cl,sz⟩ := (extensions G rank ha ns).1
    have bound := cap Q qw cl
    omega
  refine ⟨first,?_⟩
  obtain ⟨D,dw,high,other⟩ := first
  exact ⟨W \ D,sdiff_subset,other,by rw [Finset.sdiff_sdiff_eq_self dw]; exact high⟩

#print axioms extensions
#print axioms split
end E628.ThreeSplit
