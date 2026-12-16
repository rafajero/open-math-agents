import GridCount
/- Erdős 628 P56. Rafael Jerônimo (@rafajero) with Codex.
   A local sufficient condition. There is no bound assumed on the order. -/
namespace E628.BoundaryWin
open Finset E628.Block E628.Partners E628.Second E628.Escape E628.SwapGrid
open E628.GridAttack E628.SameRow E628.GridCount
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W T Q : Finset V} {b z : V} {P : Finset (Set (V × V))}

/-- The fork is local. Either the original triangle works or we obtain
an edge on a boundary with a pivot that extends the original triangle. -/
theorem fork (rank : rk G W = 8) (tw : T ⊆ W) (cl : G.IsClique (T : Set V))
    (three : T.card = 3) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (cov : Covers G W T P) (few : P.card < max 5 (common G W T).card) :
    6 ≤ rk G (W \ T) ∨
      ∃ b ∈ common G W T, ∃ z ∈ T, ∃ u ∈ W, G.Adj b u ∧ G.Adj z u ∧
        6 ≤ rk G ((W.erase b) \ {z,u}) := by
  by_cases low : rk G (W \ T) < 6
  swap
  · exact Or.inl (le_of_not_gt low)
  have fail : ¬ Blocked G W T := by
    intro blocked
    obtain ⟨l,h⟩ := count G rank low blocked tw cl three cap cov
    exact few.not_ge (max_le (l.trans h) h)
  unfold Blocked at fail
  push Not at fail
  obtain ⟨x,xt,c,hc,R,rw',cr,sz,xr,br,high⟩ := fail
  have bx := ((commonMem G).mp hc).2 x xt
  have n : c ∈ R.erase x := mem_erase.mpr ⟨bx.ne,br⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((R.erase x).erase c).card by
    rw [card_erase_of_mem n,card_erase_of_mem xr,sz]; decide)
  obtain ⟨vc,hv'⟩ := mem_erase.mp hv
  obtain ⟨vx,vr⟩ := mem_erase.mp hv'
  have eq : ({c,x,v} : Finset V) = R := eq_of_subset_of_card_le
    (insert_subset br (insert_subset xr (singleton_subset_iff.mpr vr)))
    (by simp [bx.ne,vc.symm,vx.symm,sz])
  have same : W.erase c \ {x,v} = W \ R := by
    rw [← eq]
    ext t
    simp only [mem_sdiff,mem_erase,mem_insert,mem_singleton]
    simp only [not_or,and_assoc,and_comm,and_left_comm]
  exact Or.inr ⟨c,hc,x,xt,v,rw' vr,cr br vr vc.symm,cr xr vr vx.symm,by rw [same]; exact high⟩

theorem split (rank : rk G W = 8) (tw : T ⊆ W) (cl : G.IsClique (T : Set V))
    (three : T.card = 3) (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (cov : Covers G W T P) (few : P.card < max 5 (common G W T).card) :
    Split G W 6 3 := by
  by_contra ns
  have low := lowOutside G ns tw (show 3 ≤ rk G T by rw [clRank G cl,three])
  have blocked : Blocked G W T := fun _ _ _ _ R qw cq sz _ _ =>
    lowOutside G ns qw (show 3 ≤ rk G R by rw [clRank G cq,sz])
  obtain ⟨l,h⟩ := count G rank low blocked tw cl three cap cov
  exact few.not_ge (max_le (l.trans h) h)

/-- A cover of all five-colour partitions of the core is also sufficient. -/
theorem core (cov : ∀ f : V → ℕ, Proper G (rest G W T) f →
    ((rest G W T).image f).card ≤ 5 → trace (rest G W T) f ∈ P) : Covers G W T P := by
  intro z _ b hb f U cell
  have d := keep G (z:=z) hb
  exact cov f (fun _ i _ j => cell.2.2.2.1 _ (d i) _ (d j))
    ((card_le_card (image_subset_image d)).trans cell.2.2.2.2.1.le)
#print axioms fork
#print axioms split
#print axioms core
end E628.BoundaryWin
