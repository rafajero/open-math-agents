import Exchange
/- Erdős 628 P40. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.CliqueFamily
open Finset E628.Block E628.UniformCut
variable {V : Type} [DecidableEq V] {S Q D : Finset V} {F : V → Finset V}

theorem capacity (n : S.card = 11) (q : Q.card = 4) (d : D.card = 4)
    (ne : Q ≠ D) (cov : S ⊆ Q.biUnion F) (cov' : S ⊆ D.biUnion F)
    (pairs : ∀ i ∈ Q, ∀ j ∈ Q, (F i ∪ F j).card + 5 ≤ S.card)
    (lim : ∀ t ∈ D \ Q, ∀ P ⊆ (Q \ D).biUnion F, ((Q \ D).card = 1 ∨ (Q \ D).card = 2) →
      (F t ∩ P).card ≤ (Q \ D).card) :
    (Q ∩ D).card ≤ 1 := by
  by_contra! high
  have h := card_sdiff_add_card_inter Q D
  have g := card_sdiff_add_card_inter D Q
  rw [inter_comm] at g
  obtain ⟨x,xq,xd⟩ := not_subset.mp (show ¬ Q ⊆ D from fun sub =>
    ne (eq_of_subset_of_card_le sub (by omega)))
  have pos := card_pos.mpr (show (Q \ D).Nonempty from ⟨x,mem_sdiff.mpr ⟨xq,xd⟩⟩)
  have cases : (Q \ D).card = 1 ∨ (Q \ D).card = 2 := by omega
  let P := S \ (Q ∩ D).biUnion F
  have l : P ⊆ (Q \ D).biUnion F := by
    intro s hs
    obtain ⟨a,b⟩ := mem_sdiff.mp hs
    obtain ⟨i,iq,hi⟩ := mem_biUnion.mp (cov a)
    exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨iq,fun id => b
      (mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨iq,id⟩,hi⟩)⟩,hi⟩
  have r : P ⊆ (D \ Q).biUnion (fun t => F t ∩ P) := by
    intro s hs
    obtain ⟨a,b⟩ := mem_sdiff.mp hs
    obtain ⟨i,id,hi⟩ := mem_biUnion.mp (cov' a)
    exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨id,fun iq => b
      (mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨iq,id⟩,hi⟩)⟩,mem_inter.mpr ⟨hi,hs⟩⟩
  have upper : P.card ≤ (D \ Q).card * (Q \ D).card := by
    apply ((card_le_card r).trans card_biUnion_le).trans
    apply le_trans (sum_le_sum (s:=D \ Q) (g:=fun _ => (Q \ D).card)
      (fun t ht => lim t ht P l cases))
    rw [sum_const,smul_eq_mul]
  rcases cases with a|a
  · rw [a,mul_one] at upper
    have b : Q ∩ D ⊆ Q.erase x := fun i hi => mem_erase.mpr
      ⟨fun e => xd (e ▸ (mem_inter.mp hi).2),(mem_inter.mp hi).1⟩
    have p : S \ (Q.erase x).biUnion F ⊆ P := by
      apply sdiff_subset_sdiff (Subset.refl _)
      intro s hs
      obtain ⟨i,m,y⟩ := mem_biUnion.mp hs
      exact mem_biUnion.mpr ⟨i,b m,y⟩
    have := Triple.reserved q pairs xq
    have := card_le_card p
    omega
  rw [a] at upper
  obtain ⟨i,j,_,e⟩ := card_eq_two.mp (show (Q ∩ D).card = 2 by omega)
  have b : ({i,j} : Finset V) ⊆ Q := e ▸ inter_subset_left
  have few := pairs i (b (by simp)) j (b (by simp))
  unfold P at upper
  rw [e,biUnion_insert,singleton_biUnion,card_sdiff] at upper
  have := card_le_card (inter_subset_left (s₁:=F i ∪ F j) (s₂:=S))
  omega
#print axioms capacity

variable [Fintype V] (G : SimpleGraph V) {W : Finset V} {v : V}

theorem linear (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ B ⊆ W, G.IsClique (B : Set V) → B.card ≤ 4)
    (vw : v ∈ W) (eq : S = nb G W v) (n : S.card = 11)
    (sub : Q ⊆ (W \ {v}) \ S) (cl : G.IsClique (Q : Set V)) (four : Q.card = 4)
    (touch : ∀ x ∈ Q, ∃ s ∈ S, G.Adj x s)
    (sub' : D ⊆ (W \ {v}) \ S) (cl' : G.IsClique (D : Set V)) (four' : D.card = 4)
    (touch' : ∀ x ∈ D, ∃ s ∈ S, G.Adj x s) (ne : Q ≠ D) : (Q ∩ D).card ≤ 1 := by
  obtain ⟨cov,_,pairs⟩ := Blocks.bounds G rank ns cap vw eq (by omega) sub cl four touch
  obtain ⟨cov',sz,_⟩ := Blocks.bounds G rank ns cap vw eq (by omega) sub' cl' four' touch'
  have ex := Triple.exclusion G rank ns cap vw eq (by omega) sub cl four touch
  apply capacity n four four' ne cov cov' pairs
  intro t ht P pu cases
  obtain ⟨td,tq⟩ := mem_sdiff.mp ht
  have lim := sz t td
  exact Exchange.budget sdiff_subset pu
    (fun _ h => cov ((holeMem G).mp h).1) (by omega)
    (ex t (mem_sdiff.mpr ⟨sub' td,tq⟩)) four cases

#print axioms linear
end E628.CliqueFamily
