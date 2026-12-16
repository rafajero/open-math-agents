import Detour
/- Erdős 628 P48. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.SixPairs
open Finset E628.Block E628.Partners E628.Second E628.NoThird E628.Escape
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {Q L I J : Finset V} {z : V}

theorem contacts (lin : Linear G L) (ql : Q ⊆ L) (cq : G.IsClique (Q : Set V))
    (four : Q.card = 4) (zl : z ∈ L) (zq : z ∉ Q) : (nb G Q z).card ≤ 2 := by
  by_contra! bad
  obtain ⟨U,un,n⟩ := exists_subset_card_eq (show 3 ≤ (nb G Q z).card by omega)
  have uq : U ⊆ Q := fun _ h => ((nbMem G).mp (un h)).1
  have c : G.IsClique (U : Set V) := fun _ a _ b d => cq (uq a) (uq b) d
  have zu : z ∈ common G L U := (commonMem G).mpr
    ⟨mem_sdiff.mpr ⟨zl,fun h => zq (uq h)⟩,fun _ h => ((nbMem G).mp (un h)).2⟩
  have d := cliqueAdd G c zu
  have a : (insert z U).card = 4 := by
    rw [card_insert_of_notMem (show z ∉ U from fun h => zq (uq h)),n]
  have ne : insert z U ≠ Q := fun e => zq (e ▸ mem_insert_self _ _)
  have h := lin _ (insert_subset zl (uq.trans ql)) d a Q ql cq four ne
  have b : U ⊆ insert z U ∩ Q := fun _ p => mem_inter.mpr ⟨mem_insert_of_mem p,uq p⟩
  have := card_le_card b
  omega

theorem identify (lin : Linear G L) (ql : Q ⊆ L) (cq : G.IsClique (Q : Set V))
    (four : Q.card = 4) (iq : I ⊆ Q) (two : I.card = 2)
    (h : z ∈ common G L I \ Q) : I = nb G Q z := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨zl,m⟩ := (commonMem G).mp a
  have c := contacts G lin ql cq four (mem_sdiff.mp zl).1 b
  exact eq_of_subset_of_card_le (fun i hi => (nbMem G).mpr ⟨iq hi,m _ hi⟩) (c.trans_eq two.symm)

theorem sum (lin : Linear G L) (ql : Q ⊆ L) (cq : G.IsClique (Q : Set V))
    (four : Q.card = 4) {m : ℕ}
    (per : ∀ I ⊆ Q, I.card = 2 → m ≤ (common G L I \ Q).card) :
    4 + 6 * m ≤ L.card := by
  let A := Q.powersetCard 2
  let R := fun I => common G L I \ Q
  have ds : ∀ I ∈ A, ∀ J ∈ A, I ≠ J → Disjoint (R I) (R J) := by
    intro I hi J hj ne
    obtain ⟨iq,a⟩ := mem_powersetCard.mp hi
    obtain ⟨jq,b⟩ := mem_powersetCard.mp hj
    exact disjoint_left.mpr fun _ u w => ne ((identify G lin ql cq four iq a u).trans
      (identify G lin ql cq four jq b w).symm)
  have sub : A.biUnion R ⊆ L \ Q := by
    intro z hz
    obtain ⟨I,_,i⟩ := mem_biUnion.mp hz
    obtain ⟨a,b⟩ := mem_sdiff.mp i
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp ((commonMem G).mp a).1).1,b⟩
  have bound := card_le_card sub
  rw [card_biUnion (fun i hi j hj n => ds i hi j hj n),card_sdiff_of_subset ql] at bound
  have h : ∀ I ∈ A, m ≤ (R I).card := fun I hi =>
    per I (mem_powersetCard.mp hi).1 (mem_powersetCard.mp hi).2
  have b := (sum_le_sum h).trans bound
  have n : A.card = 6 := by unfold A; rw [card_powersetCard,four]; decide
  rw [sum_const,smul_eq_mul,n] at b
  have := card_le_card ql
  omega
#print axioms contacts
#print axioms identify
#print axioms sum
end E628.SixPairs
