import FiftyOne

/- Erdős 628 P50. Rafael Jerônimo (@rafajero) with Codex.
   Localisation of Escape.countProfiles (P4) and Faces.incident.
   Here the two omitted vertices must both avoid the fixed vertex r. -/
namespace E628.TwentyOne
open Finset E628.Block E628.Partners E628.Escape
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W T Q B : Finset V} {r : V}

/-- Restrict the one- and two-element omission sets to any B within Q,
while keeping the full Q as the reference for omissions. -/
theorem restricted (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (sz : Q.card = 4)
    (bq : B ⊆ Q)
    (bound : ∀ x ∈ W, missing G Q x ⊆ B → (missing G Q x).card ≤ 2 → x ∈ T) :
    B.card * 5 + B.card.choose 2 * 2 ≤ T.card := by
  let L := powersetCard 1 B
  let H := powersetCard 2 B
  let f := fun D => (W.filter fun x => missing G Q x = D).card
  have dis : Disjoint L H := by
    refine disjoint_left.mpr fun D h₁ h₂ => ?_
    have a := (mem_powersetCard.mp h₁).2
    have b := (mem_powersetCard.mp h₂).2
    omega
  have fail : ∀ D, Face G W 3 D → rk G (W \ D) < 6 := by
    rintro D ⟨dw,cl,size⟩
    exact lowOutside G ns dw (by rw [clRank G cl,size])
  have bal : 6 + 3 = rk G W + 1 := by omega
  have d₁ : ∑ _ ∈ L, (5 : ℕ) ≤ ∑ D ∈ L, f D := by
    apply sum_le_sum
    intro D hD
    obtain ⟨db,size⟩ := mem_powersetCard.mp hD
    obtain ⟨x,rfl⟩ := card_eq_one.mp size
    have xq := bq (db (mem_singleton_self x))
    exact singleCost G (by decide) bal qw cq sz cap xq
      (fail _ (faceErase G qw cq sz xq))
  have d₂ : ∑ _ ∈ H, (2 : ℕ) ≤ ∑ D ∈ H, f D := by
    apply sum_le_sum
    intro D hD
    obtain ⟨db,size⟩ := mem_powersetCard.mp hD
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp size
    exact doubleCost G bal (by decide) qw cq sz cap
      (bq (db (by simp))) (bq (db (by simp))) ne (fun D h _ => fail D h)
  have lower := Nat.add_le_add d₁ d₂
  rw [← sum_union dis] at lower
  simp only [sum_const,smul_eq_mul,L,H,card_powersetCard,Nat.choose_one_right] at lower
  refine lower.trans ?_
  unfold f
  rw [sum_card_fiberwise_eq_card_filter]
  apply card_le_card
  intro x hx
  obtain ⟨xw,xm⟩ := mem_filter.mp hx
  rcases mem_union.mp xm with h|h
  · obtain ⟨b,c⟩ := mem_powersetCard.mp h
    exact bound x xw b (by omega)
  · obtain ⟨b,c⟩ := mem_powersetCard.mp h
    exact bound x xw b c.le

/-- Count neighbours of r that also touch the opposite face. -/
theorem incident (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (qw : Q ⊆ W) (cq : G.IsClique (Q : Set V)) (sz : Q.card = 4)
    (rq : r ∈ Q)
    (bound : ∀ x ∈ W, G.Adj r x → (∃ y ∈ Q.erase r, G.Adj y x) → x ∈ T) :
    21 ≤ T.card := by
  have three : (Q.erase r).card = 3 := by rw [card_erase_of_mem rq,sz]
  have inc : ∀ x ∈ W, missing G Q x ⊆ Q.erase r → (missing G Q x).card ≤ 2 → x ∈ T := by
    intro x xw sub small
    have adj {u : V} (uq : u ∈ Q) (no : u ∉ missing G Q x) : G.Adj u x := by
      by_contra bad
      exact no ((missMem G).mpr ⟨uq,fun e => bad e.symm⟩)
    have rx := adj rq (fun h => (mem_erase.mp (sub h)).1 rfl)
    obtain ⟨y,hy,no⟩ := exists_mem_notMem_of_card_lt_card
      (show (missing G Q x).card < (Q.erase r).card by omega)
    exact bound x xw rx ⟨y,hy,adj (mem_erase.mp hy).2 no⟩
  have b := restricted G rank ns cap qw cq sz (erase_subset r Q) inc
  rw [three] at b
  exact b

#print axioms restricted
#print axioms incident
end E628.TwentyOne
