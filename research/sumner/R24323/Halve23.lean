import Reserve23
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees Run
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
theorem halve23 (T : G.IsTournament) {k : ℕ} (five : 5 ≤ k)
    (few : #{z | #(out G.Adj univ z) < k} ≤ k-3) (L : Finset V) (big : k-2 ≤ L.card) :
    ∃ p ∈ L, k ≤ #(out G.Adj univ p) ∧ 2*#(out G.Adj L p)+4 ≤ L.card+k := by
  let A := univ.filter fun z => #(out G.Adj univ z) < k
  change A.card ≤ k-3 at few
  let H := L \ A
  have hc := le_card_sdiff A L
  change L.card-A.card ≤ H.card at hc
  have pos : 0<H.card := by omega
  obtain ⟨p,hp,min⟩ := exists_min_image H (fun p => (out G.Adj H p).card) (card_pos.mp pos)
  have t := sum_le_sum min
  rw [sum_const,smul_eq_mul] at t
  have small : 2*(out G.Adj H p).card + 1 ≤ H.card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have z := Weighted.total G.Adj T H
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm H.card 2]
    omega
  obtain ⟨pl,no⟩ := mem_sdiff.mp hp
  have many : k ≤ #(out G.Adj univ p) := le_of_not_gt fun h =>
    no (mem_filter.mpr ⟨mem_univ _,h⟩)
  have split : out G.Adj L p ⊆ out G.Adj H p ∪ (L \ H) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    by_cases a : x ∈ H
    · exact mem_union_left _ (mem_filter.mpr ⟨a,v⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨u,a⟩)
  have := (card_le_card split).trans (card_union_le _ _)
  have sub := card_sdiff_add_card_eq_card (show H ⊆ L from sdiff_subset)
  exact ⟨p,pl,many,by omega⟩
#print axioms halve23

theorem backwards (T : G.IsTournament) {k f : ℕ} (five : 5 ≤ k)
    (few : #{z | #(out G.Adj univ z) < k} ≤ k-3) (L : Finset V)
    (rule : ∀ P ⊆ L, (∀ c ∈ P, k ≤ #(out G.Adj univ c)) →
      2*k+5 ≤ #(Common G.Adj L P)+P.card+f)
    (j : ℕ) (P : Finset V) (sub : P ⊆ L) (good : ∀ c ∈ P, k ≤ #(out G.Adj univ c))
    (eq : P.card+j+f=k+7) :
    2^(j+1)+k ≤ #(Common G.Adj L P)+4 := by
  induction j generalizing P with
  | zero =>
    have := rule P sub good
    rw [pow_one]
    omega
  | succ j ih =>
    have mass := rule P sub good
    obtain ⟨p,hp,w,d⟩ := halve23 T five few (Common G.Adj L P) (by omega)
    have np : p ∉ P := fun h => T.1 p (dominates hp p h)
    have i := ih (insert p P) (insert_subset (commonSub L P hp) sub)
      (by intro c hc;rcases mem_insert.mp hc with rfl|h;exact w;exact good c h)
      (by rw [card_insert_of_notMem np];omega)
    have step : Common G.Adj L (insert p P) = out G.Adj (Common G.Adj L P) p := by
      ext v
      simp only [Common,out,mem_filter,forall_mem_insert]
      tauto
    rw [step] at i
    rw [pow_succ]
    omega
#print axioms backwards

theorem shortage (T : G.IsTournament) {k m a : ℕ} (bad : TwoWays G k m a)
    (five : 5 ≤ k) (few : #{z | #(out G.Adj univ z) < k} ≤ k-3)
    (space : 2*k+5+m ≤ Fintype.card V)
    (S : Finset V) (size : S.card ≤ m)
    (safe : ∀ c ∈ S, k ≤ #(out G.Adj univ c) ∧ a+m ≤ #(inc G.Adj univ c))
    (rest : ∀ c ∉ S, k ≤ #(out G.Adj univ c) → a+k ≤ #(out G.Adj univ c))
    (cost : fee23 (m-S.card) ≤ k+4) :
    2^(k+8-fee23 (m-S.card))+k ≤ #(Common G.Adj univ S)+4 := by
  have big := initial T (oneWay bad) space S size safe
  have rule (P : Finset V) (sub : P ⊆ Common G.Adj univ S)
      (good : ∀ c ∈ P, k ≤ #(out G.Adj univ c)) :=
    forbid T bad size (fun c hc => (safe c hc).2) (by omega) cost P sub
      (fun c hc => rest c (fun e => T.1 c (dominates (sub hc) c e)) (good c hc))
  have h := backwards T five few _ rule (k+7-fee23 (m-S.card)) ∅ (empty_subset _) (by simp)
    (by rw [card_empty];omega)
  rw [show k+8-fee23 (m-S.card)=k+7-fee23 (m-S.card)+1 by omega]
  simpa [Common] using h
#print axioms shortage
end SumnerLowDegree.FanChain
