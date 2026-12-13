import Base22
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees Run
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
theorem keepLarge (T : G.IsTournament) {k m a i : ℕ} (bad : Trapped G k m a)
    (P : Finset V) (cnt : P.card=m+i) (p : V) (hp : p ∈ Common G.Adj univ P)
    (root : Ready G m a (insert p P))
    (big : k+1 ≤ #(Common G.Adj univ P)) (many : k ≤ #(out G.Adj univ p))
    (gap : i ≤ #(out G.Adj (Common G.Adj univ P) p)+4) :
    2*k+5 ≤ #(Common G.Adj univ (insert p P)) + (i+1) := by
  let L := Common G.Adj univ P
  have np : p ∉ P := fun e => T.1 p ((dominates hp) p e)
  have qc := card_insert_of_notMem np
  have eq : Common G.Adj univ (insert p P) = out G.Adj L p := by
    ext v
    simp only [Common,L,out,mem_filter,forall_mem_insert]
    tauto
  rw [eq]
  by_contra! small
  change p ∈ L at hp
  change k+1 ≤ L.card at big
  change i ≤ #(out G.Adj L p)+4 at gap
  have ot : (L.erase p) ∩ out G.Adj univ p = out G.Adj L p := by
    ext z
    by_cases h : z=p
    · subst z; simp [out,T.1]
    simp only [out,mem_inter,mem_erase,mem_filter]
    exact ⟨fun u => ⟨u.1.2,u.2.2⟩,fun u => ⟨⟨h,u.1⟩,mem_univ _,u.2⟩⟩
  obtain ⟨J,sj,jl,jo,jc⟩ := Leaves.pools (show k ≤ (L.erase p).card by
    have := card_erase_add_one hp; omega) many
  rw [ot] at sj jc
  obtain ⟨q,hq,fail⟩ := evade T bad (J:=J) root (by omega) (by rwa [eq])
  apply fail.not_ge
  rcases mem_insert.mp hq with rfl|old
  · exact jo.trans (card_le_card fun w hw => mem_filter.mpr
      ⟨mem_union_right _ (mem_inter.mp hw).2,(mem_filter.mp (mem_inter.mp hw).1).2⟩)
  have pp : p ∉ (L.erase p) ∩ J := fun h => (mem_erase.mp (mem_inter.mp h).1).1 rfl
  rw [← card_insert_of_notMem pp] at jl
  apply jl.trans
  apply card_le_card
  intro w hw
  rcases mem_insert.mp hw with rfl|hw
  · exact mem_filter.mpr ⟨mem_union_left _ (mem_insert_self _ _),(dominates hp) q old⟩
  obtain ⟨w',j⟩ := mem_inter.mp hw
  exact mem_filter.mpr ⟨mem_union_right _ j,(dominates (mem_erase.mp w').2) q old⟩
#print axioms keepLarge
set_option maxHeartbeats 1500000 in
theorem grow (T : G.IsTournament) {k m a i : ℕ} (bad : Trapped G k m a)
    (five : 5 ≤ k) (few : #{z | #(out G.Adj univ z) < k} ≤ k-3)
    (P : Finset V) (cnt : P.card=m+i) (root : Ready G m a P) (limit : 3*i < k+17)
    (big : 2*k+5 ≤ #(Common G.Adj univ P)+i) :
    ∃ Q : Finset V, Ready G m a Q ∧ Q.card=P.card+1 ∧ 2*k+5 ≤ #(Common G.Adj univ Q)+(i+1) ∧
      2*#(Common G.Adj univ Q)+4 ≤ #(Common G.Adj univ P)+k+(2*i-9) := by
  let L := Common G.Adj univ P
  change 2*k+5 ≤ L.card+i at big
  let A := univ.filter fun z => #(out G.Adj univ z) < k
  let B := L.filter fun z => #(out G.Adj L z) < i-4
  change A.card ≤ k-3 at few
  have bc : B.card ≤ 2*i-9 := by
    by_cases h : 0 < i-4
    · have := FanReservoir.low_score_card_lt_on G.Adj T L h
      change B.card < 2*(i-4) at this
      omega
    simp [B,show i-4=0 by omega]
  let H := L \ (A ∪ B)
  have hc := le_card_sdiff (A ∪ B) L
  change L.card-(A ∪ B).card ≤ H.card at hc
  have ac := card_union_le A B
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
    no (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have gap : i-4 ≤ #(out G.Adj L p) := le_of_not_gt fun h =>
    no (mem_union_right _ (mem_filter.mpr ⟨pl,h⟩))
  have np : p ∉ P := fun e => T.1 p (dominates pl p e)
  have rt : Ready G m a (insert p P) := by
    intro q h
    rcases mem_insert.mp h with rfl|h
    · left
      apply (show m ≤ P.card by omega).trans
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨mem_insert_of_mem hz,dominates pl z hz⟩
    exact (root q h).imp_left fun v =>
      v.trans (card_le_card (filter_subset_filter _ (subset_insert _ _)))
  refine ⟨insert p P,rt,card_insert_of_notMem np,keepLarge T bad P cnt p pl rt
    (show k+1 ≤ L.card by omega) many (show i ≤ #(out G.Adj L p)+4 by omega),?_⟩
  have eq : Common G.Adj univ (insert p P) = out G.Adj L p := by
    ext v
    simp only [Common,L,out,mem_filter,forall_mem_insert]
    tauto
  rw [eq]
  have split : out G.Adj L p ⊆ out G.Adj H p ∪ (L \ H) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    by_cases a : x ∈ H
    · exact mem_union_left _ (mem_filter.mpr ⟨a,v⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨u,a⟩)
  have := (card_le_card split).trans (card_union_le _ _)
  have sub := card_sdiff_add_card_eq_card (show H ⊆ L from sdiff_subset)
  change 2*#(out G.Adj L p)+4 ≤ L.card+k+(2*i-9)
  omega
#print axioms grow
end SumnerLowDegree.FanChain
