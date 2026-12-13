import Defer21
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees Run
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
def SeededAt (G : Digraph V) (x : V) (P : Finset V) : Prop :=
  x ∈ P ∧ ∀ q ∈ P, q=x ∨ G.Adj x q

theorem forceLargeTight (T : G.IsTournament) {k s : ℕ} {x : V} (bad : Tight G k s x)
    (P : Finset V) (p : V) (hp : p ∈ Common G.Adj univ P)
    (root : SeededAt G x (insert p P))
    (big : k+1 ≤ #(Common G.Adj univ P)) (many : k ≤ #(out G.Adj univ p))
    (gap : P.card+s ≤ #(out G.Adj (Common G.Adj univ P) p)+2) :
    2*k+3 ≤ #(Common G.Adj univ (insert p P)) + #(insert p P)+s := by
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
  change P.card+s ≤ #(out G.Adj L p)+2 at gap
  have ot : (L.erase p) ∩ out G.Adj univ p = out G.Adj L p := by
    ext z
    by_cases h : z=p
    · subst z; simp [out,T.1]
    simp only [out,mem_inter,mem_erase,mem_filter]
    exact ⟨fun u => ⟨u.1.2,u.2.2⟩,fun u => ⟨⟨h,u.1⟩,mem_univ _,u.2⟩⟩
  obtain ⟨J,sj,jl,jo,jc⟩ := Leaves.pools (show k ≤ (L.erase p).card by
    have := card_erase_add_one hp; omega) many
  rw [ot] at sj jc
  let Z := insert p P ∪ J
  obtain ⟨z,nz,hz⟩ := bad Z (mem_union_left _ root.1) (by unfold Z; have := card_union_le (insert p P) J; omega)
  obtain ⟨a,b⟩ := not_or.mp (mt mem_union.mpr nz)
  obtain ⟨q,hq,rq⟩ := hit G.Adj T hp (mem_univ z) a (fun e => b (sj e))
  apply (hz q (mem_union_left _ hq) (root.2 q hq) rq).not_ge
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
#print axioms forceLargeTight
set_option maxHeartbeats 1500000 in
theorem advanceTight (T : G.IsTournament) {k s : ℕ} {x : V} (bad : Tight G k s x)
    (five : 5 ≤ k) (few : #{z | #(out G.Adj univ z) < k} ≤ k-3)
    (P : Finset V) (root : SeededAt G x P) (limit : 3*(P.card+s) < k+11)
    (big : 2*k+3 ≤ #(Common G.Adj univ P)+P.card+s) :
    ∃ Q : Finset V, SeededAt G x Q ∧ Q.card=P.card+1 ∧ 2*k+3 ≤ #(Common G.Adj univ Q)+Q.card+s ∧
      2*#(Common G.Adj univ Q)+4 ≤ #(Common G.Adj univ P)+k+(2*(P.card+s)-5) := by
  let L := Common G.Adj univ P
  change 2*k+3 ≤ L.card+P.card+s at big
  let A := univ.filter fun z => #(out G.Adj univ z) < k
  let B := L.filter fun z => #(out G.Adj L z) < P.card+s-2
  change A.card ≤ k-3 at few
  have bc : B.card ≤ 2*(P.card+s)-5 := by
    by_cases h : 0 < P.card+s-2
    · have := FanReservoir.low_score_card_lt_on G.Adj T L h
      change B.card < 2*(P.card+s-2) at this
      omega
    simp [B,show P.card+s-2=0 by omega]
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
  have gap : P.card+s-2 ≤ #(out G.Adj L p) := le_of_not_gt fun h =>
    no (mem_union_right _ (mem_filter.mpr ⟨pl,h⟩))
  have np : p ∉ P := fun e => T.1 p (dominates pl p e)
  have rt : SeededAt G x (insert p P) := by
    refine ⟨mem_insert_of_mem root.1,?_⟩
    intro q h
    rcases mem_insert.mp h with rfl|h
    · exact Or.inr (dominates pl x root.1)
    exact root.2 q h
  refine ⟨insert p P,rt,card_insert_of_notMem np,forceLargeTight T bad P p pl rt
    (show k+1 ≤ L.card by omega) many (show P.card+s ≤ #(out G.Adj L p)+2 by omega),?_⟩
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
  change 2*#(out G.Adj L p)+4 ≤ L.card+k+(2*(P.card+s)-5)
  omega
#print axioms advanceTight
set_option maxHeartbeats 1500000 in
theorem seededTight (T : G.IsTournament) {k s : ℕ} (x : V) (high : k ≤ #(out G.Adj univ x))
    (bad : Tight G k s x) (five : 5 ≤ k) (room : k+1 ≤ Fintype.card V) (sk : s ≤ k)
    (few : #{z | #(out G.Adj univ z) < k} ≤ k-3)
    (i : ℕ) (start : 3 ≤ i) (limit : 3*(i+s) ≤ k+13) :
    ∃ P : Finset V, SeededAt G x P ∧ P.card=i ∧ 2*k+3 ≤ #(Common G.Adj univ P)+i+s ∧
      2^i*(#(Common G.Adj univ P)+13)+2*k+4*s ≤ 2*#(out G.Adj univ x)+32+2^i*(k+2*(i+s)) := by
  induction i, start using Nat.le_induction with
  | base =>
    have mass : #(Common G.Adj univ {x}) = #(out G.Adj univ x) := by
      congr 1
      ext v
      simp [Common,out]
    have rt : SeededAt G x {x} := by simp [SeededAt]
    have b := forceLargeTight T bad ∅ x (by simp [Common]) rt (by simpa [Common] using room) high (by simp [Common];omega)
    have a : #({x} : Finset V)=1 := card_singleton _
    obtain ⟨B,rb,d,e,f⟩ := advanceTight T bad five few {x} rt (by omega) b
    obtain ⟨C,rc,g,h,j⟩ := advanceTight T bad five few B rb (by omega) e
    refine ⟨C,rc,by omega,by omega,?_⟩
    rw [show (2:ℕ)^3=8 by decide]
    omega
  | succ i hi ih =>
    obtain ⟨P,rp,a,b,c⟩ := ih (by omega)
    obtain ⟨Q,rq,d,e,f⟩ := advanceTight T bad five few P rp (by omega) (by rwa [a])
    refine ⟨Q,rq,by omega,by omega,?_⟩
    have step : 2*(#(Common G.Adj univ Q)+13)+(k+2*(i+s)) ≤
        (#(Common G.Adj univ P)+13)+2*(k+2*(i+1+s)) := by omega
    have aux := Nat.mul_le_mul_left (2^i) step
    rw [Nat.mul_add, Nat.mul_add (2^i) (#(Common G.Adj univ P)+13),
      ← Nat.mul_assoc, ← Nat.mul_assoc (2^i) 2 (k+2*(i+1+s))] at aux
    rw [pow_succ]
    omega
#print axioms seededTight

theorem gapScoreTight (T : G.IsTournament) {k s : ℕ} (x : V) (high : k ≤ #(out G.Adj univ x))
    (bad : Tight G k s x) (five : 5 ≤ k) (room : k+1 ≤ Fintype.card V) (sk : s ≤ k)
    (few : #{z | #(out G.Adj univ z) < k} ≤ k-3)
    (i : ℕ) (start : 3 ≤ i) (limit : 3*(i+s) ≤ k+13) :
    2^i*(k+16-3*(i+s))+2*k+4*s ≤ 2*#(out G.Adj univ x)+32 := by
  obtain ⟨P,_,_,b,c⟩ := seededTight T x high bad five room sk few i start limit
  have aux := Nat.mul_le_mul_left (2^i)
    (show (k+16-3*(i+s))+(k+2*(i+s)) ≤ #(Common G.Adj univ P)+13 by omega)
  rw [Nat.mul_add] at aux
  omega
#print axioms gapScoreTight
end SumnerLowDegree.FanChain
