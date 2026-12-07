import BalancedSix
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round49
open private tour splitCount from CopyHall
open private highExists from SelectCore
open private degree_sum_finset two_mul_sum_outDeg_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round50
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

theorem countHigh (b : Bool) (hn : 11≤n) (cap : n≤14) (host : Fintype.card V=2*n-2)
    (t : G.IsTournament) (hs : semi G (n-5)) :
    ∃ x, ∃ H : Finset V, n-1≤degreeS G b x ∧ ((highSet G n b).card≤5 → (if 13≤n then 9 else 6)≤H.card) ∧
      ((highSet G n b).card≤(if n≤12 then 5 else 7) →
        (if n=11 then 8 else if n=12 then 10 else if n=13 then 7 else 9)≤H.card) ∧
      ∀ y∈H, (signed G b).Adj x y ∧ n-3≤degreeS G b y := by
  classical
  let d := degreeS G b
  obtain ⟨v,hv⟩ := highExists (by omega) host t b
  obtain ⟨x,_,mx⟩ := exists_max_image univ d ⟨v,mem_univ _⟩
  have hi : n-1≤d x := hv.trans (mx v (mem_univ _))
  let L := univ.filter fun z => d z<n-3
  let A := univ.filter fun z => n-1≤d z
  have point (z : V) : d z+(if d z<n-3 then 2 else 0) ≤
      (n-2)+(if n-1≤d z then d x-(n-2) else 0) := by
    have le := mx z (mem_univ _)
    split_ifs <;> omega
  have cnt := sum_le_sum (s:=univ) (fun z _ => point z)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite] at cnt
  change (∑ z, d z)+L.card*2 ≤ Fintype.card V*(n-2)+A.card*(d x-(n-2)) at cnt
  have tot := two_mul_sum_outDeg_finset (tour t b) (univ : Finset V)
  change 2*(∑ z, d z)=_ at tot
  rw [card_univ,host] at tot
  rw [host] at cnt
  have ds := degree_sum_finset (tour t b) univ x (mem_univ x)
  rw [card_univ,host] at ds
  have other : n-5≤(univ.filter fun z => (signed G b).Adj z x).card := by
    cases b <;> first | exact (hs _).1 | exact (hs _).2
  change d x + _ = _ at ds
  let H := (univ\L).filter ((signed G b).Adj x)
  have split := splitCount L ((signed G b).Adj x)
  change H.card + _=d x at split
  have lim := card_filter_le L ((signed G b).Adj x)
  refine ⟨x,H,hi,?_,?_,?_⟩
  · intro few
    have up := Nat.mul_le_mul_right (d x-(n-2)) (show A.card≤5 from few)
    have casesN : n=11 ∨ n=12 ∨ n=13 ∨ n=14 := by omega
    rcases casesN with rfl|rfl|rfl|rfl <;> norm_num at cnt tot ds hi other up <;> (first | change 6≤H.card | change 9≤H.card) <;> omega
  · intro few
    have up := Nat.mul_le_mul_right (d x-(n-2)) (show A.card≤(if n≤12 then 5 else 7) from few)
    have casesN : n=11 ∨ n=12 ∨ n=13 ∨ n=14 := by omega
    rcases casesN with rfl|rfl|rfl|rfl <;> norm_num at cnt tot ds hi other <;>
      (first | change _ ≤ 5 * _ at up | change _ ≤ 7 * _ at up) <;> norm_num at up <;>
      (first | change 8≤H.card | change 10≤H.card | change 7≤H.card | change 9≤H.card) <;> omega
  · intro y hy
    obtain ⟨hl,edge⟩ := mem_filter.mp hy
    exact ⟨edge,le_of_not_gt (fun h => (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

theorem reserveSix (b : Bool) (hn : 11≤n) (host : Fintype.card V=2*n-2)
    (t : G.IsTournament) (many : 6≤(highSet G n b).card) :
    ∃ R H : Finset V, R ⊆ highSet G n b ∧ Disjoint R H ∧ 6≤H.card ∧
      ∀ y∈H, 2≤(R.filter (fun x => (signed G b).Adj x y)).card := by
  classical
  obtain ⟨R,sub,sz⟩ := exists_subset_card_eq many
  let A := signed G b
  let U := univ\R
  let d (y : V) := (R.filter (fun x => A.Adj x y)).card
  let H := U.filter (fun y => 2≤d y)
  have lo := sum_le_sum (s:=R) (fun x hx => (mem_filter.mp (sub hx)).2)
  have split : (∑ x∈R, (U.filter (A.Adj x)).card)+(∑ x∈R, (R.filter (A.Adj x)).card) =
      ∑ x∈R, degreeS G b x := by
    rw [←sum_add_distrib]; exact sum_congr rfl (fun x _ => splitCount R (A.Adj x))
  have swap : (∑ x∈R, (U.filter (A.Adj x)).card)=∑ y∈U, d y := by
    simp only [d,card_filter]; exact sum_comm
  rw [swap] at split
  have inner := two_mul_sum_outDeg_finset (tour t b) R
  change 2*(∑ x∈R, (R.filter (A.Adj x)).card)=_ at inner
  rw [sz] at inner
  have point (y : V) : d y≤1+(if 2≤d y then 5 else 0) := by
    have h := card_filter_le R (fun x => A.Adj x y); change d y≤_ at h; rw [sz] at h
    split_ifs <;> omega
  have up := sum_le_sum (s:=U) (fun y _ => point y)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite,mul_one] at up
  change (∑ y∈U, d y) ≤ U.card+H.card*5 at up
  have u : U.card=2*n-2-6 := by dsimp [U]; rw [card_sdiff_of_subset (subset_univ _),card_univ,host,sz]
  simp only [sum_const,nsmul_eq_mul,sz] at lo
  change 6*(n-1) ≤ ∑ x∈R, degreeS G b x at lo
  refine ⟨R,H,sub,?_,by omega,fun y hy => (mem_filter.mp hy).2⟩
  exact disjoint_left.mpr (fun y hr hh => (mem_sdiff.mp (mem_filter.mp hh).1).2 hr)
end Sumner.Round50
