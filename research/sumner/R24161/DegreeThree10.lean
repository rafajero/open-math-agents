import Cut18
open Finset Digraph Sumner.Repeated Sumner.Round49 Sumner.Round57 Sumner.Eight.Helpers
open private tour from CopyHall
open private two_mul_sum_outDeg_finset degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round61.N10
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
abbrev cls (b : Bool) := univ.filter (fun v : V => degreeS G b v=3)
theorem boundClass (b : Bool) (t : G.IsTournament) : (cls G b).card≤7 := by
  let A := cls G b
  have le := sum_le_sum (s:=A) (g:=fun _ => 3) (fun v hv => show (A.filter ((signed G b).Adj v)).card≤3 from
    (card_le_card (filter_subset_filter _ (subset_univ A))).trans (le_of_eq (mem_filter.mp hv).2))
  have sum := two_mul_sum_outDeg_finset (tour t b) A
  simp only [sum_const,nsmul_eq_mul] at le
  change A.card≤7
  by_contra! no
  have p : A.card-1+1=A.card := by omega
  change (∑ w∈A,(A.filter ((signed G b).Adj w)).card)≤A.card*3 at le
  have := Nat.mul_le_mul_left A.card (show 7≤A.card-1 by omega)
  omega
theorem connectedClass (b : Bool) (sz : Fintype.card V=18) (t : G.IsTournament) (c : CutConnected G) :
    (cls G b).card≤6 := by
  let A := cls G b
  have ub := boundClass G b t
  by_contra! no
  have nine : A.card=7 := by change (cls G b).card=7; omega
  have nc : Aᶜ.card=11 := by rw [card_compl,sz,nine]
  have crossing : ∃ x∈A, ∃ y, y∉A ∧ (signed G b).Adj x y := by
    cases b
    · obtain ⟨x,hx,y,hy,h⟩ := c A (card_pos.mp (by omega)) (fun e => by rw [e,card_univ,sz] at nine; omega)
      exact ⟨x,hx,y,hy,h⟩
    · obtain ⟨y,hy,x,hx,h⟩ := c Aᶜ (card_pos.mp (by omega)) (fun e => by rw [e,card_univ,sz] at nc; omega)
      exact ⟨x,by simpa using hx,y,(mem_compl.mp hy),h⟩
  obtain ⟨x,hx,y,hy,h⟩ := crossing
  have sub (v : V) := filter_subset_filter ((signed G b).Adj v) (subset_univ A)
  have lt : (A.filter ((signed G b).Adj x)).card < (univ.filter ((signed G b).Adj x)).card := by
    apply card_lt_card (ssubset_of_subset_of_ne (sub x) ?_)
    intro eq; exact hy (mem_filter.mp (eq ▸ (mem_filter.mpr ⟨mem_univ _,h⟩ : y∈univ.filter ((signed G b).Adj x)))).1
  have less := sum_lt_sum (s:=A) (fun v _ => card_le_card (sub v)) ⟨x,hx,lt⟩
  have val : (∑ v∈A,(univ.filter ((signed G b).Adj v)).card)=A.card*3 := by
    calc
      _ = ∑ _v∈A, 3 := sum_congr rfl fun _ hv => (mem_filter.mp hv).2
      _ = _ := by simp
  have ins := two_mul_sum_outDeg_finset (tour t b) A
  rw [val,nine] at less
  rw [nine] at ins
  omega
theorem totalD (sz : Fintype.card V=18) (t : G.IsTournament) (v : V) :
    degreeS G true v+degreeS G false v=17 := by
  have h := degree_sum_finset t univ v (mem_univ _); rwa [card_univ,sz] at h
theorem useful (b : Bool) (sz : Fintype.card V=18) (t : G.IsTournament) (lo : semi G 3) (c : CutConnected G) :
    ∃ x : V,6≤degreeS G b x ∧ degreeS G b x≤13 := by
  classical
  by_contra! no
  let A := cls G (!b)
  have top (v : V) (hv : v∈A) : degreeS G b v=14 := by
    have := totalD G sz t v; have h := (mem_filter.mp hv).2
    change degreeS G (!b) v=3 at h; cases b <;> simp at h ⊢ <;> omega
  have other (v : V) (hv : v∈Aᶜ) : degreeS G b v≤5 := by
    have h := mem_compl.mp hv; change v∉cls G (!b) at h
    have n : degreeS G (!b) v≠3 := fun eq => h (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have d := totalD G sz t v; have low := lo v; have hn := no v
    change 3≤degreeS G true v ∧ 3≤degreeS G false v at low
    cases b <;> simp at n hn ⊢ <;> omega
  have eq := two_mul_sum_outDeg_finset (tour t b) (univ : Finset V)
  rw [card_univ,sz] at eq
  change 2*(∑ v : V,degreeS G b v)=18*17 at eq
  have p := sum_add_sum_compl A (fun v => degreeS G b v)
  have a := sum_le_sum (s:=A) (g:=fun _ => 14) (fun v h => (top v h).le)
  have d := sum_le_sum (s:=Aᶜ) (g:=fun _ => 5) other
  simp only [sum_const,nsmul_eq_mul,card_compl,sz] at a d
  change (∑ v∈A,degreeS G b v)≤A.card*14 at a
  change (∑ v∈Aᶜ,degreeS G b v)≤(18-A.card)*5 at d
  have ub : A.card≤6 := connectedClass G _ sz t c
  omega
end Sumner.Round61.N10
