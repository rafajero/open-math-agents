import Cut18
open Finset Digraph Sumner.Repeated Sumner.Round49 Sumner.Round57 Sumner.Eight.Helpers
open private tour from CopyHall
open private two_mul_sum_outDeg_finset degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round60
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
abbrev cls (b : Bool) := univ.filter (fun v : V => degreeS G b v=4)
theorem boundClass (b : Bool) (t : G.IsTournament) : (cls G b).card≤9 := by
  let A := cls G b
  have le := sum_le_sum (s:=A) (g:=fun _ => 4) (fun v hv => show (A.filter ((signed G b).Adj v)).card≤4 from
    (card_le_card (filter_subset_filter _ (subset_univ A))).trans (le_of_eq (mem_filter.mp hv).2))
  have sum := two_mul_sum_outDeg_finset (tour t b) A
  simp only [sum_const,nsmul_eq_mul] at le
  change A.card≤9
  by_contra! no
  have p : A.card-1+1=A.card := by omega
  change (∑ w∈A,(A.filter ((signed G b).Adj w)).card)≤A.card*4 at le
  have := Nat.mul_le_mul_left A.card (show 9≤A.card-1 by omega)
  omega
theorem connectedClass (b : Bool) (sz : Fintype.card V=20) (t : G.IsTournament) (c : CutConnected G) :
    (cls G b).card≤8 := by
  let A := cls G b
  have ub := boundClass G b t
  by_contra! no
  have nine : A.card=9 := by change (cls G b).card=9; omega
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
  have val : (∑ v∈A,(univ.filter ((signed G b).Adj v)).card)=A.card*4 := by
    calc
      _ = ∑ _v∈A, 4 := sum_congr rfl fun _ hv => (mem_filter.mp hv).2
      _ = _ := by simp
  have ins := two_mul_sum_outDeg_finset (tour t b) A
  rw [val,nine] at less
  rw [nine] at ins
  omega
theorem totalD (sz : Fintype.card V=20) (t : G.IsTournament) (v : V) :
    degreeS G true v+degreeS G false v=19 := by
  have h := degree_sum_finset t univ v (mem_univ _); rwa [card_univ,sz] at h
def middle := univ.filter (fun v : V => 5≤degreeS G true v ∧ degreeS G true v≤14)
theorem middleBound (sz : Fintype.card V=20) (t : G.IsTournament) (lo : semi G 4) {k}
    (cap : ∀ b,(cls G b).card≤k) : 20-2*k≤(middle G).card := by
  classical
  have eq : middle G=(cls G true ∪ cls G false)ᶜ := by
    ext x; have := totalD G sz t x; have h := lo x
    change 4≤degreeS G true x ∧ 4≤degreeS G false x at h
    simp [middle,cls]; omega
  rw [eq,card_compl,sz]; have := card_union_le (cls G true) (cls G false)
  have := cap true; have := cap false; omega
theorem middleTwo (sz : Fintype.card V=20) (t : G.IsTournament) (lo : semi G 4) :
    2≤(middle G).card := middleBound G sz t lo (k:=9) (fun b => boundClass G b t)
theorem middleFour (sz : Fintype.card V=20) (t : G.IsTournament) (lo : semi G 4) (c : CutConnected G) :
    4≤(middle G).card := middleBound G sz t lo (k:=8) (fun b => connectedClass G b sz t c)

theorem useful (b : Bool) (sz : Fintype.card V=20) (t : G.IsTournament) (lo : semi G 4) (c : CutConnected G) :
    ∃ x : V,6≤degreeS G b x ∧ degreeS G b x≤14 := by
  classical
  by_contra! no
  let A := cls G (!b)
  have top (v : V) (hv : v∈A) : degreeS G b v=15 := by
    have := totalD G sz t v; have h := (mem_filter.mp hv).2
    change degreeS G (!b) v=4 at h; cases b <;> simp at h ⊢ <;> omega
  have other (v : V) (hv : v∈Aᶜ) : degreeS G b v≤5 := by
    have h := mem_compl.mp hv; change v∉cls G (!b) at h
    have n : degreeS G (!b) v≠4 := fun eq => h (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have d := totalD G sz t v; have low := lo v; have hn := no v
    change 4≤degreeS G true v ∧ 4≤degreeS G false v at low
    cases b <;> simp at n hn ⊢ <;> omega
  have eq := two_mul_sum_outDeg_finset (tour t b) (univ : Finset V)
  rw [card_univ,sz] at eq
  change 2*(∑ v : V,degreeS G b v)=20*19 at eq
  have p := sum_add_sum_compl A (fun v => degreeS G b v)
  have a := sum_le_sum (s:=A) (g:=fun _ => 15) (fun v h => (top v h).le)
  have d := sum_le_sum (s:=Aᶜ) (g:=fun _ => 5) other
  simp only [sum_const,nsmul_eq_mul,card_compl,sz] at a d
  change (∑ v∈A,degreeS G b v)≤A.card*15 at a
  change (∑ v∈Aᶜ,degreeS G b v)≤(20-A.card)*5 at d
  have ub : A.card≤8 := connectedClass G _ sz t c
  omega
end Sumner.Round60
