import Glue
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round49
open private two_mul_sum_outDeg_finset degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round57
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
def CutConnected : Prop := ∀ A : Finset V, A.Nonempty → A≠univ → ∃ u∈A, ∃ v, v∉A ∧ G.Adj v u
def H2Connected : Prop := ∀ S : Finset V, S.card≤1 → ∀ A : Finset V, Disjoint S A → A.Nonempty →
    S∪A≠univ → ∃ u∈A, ∃ v, v∉S ∧ v∉A ∧ G.Adj v u
theorem cut_of_H2 (strong : H2Connected G) : CutConnected G := by
  intro A ne prop
  obtain ⟨u,hu,v,_,hv,e⟩ := strong ∅ (by simp) A (by simp) ne (by simpa using prop)
  exact ⟨u,hu,v,hv,e⟩

def MixedDegree : Prop := ∃ v : V, degreeS G true v≠4 ∧ degreeS G true v≠13

theorem mixed_of_cut (size : Fintype.card V=18) (t : G.IsTournament) (strong : CutConnected G) : MixedDegree G := by
  classical
  by_contra no
  have only (v : V) : degreeS G true v=4 ∨ degreeS G true v=13 := by
    by_cases h : degreeS G true v=4
    · exact Or.inl h
    · exact Or.inr (by by_contra hn; exact no ⟨v,h,hn⟩)
  let A := univ.filter (fun v => degreeS G true v=4)
  have memA (v : V) : v∈A ↔ degreeS G true v=4 := by simp [A]
  have total := two_mul_sum_outDeg_finset t (univ : Finset V)
  rw [card_univ,size] at total
  change 2*(∑ v : V, degreeS G true v)=18*(18-1) at total
  have ca : (∑ v∈A,degreeS G true v)=A.card*4 := by
    calc
      _ = ∑ _v∈A, 4 := sum_congr rfl fun v hv => (memA v).mp hv
      _ = _ := by simp
  have cb : (∑ v∈Aᶜ,degreeS G true v)=Aᶜ.card*13 := by
    calc
      _ = ∑ _v∈Aᶜ, 13 := sum_congr rfl fun v hv => (only v).resolve_left (fun eq => (mem_compl.mp hv) ((memA v).mpr eq))
      _ = _ := by simp
  have part := sum_add_sum_compl A (fun v => degreeS G true v)
  rw [ca,cb,card_compl,size] at part
  have nine : A.card=9 := by omega
  have nine' : Aᶜ.card=9 := by rw [card_compl,size,nine]
  obtain ⟨u,hu,v,hv,e⟩ := strong Aᶜ (card_pos.mp (by omega)) (by intro eq; rw [eq,card_univ,size] at nine'; omega)
  have va : v∈A := by simpa using hv
  have ua := mem_compl.mp hu
  have le (w : V) : (A.filter (G.Adj w)).card ≤ degreeS G true w :=
    card_le_card (filter_subset_filter (G.Adj w) (subset_univ A))
  have strict : (A.filter (G.Adj v)).card < degreeS G true v := by
    apply card_lt_card
    exact ssubset_of_subset_of_ne (filter_subset_filter _ (subset_univ A)) (fun eq =>
      ua (mem_filter.mp (eq ▸ (mem_filter.mpr ⟨mem_univ u,e⟩ : u∈univ.filter (G.Adj v)))).1)
  have less := sum_lt_sum (s:=A) (fun w _ => le w) ⟨v,va,strict⟩
  have inner := two_mul_sum_outDeg_finset t A
  rw [nine] at inner
  rw [ca,nine] at less
  omega

theorem mixed_reverse (size : Fintype.card V=18) (t : G.IsTournament) (mix : MixedDegree G) (b : Bool) :
    MixedDegree (Sumner.Round55.reverseIf b G) := by
  obtain ⟨x,a,c⟩ := mix
  cases b
  · exact ⟨x,a,c⟩
  · have s := degree_sum_finset t univ x (mem_univ _)
    rw [card_univ,size] at s
    change degreeS G true x + degreeS G false x=18-1 at s
    exact ⟨x,(by change degreeS G false x≠4; omega),(by change degreeS G false x≠13; omega)⟩
end Sumner.Round57
