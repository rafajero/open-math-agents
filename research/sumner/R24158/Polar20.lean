import Cut18
open Digraph Finset SumnerUniversalTournamentConjecture Sumner.Round49 Sumner.Eight.Helpers
open private two_mul_sum_outDeg_finset degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round58
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
def Polar := ∀ v : V, degreeS G true v=5 ∨ degreeS G true v=14

theorem five_arcs (size : Fintype.card V=20) (t : G.IsTournament) (p : Polar G) :
    let A := univ.filter fun x => degreeS G true x=5
    A.card=10 ∧ Aᶜ.card=10 ∧ (∑ x∈A,(Aᶜ.filter (G.Adj x)).card)=5 := by
  classical
  intro A
  have memA (v : V) : v∈A ↔ degreeS G true v=5 := by simp [A]
  have total := two_mul_sum_outDeg_finset t (univ : Finset V)
  rw [card_univ,size] at total
  change 2*(∑ v : V, degreeS G true v)=20*(20-1) at total
  have ca : (∑ v∈A,degreeS G true v)=A.card*5 := by
    calc
      _ = ∑ _v∈A, 5 := sum_congr rfl fun v hv => (memA v).mp hv
      _ = _ := by simp
  have cb : (∑ v∈Aᶜ,degreeS G true v)=Aᶜ.card*14 := by
    calc
      _ = ∑ _v∈Aᶜ, 14 := sum_congr rfl fun v hv => (p v).resolve_left (fun eq => (mem_compl.mp hv) ((memA v).mpr eq))
      _ = _ := by simp
  have part := sum_add_sum_compl A (fun v => degreeS G true v)
  rw [ca,cb,card_compl,size] at part
  have small : A.card≤20 := size ▸ A.card_le_univ
  have ten : A.card=10 := by omega
  have inner := two_mul_sum_outDeg_finset t A
  rw [ten] at inner
  refine ⟨ten,by rw [card_compl,size,ten],?_⟩
  have split (x : V) : (A.filter (G.Adj x)).card+(Aᶜ.filter (G.Adj x)).card=degreeS G true x := by
    rw [←card_union_of_disjoint (Finset.disjoint_left.mpr (fun _ hi hj => (mem_compl.mp (mem_filter.mp hj).1) (mem_filter.mp hi).1)),
        ←filter_union,union_compl]
    rfl
  have eq := sum_congr (s₁:=A) rfl (fun x _ => split x)
  rw [sum_add_distrib,ca,ten] at eq
  omega

theorem bridge (sz : Fintype.card V=20) (t : G.IsTournament) (p : Polar G) :
    ∃ x y, degreeS G true x=5 ∧ degreeS G true y=14 ∧ G.Adj x y := by
  classical
  let A := univ.filter fun x => degreeS G true x=5
  have ct := (five_arcs G sz t p).2.2
  change (∑ x∈A,(Aᶜ.filter (G.Adj x)).card)=5 at ct
  by_contra! no
  have zero (x : V) (hx : x∈A) : (Aᶜ.filter (G.Adj x)).card=0 := by
    apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨out,adj⟩ := mem_filter.mp hy
    have a := (mem_filter.mp hx).2
    have b := (p y).resolve_left (fun eq => mem_compl.mp out (mem_filter.mpr ⟨mem_univ _,eq⟩))
    exact no x y a b adj
  rw [sum_eq_zero zero] at ct; omega
end Sumner.Round58
