import Cut18
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round49 Sumner.Round54 Sumner.Round55 Sumner.Round56
open private exists_outDeg_ge_n_sub_one degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round57
def cuts : Witness → List Cut
  | .ends a b => [a,b]
  | .upper a b c d => [a,b,c,d]
def fits (w : Witness) (d : Nat) := (cuts w).any fun c => decide (c.left.h+d<18 ∧ c.right.h≤d)
def passes (w : Witness) := (fits w 4 && fits w 13) ||
    ([5,6,7,8,9,10,11,12] : List Nat).all (fits w) ||
    ([9,10,11,12,13] : List Nat).all (fits w)
def exactRow (E : Edges) (v : Nat) := ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj], Fintype.card V=18 → G.IsTournament → semi G 4 →
    ¬semi G 5 → MixedDegree G → Embeds (rowGraph 5 E v) G

theorem actual {w : Witness} {E v} (ok : w.check 5 E v=true) {c : Cut} (mem : c∈cuts w) :
    Nonempty (Pivot (rowGraph 5 E v) c.left.h c.right.h) := by
  cases w with
  | ends a b =>
    simp only [Witness.check,Bool.and_eq_true] at ok
    simp [cuts] at mem
    rcases mem with rfl|rfl
    · exact (Cut.sound ok.1).2.2
    · exact (Cut.sound ok.2).2.2
  | upper a b c d =>
    simp only [Witness.check,Bool.and_eq_true] at ok
    simp [cuts] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact (Cut.sound ok.1.1.1).2.2
    · exact (Cut.sound ok.1.1.2).2.2
    · exact (Cut.sound ok.1.2).2.2
    · exact (Cut.sound ok.2).2.2

theorem row_of_pass {w : Witness} {E v} (ok : w.check 5 E v=true) (pass : passes w=true) : exactRow E v := by
  intro V _ _ G _ sz t lo ex mix
  have total (x : V) : degreeS G true x+degreeS G false x=17 := by
    have a := degree_sum_finset t univ x (mem_univ _)
    rwa [card_univ,sz] at a
  have rangeD (x : V) : 4≤degreeS G true x ∧ degreeS G true x≤13 := by
    have a := lo x
    change 4≤degreeS G true x ∧ 4≤degreeS G false x at a
    have := total x; omega
  have supply : ∃ x : V, fits w (degreeS G true x)=true := by
    simp only [passes,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true] at pass
    rcases pass with (ends|middle)|high
    · by_contra! no
      apply ex
      intro x
      have ne4 : degreeS G true x≠4 := by intro e; have := no x; simp [e,ends.1] at this
      have ne13 : degreeS G true x≠13 := by intro e; have := no x; simp [e,ends.2] at this
      have := rangeD x; have := total x
      change 5≤degreeS G true x ∧ 5≤degreeS G false x
      omega
    · obtain ⟨x,a,b⟩ := mix
      exact ⟨x,middle _ (by have := rangeD x; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)⟩
    · obtain ⟨x,hx⟩ := exists_outDeg_ge_n_sub_one (n:=10) (by decide) G sz t
      change 9≤degreeS G true x at hx
      exact ⟨x,high _ (by have := rangeD x; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)⟩
  obtain ⟨x,hx⟩ := supply
  obtain ⟨c,hc,h⟩ := List.any_eq_true.mp hx
  obtain ⟨a,b⟩ := of_decide_eq_true h
  obtain ⟨p⟩ := actual ok hc
  apply splitEmbedding _ G t p.root x p.side p.same p.incoming p.outgoing
  intro bit
  let N := univ.filter ((signed G bit).Adj x)
  have room : (if bit then c.right.h else c.left.h)≤Fintype.card ↥N := by
    rw [Fintype.card_coe]; cases bit
    · change c.left.h≤degreeS G false x; have := total x; omega
    · exact b
  exact monoBound (p.branches bit) room (restrict G N) (subTour t N) rfl

def allPass : Evidence → Bool
  | .nil => true
  | .node w l r => passes w && allPass l && allPass r
theorem covered {E} (ev : Evidence) {k : Keys} (ok : ev.check 5 E k=true) (p : allPass ev=true) {v} (hit : k.find v=some v) : exactRow E v := by
  induction ev generalizing k with
  | nil => cases k <;> simp_all [Keys.find,Evidence.check]
  | node w l r il ir =>
    cases k with
    | nil => simp [Keys.find] at hit
    | node x a b =>
      simp only [Evidence.check,allPass,Bool.and_eq_true] at ok p
      by_cases eq : v=x
      · subst v; exact row_of_pass ok.1.1 p.1.1
      · simp only [Keys.find,if_neg eq] at hit
        split at hit
        · exact il ok.1.2 p.1.2 hit
        · exact ir ok.2 p.2 hit
end Sumner.Round57
