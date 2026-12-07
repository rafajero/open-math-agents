import DegreeThree10
import Rows20
import SixHost
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round49 Sumner.Round54 Sumner.Round55 Sumner.Round56
open private exists_outDeg_ge_n_sub_one degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open Sumner.Round57 Sumner.Round61.N10
open private highExists from SelectCore
namespace Sumner.Round61.N10K5
def AtThree (E : Edges) (v : Nat) := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    Fintype.card V=18 → G.IsTournament → semi G 3 → ¬semi G 4 → CutConnected G → Embeds (Sumner.Round55.rowGraph 5 E v) G
def band : Nat → List Nat
  | 0 => [3, 14]
  | 1 => [9, 10, 11, 12, 13, 14]
  | 2 => [3, 4, 5, 6, 7, 8]
  | 3 => [6, 7, 8, 9, 10, 11, 12, 13]
  | _ => [4, 5, 6, 7, 8, 9, 10, 11]
theorem atDegree {E v} {c : Cut} {d : Nat} (cert : c.check 5 E v d=true) {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (sz : Fintype.card V=18) (t : G.IsTournament)
    (x : V) (deg : degreeS G true x=d) : Embeds (rowGraph 5 E v) G := by
  obtain ⟨a,b,⟨p⟩⟩ := c.sound cert
  have q := degree_sum_finset t univ x (mem_univ _)
  rw [card_univ,sz] at q
  change degreeS G true x+degreeS G false x=17 at q
  apply splitEmbedding _ G t p.root x p.side p.same p.incoming p.outgoing
  intro bit
  let N := univ.filter ((signed G bit).Adj x)
  have room : (if bit then c.right.h else c.left.h)≤Fintype.card ↥N := by
    rw [Fintype.card_coe]; cases bit
    · change c.left.h≤degreeS G false x; omega
    · change c.right.h≤degreeS G true x; omega
  exact monoBound (p.branches bit) room (restrict G N) (subTour t N) rfl
def useCuts (E : Edges) (v mode : Nat) (cs : List Cut) :=
  cs.all (fun c => Cut.check c 5 E v c.right.h) &&
  (band mode).all (fun d => cs.any (fun c => decide (c.left.h+d<18 ∧ c.right.h≤d)))
theorem useRows {E v m cs} (ok : useCuts E v m cs=true) : AtThree E v := by
  intro V _ _ G _ sz t lo ex conn
  obtain ⟨checked,good⟩ := Bool.and_eq_true_iff.mp ok
  have total (x : V) : degreeS G true x+degreeS G false x=17 := by
    have h := degree_sum_finset t univ x (mem_univ _); rwa [card_univ,sz] at h
  have rg (x : V) : 3≤degreeS G true x ∧ degreeS G true x≤14 := by
    have a := lo x; change 3≤degreeS G true x ∧ 3≤degreeS G false x at a
    have := total x; omega
  have run (x : V) (mem : degreeS G true x ∈ band m) : Embeds (Sumner.Round55.rowGraph 5 E v) G := by
    obtain ⟨c,hc,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp good _ mem)
    have hold := List.all_eq_true.mp checked _ hc
    apply atDegree (c:=c) (d:=degreeS G true x) _ G sz t x rfl
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hold).1,h⟩
  rcases m with _|m
  · by_contra no
    apply ex; intro x
    have hn : degreeS G true x≠3 := fun h => no (run x (by simp [h,band]))
    have hm : degreeS G true x≠14 := fun h => no (run x (by simp [h,band]))
    have := rg x; have := total x
    change 4≤degreeS G true x ∧ 4≤degreeS G false x; omega
  rcases m with _|m
  · obtain ⟨x,h⟩ := highExists (n:=10) (by decide) sz t true
    change 9≤degreeS G true x at h
    apply run x; have := rg x; simp only [band,List.mem_cons,List.not_mem_nil,or_false]; omega
  rcases m with _|m
  · obtain ⟨x,h⟩ := highExists (n:=10) (by decide) sz t false
    change 9≤degreeS G false x at h
    apply run x; have := rg x; have := total x; simp only [band,List.mem_cons,List.not_mem_nil,or_false]; omega
  rcases m with _|m
  · obtain ⟨x,a,b⟩ := useful G true sz t lo conn
    apply run x; simp only [band,List.mem_cons,List.not_mem_nil,or_false]; omega
  · obtain ⟨x,a,b⟩ := useful G false sz t lo conn
    apply run x; have := total x; simp only [band,List.mem_cons,List.not_mem_nil,or_false]; omega
structure Verified (E : Edges) where
  keys : Keys
  proof : ∀ v,keys.find v=some v → AtThree E v
def empty (E : Edges) : Verified E := ⟨.nil,by intro v h; simp [Keys.find] at h⟩
def insert {E} (v m : Nat) (cs : List Cut) (ok : useCuts E v m cs=true)
    (l r : Verified E) : Verified E := ⟨.node v l.keys r.keys,by
  intro j h
  simp only [Keys.find] at h
  split at h
  · rename_i eq; subst j; intro V _ _ G _ sz t lo ex conn; exact useRows ok G sz t lo ex conn
  · split at h
    · intro V _ _ G _ sz t lo ex conn; exact l.proof _ h G sz t lo ex conn
    · intro V _ _ G _ sz t lo ex conn; exact r.proof _ h G sz t lo ex conn⟩
inductive DataTree where
  | nil
  | node (v m : Nat) (cs : List Cut) (l r : DataTree)
def DataTree.keys : DataTree → Keys
  | .nil => .nil
  | .node v _ _ l r => .node v l.keys r.keys
def DataTree.check (E : Edges) : DataTree → Bool
  | .nil => true
  | .node v m cs l r => useCuts E v m cs && l.check E && r.check E
def DataTree.sound {E} (z : DataTree) (ok : z.check E=true)
     : Verified E := ⟨z.keys,by
  intro v h
  induction z with
  | nil => simp [DataTree.keys,Keys.find] at h
  | node a m cs l r il ir =>
    simp only [DataTree.check,Bool.and_eq_true] at ok
    simp only [DataTree.keys,Keys.find] at h
    split at h
    · rename_i eq; subst v
      intro V _ _ G _ sz t lo ex conn
      exact useRows ok.1.1 G sz t lo ex conn
    · split at h
      · exact il ok.1.2 h
      · exact ir ok.2 h⟩
end Sumner.Round61.N10K5
