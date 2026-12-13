import Both23
import Support23
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.FanChain
open Degrees Run
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

def TwoWays (G : Digraph V) [DecidableRel G.Adj] (k m a : ℕ) : Prop :=
  ∀ Z : Finset V, Z.card ≤ 2*k+4+m → ∃ z ∉ Z, ∀ c ∈ Z, G.Adj z c →
    (m ≤ #(inc G.Adj Z c) ∨ a+m ≤ #(inc G.Adj univ c)) →
    #(out G.Adj Z c) < k ∧ #(out G.Adj univ c) < a+k

omit [DecidableEq V] in
theorem oneWay {k m a : ℕ} (bad : TwoWays G k m a) : Trapped G k m a := by
  intro Z size
  obtain ⟨z,nz,h⟩ := bad Z size
  exact ⟨z,nz,fun c hc w b => (h c hc w b).1⟩
#print axioms oneWay

omit [DecidableEq V] [Fintype V] in
theorem commonSub (L P : Finset V) : Common G.Adj L P ⊆ L := filter_subset _ _
#print axioms commonSub

def fee23 (d : ℕ) := d*(d+1)/2-d

set_option maxHeartbeats 1600000 in
theorem forbid (T : G.IsTournament) {k m a : ℕ} (bad : TwoWays G k m a)
    {S : Finset V} (size : S.card ≤ m)
    (safe : ∀ c ∈ S, a+m ≤ #(inc G.Adj univ c))
    (mass : k ≤ #(Common G.Adj univ S))
    (cost : fee23 (m-S.card) ≤ k+4)
    (P : Finset V) (inside : P ⊆ Common G.Adj univ S)
    (high : ∀ c ∈ P, a+k ≤ #(out G.Adj univ c)) :
    2*k+5 ≤ #(Common G.Adj (Common G.Adj univ S) P)+P.card+fee23 (m-S.card) := by
  let L := Common G.Adj univ S
  let U := Common G.Adj L P
  have sub : U ⊆ L := commonSub L P
  by_contra! small
  change U.card+P.card+fee23 (m-S.card) < 2*k+5 at small
  have room : max k #(P ∪ U) ≤ L.card :=
    max_le mass (card_le_card (union_subset inside sub))
  obtain ⟨J,subJ,jl,jc⟩ := exists_subsuperset_card_eq (union_subset inside sub)
    (le_max_right k _) room
  let Z := S ∪ J
  obtain ⟨H,bound,protect⟩ := protectSet T Z (m-S.card) S subset_union_left
  have budget : #(Z ∪ H) ≤ 2*k+4+m := by
    have q := card_union_le P U
    have r := card_union_le S J
    have w := card_union_le Z H
    change Z.card ≤ _ at r
    unfold fee23 at *
    omega
  obtain ⟨z,nz,fail⟩ := bad (Z ∪ H) budget
  have outZ := (not_or.mp (mt mem_union.mpr nz)).1
  have ns : z ∉ S := fun h => outZ (mem_union_left _ h)
  have nj : z ∉ J := fun h => outZ (mem_union_right _ h)
  have zl : z ∈ L := by
    simp only [L,Common,mem_filter]
    refine ⟨mem_univ _,?_⟩
    intro c hc
    apply (T.2 c z (fun e => ns (e ▸ hc))).mpr
    intro edge
    have short := (fail c (mem_union_left _ (mem_union_left _ hc)) edge (Or.inr (safe c hc))).1
    have j : J ⊆ out G.Adj (Z ∪ H) c := fun y hy =>
      mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ hy),dominates (jl hy) c hc⟩
    have := card_le_card j
    omega
  apply nj
  apply subJ
  apply mem_union_right
  simp only [U,Common,mem_filter]
  refine ⟨zl,?_⟩
  intro c hc
  have cj := subJ (mem_union_left _ hc)
  have cz : c ∈ Z := mem_union_right _ cj
  apply (T.2 c z (fun e => nj (e ▸ cj))).mpr
  intro edge
  have full := protect c cz (inside hc) z nz edge
  rw [Nat.sub_add_cancel size] at full
  exact (fail c (mem_union_left _ cz) edge (Or.inl full)).2.not_ge (high c hc)
#print axioms forbid
end SumnerLowDegree.FanChain
