import Sparse
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round49
open private degree_sum_finset two_mul_sum_inDeg_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open private splitCount tour from CopyHall
namespace Sumner.Round53
variable {P L V : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
  {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

def BudgetWitness (C : Digraph P) [DecidableRel C.Adj] (k : L → P × Bool)
    (a : P × Bool → ℕ) (S : Finset L) : Prop :=
  S.Nonempty ∧ (∀ p, (p,true)∈S.image k → (p,false)∉S.image k) ∧
  (∀ l∈S, a (k l) + (univ.filter fun z => (signed C (k l).2).Adj z (k l).1).card < S.card) ∧
  ∀ b j, ((groups k S b).filter (fun e => j≤a e)).card ≤ 2*(S.card-1-j)+1

theorem readBudget (k : L → P × Bool) (f : Copy C G) (m : Fintype.card P+5=n)
    (host : Fintype.card V=2*n-2) (hk : Fintype.card L=5) (t : G.IsTournament)
    (a : P × Bool → ℕ) (lo : ∀ p b, a (p,b)+Fintype.card P≤degreeS G b (f.val p)+1)
    (S : Finset L) (bad : (S.biUnion (choices G k f.val)).card<S.card) : BudgetWitness C k a S := by
  classical
  let K := used f.val
  let U := S.biUnion (choices G k f.val)
  have usedP (p : P) : f.val p∈K := mem_image_of_mem _ (mem_univ p)
  have size : K.card=Fintype.card P := by rw [show K=univ.image f.val from rfl,card_image_of_injective _ f.property,card_univ]
  have ext {p : P} {b : Bool} (h : (p,b)∈S.image k) : (free f.val).filter ((signed G b).Adj (f.val p)) ⊆ U := by
    obtain ⟨l,hl,eq⟩ := mem_image.mp h
    simpa only [choices,eq] using subset_biUnion_of_mem (choices G k f.val) hl
  have upper {p : P} {b : Bool} (h : (p,b)∈S.image k) :
      a (p,b)+(K.filter fun z => (signed G b).Adj z (f.val p)).card<S.card := by
    have pos := card_pos.mpr ⟨_,usedP p⟩
    have bal := degree_sum_finset (tour t b) K _ (usedP p)
    have cut := splitCount K ((signed G b).Adj (f.val p))
    have bound := card_le_card (ext h)
    change ((univ\K).filter _).card ≤ U.card at bound
    change U.card<S.card at bad
    change _+_=degreeS G b (f.val p) at cut
    have supply := lo p b
    omega
  have sep (p : P) (ep : (p,true)∈S.image k) (em : (p,false)∈S.image k) : False := by
    have cover : free f.val ⊆ U := by
      intro z hz
      have ne : f.val p≠z := fun e => (mem_sdiff.mp hz).2 (e ▸ usedP p)
      by_cases ed : G.Adj (f.val p) z
      · exact ext ep (mem_filter.mpr ⟨hz,ed⟩)
      · exact ext em (mem_filter.mpr ⟨hz,(t.2 z _ ne.symm).mpr ed⟩)
    have cc := card_le_card cover
    change (univ\K).card≤U.card at cc
    rw [card_sdiff_of_subset (subset_univ _),card_univ,host] at cc
    change U.card<S.card at bad
    have ss := card_le_univ S
    have pos := card_pos.mpr ⟨_,usedP p⟩
    omega
  refine ⟨card_pos.mp (by omega),sep,?_,?_⟩
  · intro l hl
    let p := (k l).1
    let b := (k l).2
    have emb : (univ.filter fun z => (signed C b).Adj z p).image f.val ⊆ K.filter (fun z => (signed G b).Adj z (f.val p)) := by
      rintro _ hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      refine mem_filter.mpr ⟨usedP z,?_⟩
      have arc := (mem_filter.mp hz).2
      cases h : b <;> simp [h] at arc ⊢ <;> exact f.val.map_adj' arc
    have count := card_le_card emb
    rw [card_image_of_injective _ f.property] at count
    exact lt_of_le_of_lt (Nat.add_le_add_left count _) (upper (mem_image_of_mem k hl))
  · intro b j
    let Q := (groups k S b).filter fun e => j≤a e
    let g (e : P × Bool) := f.val e.1
    let H := Q.image g
    have sz : H.card=Q.card := card_image_of_injOn (by
      intro x hx y hy h
      exact Prod.ext (f.property h) ((mem_filter.mp (mem_filter.mp hx).1).2.trans (mem_filter.mp (mem_filter.mp hy).1).2.symm))
    have sub : H⊆K := by rintro w hw; obtain ⟨e,_,rfl⟩ := mem_image.mp hw; exact usedP _
    have bound := sum_le_sum (s:=H) (f:=fun v => (H.filter (fun z => (signed G b).Adj z v)).card)
      (g:=fun _ => S.card-1-j) (by
        intro v hv
        obtain ⟨⟨p,c⟩,hp,rfl⟩ := mem_image.mp hv
        obtain ⟨hp,deg⟩ := mem_filter.mp hp
        obtain ⟨hp,eq⟩ := mem_filter.mp hp
        dsimp at eq; subst c
        have lim := upper hp
        apply (card_le_card (filter_subset_filter _ sub)).trans
        change (K.filter (fun z => (signed G b).Adj z (f.val p))).card ≤ _
        omega)
    simp only [sum_const,smul_eq_mul] at bound
    have total := two_mul_sum_inDeg_finset (tour t b) H
    apply parent_bound Q.card (S.card-1-j) 0
    rw [←sz,Nat.mul_zero,Nat.add_zero,←total,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 bound
end Sumner.Round53
