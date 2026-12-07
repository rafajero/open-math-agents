import Eight
import SeedCore
import SevenPinned
open Sumner.Eight Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private adj_or_rev_orient degree_sum_finset core_isTree leaf_parent_exists
  exists_outDeg_ge_n_sub_one exists_inDeg_ge_n_sub_one no_adjacent_leaves unique_neighbor
  adj_or_rev_tourn not_adj_rev_tourn ne_of_adj_tourn two_mul_sum_inDeg_finset two_mul_sum_outDeg_finset
  embeds_of_master_hall_criterion leaf_partition_sum from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Seven.Repair
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj]

variable {D G} {n : ℕ} (hn : 2 ≤ n) (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hV : Fintype.card V = 2*n-2) (hG : G.IsTournament) (hc : 2 ≤ n-(leaves D).card)

private abbrev rev {α : Type} (G : Digraph α) : Digraph α := ⟨fun x y => G.Adj y x⟩
include hW hD hV hG hc in
theorem highBranch (hk : (leaves D).card = 7) (hs : semi G (n-5))
    (unit : ∀ v ∈ core D, pos D v + neg D v ≤ 1)
    (P Q : ℕ) (pr : P=4 ∧ Q=3 ∨ P=3 ∧ Q=4)
    (hp : (∑ v ∈ core D, pos D v)=P) (hq : (∑ v ∈ core D, neg D v)=Q)
    (size : (if P=4 then 10 else 16) ≤ (highOut G n).card) (up : n≤17) : Embeds D G := by
  classical
  obtain ⟨i,hi,pi⟩ := supported (C := core D) (f := pos D) (by omega)
  obtain ⟨T,ht,ho⟩ := hD
  have ce (w : W) : w ∈ core D ↔ T.degree w ≠ 1 := by
    have eq : T.neighborFinset w = univ.filter (fun z => D.Adj w z ∨ D.Adj z w) := by
      ext z
      simp only [mem_neighborFinset,mem_filter,mem_univ,true_and]
      exact ⟨adj_or_rev_orient ho,fun h => h.elim (ho.1 _ _) (fun e => (ho.1 _ _ e).symm)⟩
    simp only [core,mem_filter,mem_univ,true_and,←eq,card_neighborFinset_eq_degree]
  have sets : (↑(core D) : Set W) = {w | T.degree w ≠ 1} := Set.ext ce
  have nonempty : Nonempty {w | T.degree w ≠ 1} := ⟨⟨i,(ce i).mp hi⟩⟩
  have tree := core_isTree T ht nonempty
  rw [←sets] at tree
  let C : Digraph ↥(core D) := ⟨fun x y => D.Adj x.val y.val⟩
  have ct : IsOrientedTree C := ⟨T.induce (↑(core D) : Set W),tree,fun _ _ e => ho.1 _ _ e,fun _ _ e => ho.2 _ _ e⟩
  have partition : (leaves D).card + (core D).card = n := by
    simpa [leaves,core,hW] using card_filter_add_card_filter_not (s := (univ : Finset W))
      (p := fun w => (univ.filter (fun z => D.Adj w z ∨ D.Adj z w)).card=1)


  let M := univ.filter (fun x : ↥(core D) => 0<pos D x.val)
  let K := univ.filter (fun x : ↥(core D) => 0<neg D x.val)
  have cnt (f : W → ℕ) (u : ∀ x∈core D, f x≤1) :
      (univ.filter (fun x : ↥(core D) => 0<f x.val)).card = ∑ x∈core D, f x := by
    rw [card_filter,←sum_attach (core D) f]
    change (∑ x ∈ (core D).attach, if 0<f x.val then (1:ℕ) else 0) = _
    apply sum_congr rfl; intro x hx; have := u x.val x.property; split <;> omega
  have mc : M.card=P := (cnt (pos D) (fun x hx => by have := unit x hx; omega)).trans hp
  have kc : K.card=Q := (cnt (neg D) (fun x hx => by have := unit x hx; omega)).trans hq
  obtain ⟨a,b,c,ha,hb,hc',ab,ac,bc⟩ := two_lt_card_iff.mp (show 2<K.card by omega)
  have dis (w) (h : w∈K) : w∉M := by
    intro h'; have := (mem_filter.mp h).2; have := (mem_filter.mp h').2; have := unit w.val w.property; omega
  have cw := Fintype.card_coe (core D)
  have co : C.IsOrientation (T.induce (↑(core D) : Set W)) :=
    ⟨fun _ _ e => ho.1 _ _ e,fun _ _ e => ho.2 _ _ e⟩
  obtain ⟨x,hx,y,hy,xy,f,inj,fx,fy,good⟩ := seedCore tree co hG M (decide (P=4))
    (by split <;> simp_all) (by change Fintype.card ↥(core D) ≤ 10; omega)
    a b c ab ac bc ⟨dis _ ha,dis _ hb,dis _ hc'⟩ (highOut G n) (by simpa using size)
    (fun v => ⟨(show Fintype.card ↥(core D)+1 ≤ n-5 by omega).trans (hs v).1,
      (show Fintype.card ↥(core D)+1 ≤ n-5 by omega).trans (hs v).2⟩)
  apply embeds_seven_pinned hW ⟨T,ht,ho⟩ hV hG hc hk hs unit P Q pr.symm hp hq f inj
    (fun _ _ e => f.map_adj' e) x y xy (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · intro eq z w v hz hw hv bad
    have seteq : ({a,b,c} : Finset ↥(core D)) = K := by
      apply eq_of_subset_of_card_le
      · intro q h; simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl <;> assumption
      · have sz3 : ({a,b,c} : Finset ↥(core D)).card=3 := by simp [ab,ac,bc]
        omega
    have cl (k : ↥(core D)) (h : 0<neg D k.val) : k=a ∨ k=b ∨ k=c := by
      have m : k∈K := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [←seteq] at m; simpa only [mem_insert,mem_singleton] using m
    exact good (decide_eq_true eq) (badPerm (f:=fun w => f w) (cl z hz) (cl w hw) (cl v hv) bad)
  · intro w hw; rcases mem_insert.mp hw with e|e
    · subst w; exact (mem_filter.mp fx).2
    · rw [mem_singleton] at e; subst w; exact (mem_filter.mp fy).2

include hW hD hV hG hc in
theorem embeds_three_four_H2 (cap : n+4 ≤ 3*(leaves D).card)
    (hk : (leaves D).card=7) (hs : semi G (n-5))
    (unit : ∀ w ∈ core D, pos D w + neg D w ≤ 1)
    (profile : (∑ w ∈ core D, pos D w)=3 ∨ (∑ w ∈ core D, pos D w)=4) : Embeds D G := by
  classical
  let P := ∑ w∈core D, pos D w
  let Q := ∑ w∈core D, neg D w
  change P=3 ∨ P=4 at profile
  have partition : (leaves D).card + (core D).card = n := by
    simpa [leaves,core,hW] using card_filter_add_card_filter_not (s := (univ : Finset W))
      (p := fun w => (univ.filter (fun z => D.Adj w z ∨ D.Adj z w)).card=1)
  have part := leaf_partition_sum D hW hD hc
  change (leaves D).card = ∑ p ∈ core D, (pos D p + neg D p) at part
  have upper := sum_le_sum unit
  rw [sum_const,smul_eq_mul,mul_one] at upper
  have kbound : (leaves D).card ≤ (core D).card := part.trans_le upper
  rw [sum_add_distrib] at part
  change (leaves D).card=P+Q at part
  have pr : P=4 ∧ Q=3 ∨ P=3 ∧ Q=4 := by omega
  have lo : 14≤n := by omega
  have up : n≤17 := by omega
  let : DecidableRel (rev G).Adj := fun x y => inferInstanceAs (Decidable (G.Adj y x))
  let : DecidableRel (rev D).Adj := fun x y => inferInstanceAs (Decidable (D.Adj y x))
  have hgr : (rev G).IsTournament := ⟨hG.1,fun x y h => hG.2 y x h.symm⟩
  have cover : (univ : Finset V) ⊆ highOut G n ∪ highOut (rev G) n := by
    intro x hx
    have eq := degree_sum_finset hG univ x hx
    rw [card_univ,hV] at eq
    simp only [highOut,mem_union,mem_filter,mem_univ,true_and]
    change n-1 ≤ _ ∨ n-1 ≤ (univ.filter (fun z => G.Adj z x)).card
    omega
  have total := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ,hV] at total
  by_cases big : (if P=4 then 10 else 16) ≤ (highOut G n).card
  · exact highBranch hW hD hV hG hc hk hs unit P Q pr rfl rfl big up
  · have big' : (if Q=4 then 10 else 16) ≤ (highOut (rev G) n).card := by
      rcases pr with ⟨p,q⟩|⟨p,q⟩ <;> simp [p,q] at * <;> omega
    have l : leaves (rev D) = leaves D := by
      ext x; simp only [leaves,mem_filter,mem_univ,true_and]; simp only [or_comm]
    have c : core (rev D) = core D := by
      ext x; simp only [core,mem_filter,mem_univ,true_and]; simp only [or_comm]
    have p (x : W) : pos (rev D) x = neg D x := by unfold pos neg; rw [l]
    have q (x : W) : neg (rev D) x = pos D x := by unfold pos neg; rw [l]
    have tr : IsOrientedTree (rev D) := by
      obtain ⟨T,ht,ho⟩ := hD
      exact ⟨T,ht,(fun x y h => (ho.1 y x h).symm),fun x y e => ho.2 y x e.symm⟩
    obtain ⟨f,inj⟩ := highBranch hW tr hV hgr (by rwa [l]) (by rwa [l])
      (fun x => ⟨(hs x).2,(hs x).1⟩) (by simpa only [c,p,q,Nat.add_comm] using unit)
      Q P (by omega) (by simp only [c,p,Q]) (by simp only [c,q,P]) big' up
    exact ⟨⟨f.toFun,fun {_ _} h => f.map_adj' h⟩,inj⟩
end Sumner.Seven.Repair
#check Sumner.Seven.Repair.embeds_three_four_H2
#print axioms Sumner.Seven.Repair.embeds_three_four_H2
