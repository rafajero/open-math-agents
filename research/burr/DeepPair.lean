import MixedBound
/- Two disjoint sets of incoming parents on a central arc.
   All parents will be chosen in the same pool F. -/
namespace BurrP1.Twin.Deep
open Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {r s m l : ℕ}

def Pair (F : Finset V) (r s : ℕ) :=
  ∃ x y : V, ∃ P Q : Finset V, A x y ∧ P ⊆ inc A F x ∧ Q ⊆ inc A F y ∧
     P.card = r ∧ Q.card = s ∧ Disjoint P Q ∧ x ∉ Q

omit [Fintype V] in
theorem first {F : Finset V} {x y : V} (edge : A x y)
    (p : r ≤ (inc A F x).card)
    (q : r+s+1 ≤ (inc A F y).card) : Pair A F r s := by
  obtain ⟨P,hp,ps⟩ := exists_subset_card_eq p
  have b : s ≤ (inc A F y \ insert x P).card := by
    have := card_sdiff_add_card_inter (inc A F y) (insert x P)
    have c : (inc A F y ∩ insert x P).card ≤ (insert x P).card := card_le_card inter_subset_right
    have := card_insert_le x P
    omega
  obtain ⟨Q,hq,qs⟩ := exists_subset_card_eq b
  refine ⟨x,y,P,Q,edge,hp,hq.trans sdiff_subset,ps,qs,?_,?_⟩
  · exact Finset.disjoint_left.mpr (fun _ h t => (mem_sdiff.mp (hq t)).2 (mem_insert_of_mem h))
  exact fun h => (mem_sdiff.mp (hq h)).2 (mem_insert_self _ _)

omit [Fintype V] in
theorem second {F : Finset V} {x y : V} (edge : A x y) (xf : x ∉ F)
    (p : r+s ≤ (inc A F x).card)
    (q : s ≤ (inc A F y).card) : Pair A F r s := by
  obtain ⟨Q,hq,qs⟩ := exists_subset_card_eq q
  have b : r ≤ (inc A F x \ Q).card := by
    have := card_sdiff_add_card_inter (inc A F x) Q
    have c : (inc A F x ∩ Q).card ≤ Q.card := card_le_card inter_subset_right
    omega
  obtain ⟨P,hp,ps⟩ := exists_subset_card_eq b
  exact ⟨x,y,P,Q,edge,hp.trans sdiff_subset,hq,ps,qs,
    Finset.disjoint_left.mpr (fun _ h t => (mem_sdiff.mp (hp h)).2 t),
    fun h => xf (mem_filter.mp (hq h)).1⟩

def Heavy (F : Finset V) (t : ℕ) :=
  (univ \ F).filter fun y => t ≤ (inc A F y).card

theorem shade (F : Finset V) (no : ¬ Pair A F r s)
    (pr : 0 < r) (room : r+(r+s) ≤ m) :
    ∃ c : V → Fin (2*m+1), Proper A (Heavy A F (r+s) ∪ F) c ∧
      ((Heavy A F (r+s)).image c).card ≤ 1 := by
  let H := Heavy A F (r+s)
  let W := Weak A F r
  let G := F \ W
  have hx (x) (h : x ∈ H) : x ∉ F ∧ r+s ≤ (inc A F x).card :=
    ⟨(mem_sdiff.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have easy : Proper A H (fun _ => (⟨0,by decide⟩ : Fin (dim 1))) := by
    intro x h y k e
    obtain ⟨i,j⟩ := hx x h
    obtain ⟨u,v⟩ := hx y k
    rcases ((fromRel_adj _ _ _).mp e).2 with t|t
    · exact (no (second A t i j (by omega))).elim
    exact (no (second A t u v (by omega))).elim
  have weak : W ⊆ F := filter_subset _ _
  obtain ⟨f,hf⟩ := cheap A W (r:=r) (fun x h =>
    lt_of_le_of_lt (card_le_card (filter_subset_filter _ weak)) (mem_filter.mp h).2)
  have low (x) (h : x ∈ G) : (inc A G x).card < r+s+1 := by
    by_contra! more
    have many : r+s+1 ≤ (inc A F x).card :=
      more.trans (card_le_card (filter_subset_filter _ sdiff_subset))
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (inc A G x).card by omega)
    obtain ⟨u,e⟩ := mem_filter.mp hy
    obtain ⟨yf,yw⟩ := mem_sdiff.mp u
    exact no (first A e (le_of_not_gt (fun q => yw (mem_filter.mpr ⟨yf,q⟩))) many)
  obtain ⟨g,hg⟩ := cheap A G low
  obtain ⟨c,pc,hc,_⟩ := combine A (a:=1) (b:=r) (c:=r+s+1) (m:=m)
    (by unfold dim;omega) easy hf hg
    (Finset.disjoint_left.mpr (fun x h t => (hx x h).1 (weak t)))
  rw [union_assoc,show W ∪ G = F by exact union_sdiff_of_subset weak] at pc
  exact ⟨c,pc,hc⟩

#print axioms first
#print axioms second
#print axioms shade
end BurrP1.Twin.Deep
