import Cover
open Finset
namespace SumnerLowDegree.Sparse
open Degrees
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem supports (W C : Finset V) (sub : C ⊆ W) (k l : ℕ)
    (ok : ∀ r ∈ C, k ≤ (inc R W r).card ∧ l ≤ (out R W r).card) :
    ∃ P ⊆ W, C ⊆ P ∧ P.card ≤ C.card*(k+l+1) ∧
      ∀ r ∈ C, k ≤ (inc R P r).card ∧ l ≤ (out R P r).card := by
  classical
  have ex (r : V) : ∃ Q ⊆ W, Q.card ≤ k+l+1 ∧ (r ∈ C → r ∈ Q ∧
      k ≤ (inc R Q r).card ∧ l ≤ (out R Q r).card) := by
    by_cases a : r ∈ C
    · obtain ⟨I,i,ic⟩ := exists_subset_card_eq (ok r a).1
      obtain ⟨O,o,oc⟩ := exists_subset_card_eq (ok r a).2
      refine ⟨insert r (I ∪ O),insert_subset (sub a)
        (union_subset (i.trans (filter_subset _ _)) (o.trans (filter_subset _ _))),
        by have u := card_insert_le r (I ∪ O); have v := card_union_le I O; omega,
        fun _ => ⟨mem_insert_self _ _,?_,?_⟩⟩
      · rw [← ic]
        exact card_le_card fun x m => mem_filter.mpr
          ⟨mem_insert_of_mem (mem_union_left _ m),(mem_filter.mp (i m)).2⟩
      · rw [← oc]
        exact card_le_card fun x m => mem_filter.mpr
          ⟨mem_insert_of_mem (mem_union_right _ m),(mem_filter.mp (o m)).2⟩
    exact ⟨∅,empty_subset _,by simp,fun m => (a m).elim⟩
  choose f fs fc fh using ex
  refine ⟨C.biUnion f,?_,fun r hr => mem_biUnion.mpr ⟨r,hr,(fh r hr).1⟩,?_,?_⟩
  · intro v hv
    obtain ⟨x,_,m⟩ := mem_biUnion.mp hv
    exact fs x m
  · exact (card_biUnion_le (s:=C) (t:=f)).trans
      (sum_le_card_nsmul C (fun r => (f r).card) (k+l+1) (fun r _ => fc r))
  intro r hr
  have m : f r ⊆ C.biUnion f := fun x h => mem_biUnion.mpr ⟨r,hr,h⟩
  exact ⟨(fh r hr).2.1.trans (card_le_card (filter_subset_filter _ m)),
    (fh r hr).2.2.trans (card_le_card (filter_subset_filter _ m))⟩

def loss (k l : ℕ) := (2*k-1)+(2*l-1)
def Budget (N k l p b : ℕ) : Prop :=
  p ≤ N ∧ loss k l < N ∧
  ∀ D g : ℕ, N ≤ D → D < 2*N → g ≤ D → D ≤ g + loss k l →
  ∃ t h u : ℕ, Safe g (loss k l) u t (2*N-1-D) ∧
    max p ((t+h)*(k+l+1) + loss k l + g / 2^h) + u + b < 2*N

theorem few (T : Tour R) (W : Finset V) (k : ℕ) :
    (W.filter fun r => (out R W r).card < k).card ≤ 2*k-1 := by
  by_cases pos : 0 < k
  · have := FanReservoir.low_score_card_lt_on R T W pos
    omega
  have eq : (W.filter fun r => (out R W r).card < k)=∅ :=
    eq_empty_iff_forall_notMem.mpr fun r hr => by have := (mem_filter.mp hr).2; omega
  rw [eq,card_empty]; omega

theorem seats (T : Tour R) (S : Finset V) (N k l p b : ℕ)
    (sz : S.card=2*N) (budget : Budget N k l p b) :
    ∃ y ∈ S, ∃ P ⊆ out R S y, p ≤ P.card ∧ ∃ Z ⊆ S.erase y, Z.card=b ∧ Disjoint P Z ∧
      ∀ z ∈ Z, ∃ r ∈ P, R r z ∧ k ≤ (inc R P r).card ∧ l ≤ (out R P r).card := by
  obtain ⟨pN,large,calcB⟩ := budget
  obtain ⟨y,hy,top⟩ := exists_max_image S (fun x => (out R S x).card) (card_pos.mp (by omega))
  let W := out R S y
  let X := inc R S y
  have D : N ≤ W.card := by
    have h : S ⊆ S.filter (fun x => (out R S x).card ≤ W.card) :=
      fun x hx => mem_filter.mpr ⟨hx,top x hx⟩
    have := (card_le_card h).trans (Terminal.low R T S W.card)
    omega
  have sx : W.card + X.card + 1 = S.card := Degrees.split R T hy
  let E := (W.filter fun r => (inc R W r).card < k) ∪ (W.filter fun r => (out R W r).card < l)
  have ec : E.card ≤ loss k l := (card_union_le _ _).trans
    (Nat.add_le_add (few (fun x y => R y x) (Reversal.reverseTour R T) W k) (few R T W l))
  let G := W \ E
  have gw : G ⊆ W := sdiff_subset
  have ge : W.card ≤ G.card+E.card := card_le_card_sdiff_add_card
  obtain ⟨t,h,u,ok,room⟩ := calcB W.card G.card D (by omega) (card_le_card gw) (by omega)
  rw [show 2*N-1-W.card=X.card by omega] at ok
  obtain ⟨C,cg,cc,L,_,lc,hit⟩ := outer R T S y hy top G gw (card_pos.mp (by omega))
    (loss k l) (ge.trans (Nat.add_le_add_left ec _)) u t X (Subset.refl _) ok
  obtain ⟨F,fg,fc,M,mg,mc,inside⟩ := inner R T G h
  have ml : M.card ≤ G.card / 2^h := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < (2 : ℕ)))).mpr (by rw [Nat.mul_comm]; exact mc)
  have good := union_subset cg fg
  have scores (r : V) (m : r ∈ C ∪ F) : k ≤ (inc R W r).card ∧ l ≤ (out R W r).card := by
    obtain ⟨a,d⟩ := mem_sdiff.mp (good m)
    exact ⟨le_of_not_gt fun v => d (mem_union_left _ (mem_filter.mpr ⟨a,v⟩)),
      le_of_not_gt fun v => d (mem_union_right _ (mem_filter.mpr ⟨a,v⟩))⟩
  obtain ⟨Q,qw,sub,qc,score⟩ := supports R W _ (good.trans gw) k l scores
  have ew : E ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
  have mw : M ⊆ W := mg.trans gw
  let H := Q ∪ E ∪ M
  have hw : H ⊆ W := union_subset (union_subset qw ew) mw
  have hc : H.card ≤ (t+h)*(k+l+1)+loss k l+G.card / 2^h := by
    have c := Nat.mul_le_mul_right (k+l+1) ((card_union_le C F).trans (Nat.add_le_add cc fc))
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (qc.trans c) ec)) ml)
  obtain ⟨P,hp,pw,pc⟩ := exists_subsuperset_card_eq hw (le_max_right p H.card)
    (max_le (pN.trans D) (card_le_card hw))
  have qp : Q ⊆ P := fun x hx => hp (mem_union_left _ (mem_union_left _ hx))
  have perm : C ∪ F ⊆ P := sub.trans qp
  have ps : P ⊆ S.erase y := by
    intro r hr
    obtain ⟨rs,yr⟩ := mem_filter.mp (pw hr)
    exact mem_erase.mpr ⟨by rintro rfl; exact T.1 _ yr,rs⟩
  have c1 : (S.erase y \ P).card ≤ ((S.erase y \ P) \ L).card+L.card := card_le_card_sdiff_add_card
  rw [card_sdiff_of_subset ps,card_erase_of_mem hy] at c1
  obtain ⟨Z,zs,zc⟩ := exists_subset_card_eq (show b ≤ ((S.erase y \ P) \ L).card by omega)
  refine ⟨y,hy,P,pw,by omega,Z,zs.trans (sdiff_subset.trans sdiff_subset),zc,
    disjoint_sdiff.mono_right (zs.trans sdiff_subset),?_⟩
  intro z hz
  obtain ⟨m,no⟩ := mem_sdiff.mp (zs hz)
  obtain ⟨a,outP⟩ := mem_sdiff.mp m
  obtain ⟨ne,zIn⟩ := mem_erase.mp a
  have find : ∃ r ∈ C ∪ F, R r z := by
    by_cases zy : R z y
    · obtain ⟨r,hr,v⟩ := hit z (mem_filter.mpr ⟨zIn,zy⟩) no
      exact ⟨r,mem_union_left _ hr,v⟩
    have g : z ∈ G := mem_sdiff.mpr ⟨mem_filter.mpr ⟨zIn,(T.2 y z ne.symm).mpr zy⟩,
      fun e => outP (hp (mem_union_left _ (mem_union_right _ e)))⟩
    obtain ⟨r,hr,v⟩ := inside z g (fun e => outP (hp (mem_union_right _ e)))
      (fun e => outP (perm (mem_union_right _ e)))
    exact ⟨r,mem_union_right _ hr,v⟩
  obtain ⟨r,hr,v⟩ := find
  exact ⟨r,perm hr,v,(score r hr).1.trans (card_le_card (filter_subset_filter _ qp)),
    (score r hr).2.trans (card_le_card (filter_subset_filter _ qp))⟩
#print axioms supports
#print axioms few
#print axioms seats
end SumnerLowDegree.Sparse
