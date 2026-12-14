import UnionCore
import FillOne
/- L13. List extension with a separate allowance for colours already used
   on a precoloured region. Adapted from Reservoir.weighted. -/
namespace BurrP1.Twin.Thirteen
open Finset SimpleGraph
open scoped Classical
section Weighted
section listColor

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {p : ℕ} (hp : 0 < p) (lists : V → Finset (Fin p))

include hp in
private theorem listColor (S : Finset V)
    (hsmall : ∀ U ⊆ S, U.Nonempty →
        ∃ v ∈ U, (U.filter (G.Adj v)).card < (lists v).card) :
    ∃ c : V → Fin p, (∀ v ∈ S, c v ∈ lists v) ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → c v ≠ c w := by
  revert hsmall
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hsmall
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv, hvsmall⟩ := hsmall S Subset.rfl hS
      let R := S.erase v
      have hRS : R ⊆ S := erase_subset _ _
      obtain ⟨c, hc, hproper⟩ := ih R (erase_ssubset hv)
        (fun U hU hne => hsmall U (hU.trans hRS) hne)
      let used := (R.filter (G.Adj v)).image c
      have hused : used.card < (lists v).card :=
        (card_image_le.trans (card_le_card (filter_subset_filter _ hRS))).trans_lt hvsmall
      obtain ⟨a, ha, haven⟩ := exists_mem_notMem_of_card_lt_card hused
      refine ⟨fun w => if w = v then a else c w, ?_, ?_⟩
      · intro w hw
        by_cases hwv : w = v
        · simp [hwv, ha]
        · simpa [hwv] using hc w (mem_erase.mpr ⟨hwv, hw⟩)
      · intro x hx y hy hxy
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · subst x
          subst y
          exact (G.irrefl hxy).elim
        · subst x
          have hyR : y ∈ R := mem_erase.mpr ⟨hyv, hy⟩
          have hax : a ≠ c y := fun h => haven (mem_image.mpr
            ⟨y, mem_filter.mpr ⟨hyR, hxy⟩, h.symm⟩)
          simpa [hyv] using hax
        · subst y
          have hxR : x ∈ R := mem_erase.mpr ⟨hxv, hx⟩
          have hax : c x ≠ a := fun h => haven (mem_image.mpr
            ⟨x, mem_filter.mpr ⟨hxR, hxy.symm⟩, h⟩)
          simpa [hxv] using hax
        · simpa [hxv, hyv] using hproper x (mem_erase.mpr ⟨hxv, hx⟩)
            y (mem_erase.mpr ⟨hyv, hy⟩) hxy
    · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
      subst S
      exact ⟨fun _ => ⟨0, hp⟩, by simp, by simp⟩

end listColor
section Accounting
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem paint {B F : Finset V} {m : ℕ} (dis : Disjoint B F)
    (bill : V → Finset V) (f : V → Fin (2*m+1))
    (budget : ∀ x ∈ B, 2*(bill x \ F).card + ((bill x ∩ F).image f).card ≤ 2*m)
    (inside : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → y ∈ bill x ∨ x ∈ bill y)
    (cross : ∀ x ∈ B, ∀ y ∈ F, G.Adj x y → y ∈ bill x)
    (proper : ∀ x ∈ F, ∀ y ∈ F, G.Adj x y → f x ≠ f y) :
    ∃ g : V → Fin (2*m+1), (∀ x ∈ F, g x = f x) ∧
      ∀ x ∈ B ∪ F, ∀ y ∈ B ∪ F, G.Adj x y → g x ≠ g y := by
  classical
  let L (x : V) := (univ : Finset (Fin (2*m+1))) \ ((bill x ∩ F).image f)
  obtain ⟨g,hg,pg⟩ := listColor G (by omega) L B (by
    intro U sub ne
    let charge (x : V) := U.filter fun y => y ∈ bill x
    let recv (x : V) := U.filter fun y => x ∈ bill y
    have swap : ∑ x ∈ U, (recv x).card = ∑ x ∈ U, (charge x).card := by
      simp only [charge,recv,card_filter]
      exact sum_comm
    by_contra! bad
    have more : ∑ x ∈ U, (charge x).card < ∑ x ∈ U, (recv x).card := by
      apply sum_lt_sum_of_nonempty ne
      intro x hx
      have small : (U.filter (G.Adj x)).card ≤ (charge x).card + (recv x).card := by
        apply le_trans _ (card_union_le _ _)
        apply card_le_card
        intro y hy
        obtain ⟨yu,e⟩ := mem_filter.mp hy
        exact mem_union.mpr ((inside _ (sub hx) _ (sub yu) e).imp
          (fun h => mem_filter.mpr ⟨yu,h⟩) (fun h => mem_filter.mpr ⟨yu,h⟩))
      have tot : 2*(charge x).card + ((bill x ∩ F).image f).card ≤ 2*m := by
        have le : charge x ⊆ bill x \ F := fun y a => mem_sdiff.mpr
          ⟨(mem_filter.mp a).2,disjoint_left.mp dis (sub (mem_filter.mp a).1)⟩
        have := card_le_card le
        have := budget x (sub hx)
        omega
      have ld : 2*m+1 - ((bill x ∩ F).image f).card ≤ (L x).card := by
        unfold L
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      have := bad x hx
      omega
    exact (ne_of_lt more) swap.symm)
  have apart (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ F) (e : G.Adj x y) :
      g x ≠ f y := fun eq => (mem_sdiff.mp (hg x hx)).2 (mem_image.mpr
        ⟨y, mem_inter.mpr ⟨cross x hx y hy e,hy⟩,eq.symm⟩)
  refine ⟨fun x => if x ∈ F then f x else g x, fun x hx => if_pos hx,?_⟩
  intro x hx y hy e
  dsimp only
  split <;> rename_i a <;> split <;> rename_i b
  · exact proper _ a _ b e
  · exact (apart y ((mem_union.mp hy).resolve_right b) x a e.symm).symm
  · exact apart x ((mem_union.mp hx).resolve_right a) y b e
  · exact pg _ ((mem_union.mp hx).resolve_right a) _ ((mem_union.mp hy).resolve_right b) e
theorem biPaint {B F : Finset V} {m : ℕ} (dis : Disjoint B F)
    (bill spill exc : V → Finset V) (f : V → Fin (2*m+1))
    (budget : ∀ x ∈ B, 2*(bill x).card + (spill x).card + ((exc x).image f).card ≤ 2*m)
    (inside : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → y ∈ bill x ∨ x ∈ bill y ∨ y ∈ spill x)
    (cross : ∀ x ∈ B, ∀ y ∈ F, G.Adj x y → y ∈ bill x ∨ y ∈ spill x ∨ y ∈ exc x)
    (proper : ∀ x ∈ F, ∀ y ∈ F, G.Adj x y → f x ≠ f y) :
    ∃ g : V → Fin (2*m+1), (∀ x ∈ F, g x = f x) ∧
      ∀ x ∈ B ∪ F, ∀ y ∈ B ∪ F, G.Adj x y → g x ≠ g y := by
  classical
  let L (x : V) := (univ : Finset (Fin (2*m+1))) \ (((bill x ∪ spill x) ∩ F ∪ exc x).image f)
  obtain ⟨g,hg,pg⟩ := listColor G (by omega) L B (by
    intro U sub ne
    let charge (x : V) := U.filter fun y => y ∈ bill x
    let recv (x : V) := U.filter fun y => x ∈ bill y
    have swap : ∑ x ∈ U, (recv x).card = ∑ x ∈ U, (charge x).card := by
      simp only [charge,recv,card_filter]
      exact sum_comm
    by_contra! bad
    have more : ∑ x ∈ U, (charge x).card < ∑ x ∈ U, (recv x).card := by
      apply sum_lt_sum_of_nonempty ne
      intro x hx
      have small : (U.filter (G.Adj x)).card ≤ (charge x).card + (recv x).card + (spill x ∩ U).card := by
        apply le_trans _ ((card_union_le ((charge x) ∪ (recv x)) (spill x ∩ U)).trans
          (Nat.add_le_add_right (card_union_le _ _) _))
        apply card_le_card
        intro y hy
        obtain ⟨yu,e⟩ := mem_filter.mp hy
        rcases inside _ (sub hx) _ (sub yu) e with h|h|h
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨yu,h⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yu,h⟩))
        exact mem_union_right _ (mem_inter.mpr ⟨h,yu⟩)
      have sep (R : Finset V) : (R ∩ U).card+(R ∩ F).card ≤ R.card := by
        rw [← card_union_of_disjoint (dis.mono (Subset.trans inter_subset_right sub) inter_subset_right)]
        exact card_le_card (union_subset inter_subset_left inter_subset_left)
      have bound : (charge x).card + (bill x ∩ F).card ≤ (bill x).card := by
        apply le_trans _ (sep (bill x))
        exact Nat.add_le_add_right (card_le_card (fun _ h => mem_inter.mpr ⟨(mem_filter.mp h).2,(mem_filter.mp h).1⟩)) _
      have lim : (2*m+1) ≤ (L x).card + ((bill x ∩ F).card+(spill x ∩ F).card+((exc x).image f).card) := by
        have up : (((bill x ∪ spill x) ∩ F ∪ exc x).image f).card ≤
            (bill x ∩ F).card+(spill x ∩ F).card+((exc x).image f).card := by
          rw [union_inter_distrib_right,image_union]
          exact (card_union_le _ _).trans (Nat.add_le_add_right
            (card_image_le.trans (card_union_le _ _)) _)
        unfold L
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
        omega
      have := sep (spill x)
      have := budget x (sub hx)
      have := bad x hx
      omega
    exact (ne_of_lt more) swap.symm)
  have apart (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ F) (e : G.Adj x y) :
      g x ≠ f y := by
    intro eq
    apply (mem_sdiff.mp (hg x hx)).2
    refine mem_image.mpr ⟨y,?_,eq.symm⟩
    rcases cross x hx y hy e with h|h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_union_left _ h,hy⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_union_right _ h,hy⟩)
    exact mem_union_right _ h
  refine ⟨fun x => if x ∈ F then f x else g x, fun x hx => if_pos hx,?_⟩
  intro x hx y hy e
  dsimp only
  split <;> rename_i a <;> split <;> rename_i b
  · exact proper _ a _ b e
  · exact (apart y ((mem_union.mp hy).resolve_right b) x a e.symm).symm
  · exact apart x ((mem_union.mp hx).resolve_right a) y b e
  · exact pg _ ((mem_union.mp hx).resolve_right a) _ ((mem_union.mp hy).resolve_right b) e
end Accounting
end Weighted
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {r s t i j m : ℕ}
def flip (u v : V) := A v u
instance flipped : DecidableRel (flip A) := fun u v => inferInstanceAs (Decidable (A v u))

def Proper (S : Finset V) {n : ℕ} (f : V → Fin n) :=
  ∀ x ∈ S, ∀ y ∈ S, (fromRel A).Adj x y → f x ≠ f y

omit [Fintype V] in
theorem cheap (H : Finset V)
    (first : ∀ x ∈ H, (inc A H x).card < r)
    :
    ∃ f : V → Fin (2*(r-1)+1), Proper A H f := by
  let G := fromRel A
  have edge (x y : V) (e : G.Adj x y) := ((fromRel_adj _ _ _).mp e).2
  obtain ⟨f,_,ok⟩ := paint G (B:=H) (F:=∅) (m:=r-1) (by simp) (inc A H) (fun _ => ⟨0,by omega⟩)
    (by intro x hx; simp; have := first x hx;omega)
    (by
      intro x hx y hy e
      rcases edge x y e with h|h
      · exact .inr (mem_filter.mpr ⟨hx,h⟩)
      exact .inl (mem_filter.mpr ⟨hy,h⟩))
    (by simp) (by simp)
  exact ⟨f,by unfold Proper;simpa only [union_empty] using ok⟩

omit [Fintype V] [DecidableEq V] [DecidableRel A] in
theorem reverseProper {n : ℕ} {S : Finset V} {f : V → Fin n} (h : Proper (flip A) S f) :
    Proper A S f := by
  intro x hx y hy e
  obtain ⟨d,b⟩ := (fromRel_adj _ _ _).mp e
  exact h _ hx _ hy ((fromRel_adj _ _ _).mpr ⟨d,b.symm⟩)

def dim (r : ℕ) := 2*(r-1)+1
theorem dim_le (r : ℕ) (hr : 0 < r) : dim r ≤ 2*r := by unfold dim;omega
omit [Fintype V] [DecidableRel A] in
theorem combine {H K L : Finset V} {a b c : ℕ} (le : dim a + dim b + dim c ≤ 2*m+1)
    {f : V → Fin (dim a)} {g : V → Fin (dim b)} {h : V → Fin (dim c)}
    (pf : Proper A H f) (pg : Proper A K g) (ph : Proper A L h)
    (dis : Disjoint H K) :
    ∃ z : V → Fin (2*m+1), Proper A (H ∪ K ∪ L) z ∧
      (H.image z).card ≤ dim a ∧ (K.image z).card ≤ dim b ∧
      ((H ∪ K ∪ L).image z).card ≤ dim a + dim b + dim c := by
  let u : Fin (dim a) → Fin (2*m+1) := fun x => ⟨x.val,by omega⟩
  let v : Fin (dim b) → Fin (2*m+1) := fun x => ⟨dim a+x.val,by omega⟩
  let w : Fin (dim c) → Fin (2*m+1) := fun x => ⟨dim a+dim b+x.val,by omega⟩
  let z := fun x => if x ∈ H then u (f x) else if x ∈ K then v (g x) else w (h x)
  have ha : H.image z ⊆ univ.image u := by
    intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨f x,mem_univ _,by simp [z,hx]⟩
  have hb : K.image z ⊆ univ.image v := by
    intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨g x,mem_univ _,by simp [z,hx,disjoint_left.mp dis.symm hx]⟩
  have a1 := (card_le_card ha).trans card_image_le
  have b1 := (card_le_card hb).trans card_image_le
  simp only [card_univ,Fintype.card_fin] at a1 b1
  refine ⟨z,?_,a1,b1,?_⟩
  · intro x hx y hy e eq
    simp only [mem_union] at hx hy
    have ex := congrArg Fin.val eq
    unfold z at ex
    split_ifs at ex <;> simp only [u,v,w] at ex
    all_goals first
      | omega
      | exact pf _ (by assumption) _ (by assumption) e (Fin.ext ex)
      | exact pg _ (by assumption) _ (by assumption) e (Fin.ext (by omega))
      | exact ph _ (by tauto) _ (by tauto) e (Fin.ext (by omega))
  have sub : (H ∪ K ∪ L).image z ⊆ (H.image z ∪ K.image z) ∪ univ.image w := by
    intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases h0 : x ∈ H
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem z h0))
    by_cases h1 : x ∈ K
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem z h1))
    exact mem_union_right _ (mem_image.mpr ⟨h x,mem_univ _,by simp [z,h0,h1]⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add a1 b1))
      (card_image_le.trans (by simp))))

#print axioms listColor
#print axioms paint
#print axioms cheap
#print axioms reverseProper
#print axioms dim_le
#print axioms combine
#print axioms biPaint
end BurrP1.Twin.Thirteen
