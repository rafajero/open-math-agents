import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Order.Interval.Finset.Nat

/-! BURR-P01.1. A fixed exterior, two adjacent centres, and opposite leaf classes.
The exterior is excluded from S. Candidate sets X,Y encode compatibility with
all prescribed arcs to the exterior. A solution leaves every exterior image fixed.
Adapted listColor and allocate from Air-crypto PR #175414 via BurrExchange.
-/
namespace BurrBoundary
open Finset SimpleGraph
open scoped Classical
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
theorem allocate {V : Type} [DecidableEq V] (L R : Finset V) {r s : ℕ}
    (hL : r ≤ L.card) (hR : s ≤ R.card) (hUnion : r+s ≤ (L ∪ R).card) :
    ∃ X ⊆ L, ∃ Y ⊆ R, X.card = r ∧ Y.card = s ∧ Disjoint X Y := by
  have hchoose : ∃ X ⊆ L, X.card = r ∧ s ≤ (R \ X).card := by
    by_cases hdis : r ≤ (L \ R).card
    · obtain ⟨X, hX, hc⟩ := exists_subset_card_eq hdis
      refine ⟨X, hX.trans sdiff_subset, hc, ?_⟩
      have hRsub : R ⊆ R \ X := by
        intro x hx
        exact mem_sdiff.mpr ⟨hx, fun h => (mem_sdiff.mp (hX h)).2 hx⟩
      exact hR.trans (card_le_card hRsub)
    · have ht : r - (L \ R).card ≤ (L ∩ R).card := by
        have h := card_sdiff_add_card_inter L R
        omega
      obtain ⟨W, hW, hc⟩ := exists_subset_card_eq ht
      have hdisjoint : Disjoint (L \ R) W := disjoint_left.mpr
        (fun x hx hxW => (mem_sdiff.mp hx).2 (mem_inter.mp (hW hxW)).2)
      have hWsub : W ⊆ R := fun _ hx => (mem_inter.mp (hW hx)).2
      refine ⟨(L \ R) ∪ W, union_subset sdiff_subset (fun _ hx => (mem_inter.mp (hW hx)).1),
        by rw [card_union_of_disjoint hdisjoint, hc]; omega, ?_⟩
      have he : R \ ((L \ R) ∪ W) = R \ W := by
        ext x
        simp
        grind
      rw [he, card_sdiff_of_subset hWsub, hc]
      have h := card_sdiff_add_card L R
      omega
  obtain ⟨X, hXL, hX, hXR⟩ := hchoose
  obtain ⟨Y, hY, hc⟩ := exists_subset_card_eq hXR
  exact ⟨X,hXL,Y,hY.trans sdiff_subset,hX,hc,
    disjoint_left.mpr (fun _ ht hyt => (mem_sdiff.mp (hY hyt)).2 ht)⟩


section
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
def Out (S : Finset V) (x : V) := S.filter (A x)
def Inn (S : Finset V) (y : V) := S.filter fun v => A v y
def Left (S : Finset V) (x y : V) := (Out A S x).erase y
def Right (S : Finset V) (x y : V) := (Inn A S y).erase x

def Fits (S : Finset V) (r s : ℕ) (x y : V) :=
  x ∈ S ∧ y ∈ S ∧ A x y ∧ ∃ P ⊆ Left A S x y, ∃ Q ⊆ Right A S x y,
    P.card = r ∧ Q.card = s ∧ Disjoint P Q

def Repair (S X Y : Finset V) (r s : ℕ) :=
  ∃ x ∈ X, ∃ y ∈ Y, Fits A S r s x y

theorem exactPair {S : Finset V} {x y : V} {r s : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (a : A x y) : Fits A S r s x y ↔
    r ≤ (Left A S x y).card ∧ s ≤ (Right A S x y).card ∧
    r+s ≤ (Left A S x y ∪ Right A S x y).card := by
  constructor
  · rintro ⟨_,_,_,P,hP,Q,hQ,pr,qs,d⟩
    rw [← pr,← qs,← card_union_of_disjoint d]
    exact ⟨card_le_card hP,card_le_card hQ,card_le_card (union_subset_union hP hQ)⟩
  · rintro ⟨l,h,u⟩
    exact ⟨hx,hy,a,allocate _ _ l h u⟩

theorem largePair {S : Finset V} {x y : V} {r s : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (a : A x y) (l : r < (Out A S x).card) (h : s < (Inn A S y).card)
    (g : r+s < (Out A S x).card ∨ r+s < (Inn A S y).card) :
    Fits A S r s x y := by
  have p := card_erase_add_one (show y ∈ Out A S x from mem_filter.mpr ⟨hy,a⟩)
  have q := card_erase_add_one (show x ∈ Inn A S y from mem_filter.mpr ⟨hx,a⟩)
  apply (exactPair A hx hy a).mpr
  unfold Left Right
  refine ⟨by omega,by omega,?_⟩
  rcases g with g|g
  · exact le_trans (by omega) (card_le_card subset_union_left)
  · exact le_trans (by omega) (card_le_card subset_union_right)

theorem oneMove {S X Y : Finset V} {x y : V} {r s : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (xx : x ∈ X) (yy : y ∈ Y) (a : A x y)
    (deg : ∀ z ∈ S, 2*(r+s)+1 ≤ (Out A S z).card + (Inn A S z).card)
    (l : r ≤ (Left A S x y).card) (h : s ≤ (Right A S x y).card)
    (few : ((Left A S x y ∩ Right A S x y) \ (X ∩ Y)).card +
      (Left A S x y ∪ Right A S x y).card < (Left A S x y).card + (Right A S x y).card) :
    ∃ z ∈ S, z ≠ x ∧ z ≠ y ∧
      ((z ∈ X ∧ y ∈ Y ∧ Fits A S r s z y) ∨ (x ∈ X ∧ z ∈ Y ∧ Fits A S r s x z)) := by
  have e := card_union_add_card_inter (Left A S x y) (Right A S x y)
  obtain ⟨z,hz,no⟩ := exists_mem_notMem_of_card_lt_card
    (show ((Left A S x y ∩ Right A S x y) \ (X ∩ Y)).card <
      (Left A S x y ∩ Right A S x y).card by omega)
  have good : z ∈ X ∩ Y := by
    by_contra hn
    exact no (mem_sdiff.mpr ⟨hz,hn⟩)
  obtain ⟨ol,ir⟩ := mem_inter.mp hz
  obtain ⟨ny,oz⟩ := mem_erase.mp ol
  obtain ⟨nx,iz⟩ := mem_erase.mp ir
  obtain ⟨zs,xz⟩ := mem_filter.mp oz
  have zy := (mem_filter.mp iz).2
  refine ⟨z,zs,nx,ny,?_⟩
  have dz := deg z zs
  have p := card_erase_add_one (show y ∈ Out A S x from mem_filter.mpr ⟨hy,a⟩)
  have q := card_erase_add_one (show x ∈ Inn A S y from mem_filter.mpr ⟨hx,a⟩)
  unfold Left at l
  unfold Right at h
  by_cases g : r+s < (Out A S z).card
  · exact .inl ⟨(mem_inter.mp good).1, yy, largePair A zs hy zy (by omega) (by omega) (.inl g)⟩
  · exact .inr ⟨xx, (mem_inter.mp good).2, largePair A hx zs xz (by omega) (by omega) (.inr (by omega))⟩
end

section Accounting
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Precolour F, then extend across B. Each edge incident with B is paid by
one endpoint in B. A charge on a boundary edge also pays for a forbidden colour. -/
theorem chargedExtension {B F : Finset V} {m : ℕ} (dis : Disjoint B F)
    (bill : V → Finset V) (budget : ∀ x ∈ B, (bill x).card ≤ m)
    (inside : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → y ∈ bill x ∨ x ∈ bill y)
    (cross : ∀ x ∈ B, ∀ y ∈ F, G.Adj x y → y ∈ bill x)
    (f : V → Fin (2*m+1)) (proper : ∀ x ∈ F, ∀ y ∈ F, G.Adj x y → f x ≠ f y) :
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
      have tot : (charge x).card + (bill x ∩ F).card ≤ m := by
        have hd : Disjoint (charge x) (bill x ∩ F) := disjoint_left.mpr (fun y a b =>
          disjoint_left.mp dis (sub (mem_filter.mp a).1) (mem_inter.mp b).2)
        rw [← card_union_of_disjoint hd]
        exact (card_le_card (union_subset (fun _ h => (mem_filter.mp h).2)
          inter_subset_left)).trans (budget _ (sub hx))
      have ld : 2*m+1 - (bill x ∩ F).card ≤ (L x).card := by
        unfold L
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
        exact Nat.sub_le_sub_left card_image_le _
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
end Accounting

section Main
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
def Allowed (S X Y : Finset V) (x y : V) :=
  x ∈ S ∧ y ∈ S ∧ x ∈ X ∧ y ∈ Y ∧ A x y

/-- Only the middle vertex needs the degree condition. -/
theorem pathRepair {S X Y : Finset V} {x y z : V} {r s : ℕ}
    (a : Allowed A S X Y x y) (b : Allowed A S X Y y z)
    (p : r < (Out A S x).card) (q : s < (Inn A S z).card)
    (d : 2*(r+s)+1 ≤ (Out A S y).card + (Inn A S y).card) :
    Repair A S X Y r s := by
  obtain ⟨xs,ys,xx,yy,xy⟩ := a
  obtain ⟨_,zs,yx,zy,yz⟩ := b
  by_cases e : r+s < (Inn A S y).card
  · exact ⟨x,xx,y,yy,largePair A xs ys xy p (by omega) (.inr e)⟩
  · exact ⟨y,yx,z,zy,largePair A ys zs yz (by omega) q (.inl (by omega))⟩

/-- The compatible arc graph has small chromatic number if repair is impossible.
Degrees are measured after freezing the exterior. No completeness is assumed. -/
theorem blockedColour {S X Y : Finset V} {r s : ℕ} (pos : 0 < max r s)
    (deg : ∀ v ∈ S, 2*(r+s)+1 ≤ (Out A S v).card + (Inn A S v).card)
    (no : ¬ Repair A S X Y r s) :
    (fromRel (Allowed A S X Y)).Colorable (2*max r s+1) := by
  classical
  let G := fromRel (Allowed A S X Y)
  let lo (v : V) := (Out A S v).card ≤ r
  let hi (v : V) := (Inn A S v).card ≤ s
  let B := S.filter fun v => lo v ∨ hi v
  let F := S \ B
  let bill (v : V) := if lo v then Out A S v else Inn A S v
  have budget : ∀ v ∈ B, (bill v).card ≤ max r s := by
    intro v hv
    have h := (mem_filter.mp hv).2
    unfold bill
    split
    · exact le_trans (by assumption : (Out A S v).card ≤ r) (le_max_left _ _)
    · rename_i hn
      exact le_trans (h.resolve_left hn) (le_max_right _ _)
  have pay {u v : V} (a : Allowed A S X Y u v) (cheap : u ∈ B ∨ v ∈ B) :
      (u ∈ B ∧ v ∈ bill u) ∨ (v ∈ B ∧ u ∈ bill v) := by
    obtain ⟨us,vs,ux,vy,e⟩ := a
    by_cases l : lo u
    · refine .inl ⟨mem_filter.mpr ⟨us,.inl l⟩,?_⟩
      simp only [bill,if_pos l]
      exact mem_filter.mpr ⟨vs,e⟩
    by_cases h : hi v
    · have nl : ¬ lo v := by
        have d := deg _ vs
        unfold hi at h
        unfold lo
        omega
      refine .inr ⟨mem_filter.mpr ⟨vs,.inr h⟩,?_⟩
      simp only [bill,if_neg nl]
      exact mem_filter.mpr ⟨us,e⟩
    exfalso
    apply no
    refine ⟨u,ux,v,vy,largePair A us vs e (lt_of_not_ge l) (lt_of_not_ge h) ?_⟩
    rcases cheap with c|c
    · have low := (mem_filter.mp c).2.resolve_left l
      change (Inn A S u).card ≤ s at low
      have := deg u us
      left; omega
    · have low := (mem_filter.mp c).2.resolve_right h
      change (Out A S v).card ≤ r at low
      have := deg v vs
      right; omega
  have edge {u v : V} (e : G.Adj u v) (bu : u ∈ B) :
      (u ∈ B ∧ v ∈ bill u) ∨ (v ∈ B ∧ u ∈ bill v) := by
    rcases ((fromRel_adj _ _ _).mp e).2 with a|a
    · exact pay a (.inl bu)
    · exact (pay a (.inr bu)).symm
  have dis : Disjoint B F := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)
  let f (v : V) : Fin (2*max r s+1) :=
    if r+s < (Out A S v).card then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have forward {u v : V} (hu : u ∈ F) (hv : v ∈ F) (a : Allowed A S X Y u v) :
      f u ≠ f v := by
    obtain ⟨us,vs,ux,vy,e⟩ := a
    have l : r < (Out A S u).card := lt_of_not_ge (fun h =>
      (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨us,.inl h⟩))
    have h : s < (Inn A S v).card := lt_of_not_ge (fun t =>
      (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨vs,.inr t⟩))
    have ng : ¬(r+s < (Out A S u).card ∨ r+s < (Inn A S v).card) :=
      fun t => no ⟨u,ux,v,vy,largePair A us vs e l h t⟩
    have du := not_or.mp ng
    have dv := deg v vs
    simp only [f,if_neg du.1,if_pos (show r+s < (Out A S v).card by omega)]
    exact fun eq => Nat.zero_ne_one (congrArg Fin.val eq)
  obtain ⟨g,_,pg⟩ := chargedExtension G dis bill budget
    (fun _ hu _ _ e => (edge e hu).imp And.right And.right)
    (fun _ hu _ hv e => ((edge e hu).resolve_right (fun t => disjoint_left.mp dis t.1 hv)).2)
    f (by
      intro u hu v hv e
      rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact forward hu hv a
      · exact (forward hv hu a).symm)
  have incl : S ⊆ B ∪ F := by
    intro u hu
    by_cases c : u ∈ B
    · exact mem_union.mpr (.inl c)
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hu,c⟩))
  refine ⟨Coloring.mk g ?_⟩
  intro u v e
  rcases ((fromRel_adj _ _ _).mp e).2 with a|a
  · exact pg u (incl a.1) v (incl a.2.1) e
  · exact pg u (incl a.2.1) v (incl a.1) e

theorem chromaticRepair {S X Y : Finset V} {r s : ℕ} (pos : 0 < max r s)
    (deg : ∀ v ∈ S, 2*(r+s)+1 ≤ (Out A S v).card + (Inn A S v).card)
    (chi : ((2*max r s+2 : ℕ) : ℕ∞) ≤
      (fromRel (Allowed A S X Y)).chromaticNumber) :
    Repair A S X Y r s := by
  by_contra h
  have impossible : 2*max r s+2 ≤ 2*max r s+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr (blockedColour A pos deg h))
  omega

theorem exactRepair {S X Y : Finset V} {r s : ℕ} :
    Repair A S X Y r s ↔ ∃ x y, Allowed A S X Y x y ∧
      r ≤ (Left A S x y).card ∧ s ≤ (Right A S x y).card ∧
      r+s ≤ (Left A S x y ∪ Right A S x y).card := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨x,y,⟨h.1,h.2.1,hx,hy,h.2.2.1⟩,(exactPair A h.1 h.2.1 h.2.2.1).mp h⟩
  · rintro ⟨x,y,⟨u,v,xx,yy,a⟩,p⟩
    exact ⟨x,xx,y,yy,(exactPair A u v a).mpr p⟩

/-- Even losing two incidences per frozen image suffices at Burr's threshold. -/
theorem residualDegree [Fintype V] {S : Finset V} {r s t : ℕ}
    (size : (univ \ S).card ≤ t)
    (degree : ∀ v ∈ S, 2*(r+s+t)+1 ≤ (Out A univ v).card + (Inn A univ v).card) :
    ∀ v ∈ S, 2*(r+s)+1 ≤ (Out A S v).card + (Inn A S v).card := by
  intro v hv
  have drop (P : V → Prop) [DecidablePred P] :
      (univ.filter P).card ≤ (S.filter P).card + t := by
    have sub : univ.filter P ⊆ S.filter P ∪ (univ \ S) := by
      intro i hi
      by_cases h : i ∈ S
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,(mem_filter.mp hi).2⟩))
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨mem_univ _,h⟩))
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left size _))
  have p : (Out A univ v).card ≤ (Out A S v).card + t := drop (A v)
  have q : (Inn A univ v).card ≤ (Inn A S v).card + t := drop (fun u => A u v)
  have := degree v hv
  omega

/-- In a critical Burr host, t other images are frozen, k = r+s+2+t.
On top of their t colours, up to 2 min(r,s)+t colours of incompatible
vertices may be discarded from the centre search, while keeping them as leaves. -/
theorem budgetRepair [Fintype V] {S X Y : Finset V} {r s t : ℕ}
    (pos : 0 < max r s) (size : (univ \ S).card ≤ t)
    (degree : ∀ v ∈ S, 2*(r+s+t)+1 ≤ (Out A univ v).card + (Inn A univ v).card)
    (chi : ((2*(r+s+t)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (c : V → Fin (2*min r s+2*t))
    (proper : ∀ i ∉ S ∩ X ∩ Y, ∀ j ∉ S ∩ X ∩ Y, i ≠ j → A i j → c i ≠ c j) :
    Repair A S X Y r s := by
  classical
  by_contra no
  obtain ⟨g⟩ := blockedColour A pos (residualDegree A size degree) no
  let W := S ∩ X ∩ Y
  let f (x : V) : Fin (2*(r+s+t)+1) :=
    if x ∈ W then ⟨(g x).val,by have := (g x).isLt; omega⟩
    else ⟨2*max r s+1+(c x).val,by have := (c x).isLt; omega⟩
  have edge (i j : V) (ne : i ≠ j) (e : A i j) : f i ≠ f j := by
    intro eq
    have h := congrArg Fin.val eq
    by_cases hi : i ∈ W <;> by_cases hj : j ∈ W <;> simp only [f,hi,hj,↓reduceIte] at h
    · obtain ⟨ij,iy⟩ := mem_inter.mp hi
      obtain ⟨jj,jy⟩ := mem_inter.mp hj
      have a : Allowed A S X Y i j :=
        ⟨(mem_inter.mp ij).1,(mem_inter.mp jj).1,(mem_inter.mp ij).2,jy,e⟩
      exact g.valid ((fromRel_adj _ _ _).mpr ⟨ne,.inl a⟩) (Fin.ext h)
    · have := (g i).isLt; omega
    · have := (g j).isLt; omega
    · exact proper i hi j hj ne e (Fin.ext (by omega))
  have col : (fromRel A).Colorable (2*(r+s+t)+1) := by
    refine ⟨Coloring.mk f ?_⟩
    intro i j h
    obtain ⟨ne,e⟩ := (fromRel_adj _ _ _).mp h
    exact e.elim (edge i j ne) (fun a => (edge j i ne.symm a).symm)
  have bad : 2*(r+s+t)+2 ≤ 2*(r+s+t)+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  omega

end Main

/- Injected exterior fixed outside S. The sets X,Y can express arbitrarily
many assigned boundary constraints in either direction. -/
section Exterior
variable {V I : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
def respects (f : I → V) (E : I → Prop) (L R : I → Prop) (x : V) :=
  ∀ i, E i → (L i → A x (f i)) ∧ (R i → A (f i) x)

theorem preserve {S X Y : Finset V} {r s : ℕ} (ir : ∀ v, ¬ A v v)
    (f : I → V) (E L R L' R' : I → Prop) (fixed : ∀ i, E i → f i ∉ S)
    (cx : ∀ x ∈ X, respects A f E L R x)
    (cy : ∀ y ∈ Y, respects A f E L' R' y)
    (ok : Repair A S X Y r s) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ A x y ∧ respects A f E L R x ∧ respects A f E L' R' y ∧
      ∃ P Q : Finset V, P.card = r ∧ Q.card = s ∧ Disjoint P Q ∧
        (∀ v ∈ P, v ∈ S ∧ v ≠ x ∧ v ≠ y ∧ A x v) ∧
        (∀ v ∈ Q, v ∈ S ∧ v ≠ x ∧ v ≠ y ∧ A v y) ∧
        ∀ i, E i → f i ∉ insert x (insert y (P ∪ Q)) := by
  obtain ⟨x,hx,y,hy,xs,ys,e,P,hP,Q,hQ,p,q,d⟩ := ok
  refine ⟨x,xs,y,ys,fun h => ir y (h ▸ e),e,cx x hx,cy y hy,P,Q,p,q,d,?_,?_,?_⟩
  · intro v hv
    obtain ⟨ny,o⟩ := mem_erase.mp (hP hv)
    obtain ⟨vs,a⟩ := mem_filter.mp o
    exact ⟨vs,fun h => ir x (h ▸ a),ny,a⟩
  · intro v hv
    obtain ⟨nx,o⟩ := mem_erase.mp (hQ hv)
    obtain ⟨vs,a⟩ := mem_filter.mp o
    exact ⟨vs,nx,fun h => ir y (h ▸ a),a⟩
  · intro i hi h
    apply fixed i hi
    have hs : insert x (insert y (P ∪ Q)) ⊆ S := insert_subset xs
      (insert_subset ys (union_subset
        (fun _ hv => (mem_filter.mp (mem_erase.mp (hP hv)).2).1)
        (fun _ hv => (mem_filter.mp (mem_erase.mp (hQ hv)).2).1)))
    exact hs h
end Exterior

section Complete
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
theorem completeDegree (S : Finset V) (tourn : ∀ i j, i ≠ j → A i j ∨ A j i)
    (v : V) (hv : v ∈ S) :
    S.card - 1 ≤ (Out A S v).card + (Inn A S v).card := by
  have sub : S.erase v ⊆ Out A S v ∪ Inn A S v := by
    intro w hw
    obtain ⟨ne,ws⟩ := mem_erase.mp hw
    exact mem_union.mpr ((tourn v w ne.symm).imp
      (fun a => mem_filter.mpr ⟨ws,a⟩) (fun a => mem_filter.mpr ⟨ws,a⟩))
  rw [← card_erase_of_mem hv]
  exact (card_le_card sub).trans (card_union_le _ _)
end Complete

namespace Sharp
/-- A regular terminal tournament of order 2r+1 is the entire eligible
tail set. All other vertices dominate it. -/
def arc (r i j : ℕ) : Prop :=
  (i > 2*r ∧ j < i) ∨ (i ≤ 2*r ∧ j ≤ 2*r ∧
    ((i < j ∧ j ≤ i+r) ∨ (j < i ∧ j+r < i)))

instance (r : ℕ) : DecidableRel (arc r) := fun i j => by unfold arc; infer_instance
def S (r s : ℕ) := range (2*(r+s)+2)
def X (r : ℕ) := range (2*r+1)

theorem tournament (r i j : ℕ) :
    (i ≠ j → arc r i j ∨ arc r j i) ∧ (arc r i j → ¬ arc r j i) := by
  unfold arc
  constructor
  · intro ne
    by_cases h : i ≤ 2*r
    · by_cases k : j ≤ 2*r
      · rcases lt_or_gt_of_ne ne with t|t
        · by_cases w : j ≤ i+r
          · exact .inl (.inr ⟨h,k,.inl ⟨t,w⟩⟩)
          · exact .inr (.inr ⟨k,h,.inr ⟨t,by omega⟩⟩)
        · by_cases w : i ≤ j+r
          · exact .inr (.inr ⟨k,h,.inl ⟨t,w⟩⟩)
          · exact .inl (.inr ⟨h,k,.inr ⟨t,by omega⟩⟩)
      · exact .inr (.inl ⟨by omega,by omega⟩)
    · rcases lt_or_gt_of_ne ne with t|t
      · exact .inr (.inl ⟨by omega,t⟩)
      · exact .inl (.inl ⟨by omega,t⟩)
  · omega

theorem bounded {r i : ℕ} (s : ℕ) (hi : i ∈ X r) :
    (Out (arc r) (S r s) i).card ≤ r := by
  simp only [X,mem_range] at hi
  have sub : Out (arc r) (S r s) i ⊆
      Icc (i+1) (min (i+r) (2*r)) ∪ range (i-r) := by
    intro j hj
    have e := (mem_filter.mp hj).2
    change arc r i j at e
    unfold arc at e
    simp only [mem_union,mem_Icc,mem_range]
    omega
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [Nat.card_Icc,card_range]
  omega

theorem tight {r s : ℕ} (hr : 0 < r) (hs : s ≤ r) :
    (∀ i ∈ S r s, 2*(r+s)+1 ≤ (Out (arc r) (S r s) i).card + (Inn (arc r) (S r s) i).card) ∧
    ¬ Repair (arc r) (S r s) (X r) (S r s) r s ∧
    (fromRel (Allowed (arc r) (S r s) (X r) (S r s))).chromaticNumber = ((2*r+1 : ℕ) : ℕ∞) := by
  have d : ∀ i ∈ S r s, 2*(r+s)+1 ≤
      (Out (arc r) (S r s) i).card + (Inn (arc r) (S r s) i).card := by
    intro i hi
    have a := completeDegree (arc r) (S r s) (fun x y => (tournament r x y).1) i hi
    rw [show (S r s).card = 2*(r+s)+2 from card_range _] at a
    exact a
  have no : ¬ Repair (arc r) (S r s) (X r) (S r s) r s := by
    intro h
    obtain ⟨i,j,⟨_,js,ix,_,e⟩,l,_⟩ := (exactRepair _).mp h
    have b := bounded s ix
    have q := card_erase_add_one (show j ∈ Out (arc r) (S r s) i from mem_filter.mpr ⟨js,e⟩)
    unfold Left at l
    omega
  refine ⟨d,no,le_antisymm ?_ ?_⟩
  · have col := blockedColour _ (by omega) d no
    rw [max_eq_left hs] at col
    exact chromaticNumber_le_iff_colorable.mpr col
  · have h (i : Fin (2*r+1)) : i.val ∈ S r s ∧ i.val ∈ X r := by
      simp only [S,X,mem_range]; omega
    apply le_chromaticNumber_of_pairwise_adj (ι := Fin (2*r+1)) (by simp) Fin.val
    intro i j ne
    have neq : i.val ≠ j.val := fun he => ne (Fin.ext he)
    apply (fromRel_adj _ _ _).mpr
    refine ⟨neq,?_⟩
    rcases (tournament r i j).1 neq with e|e
    · exact .inl ⟨(h i).1,(h j).1,(h i).2,(h j).1,e⟩
    · exact .inr ⟨(h j).1,(h i).1,(h j).2,(h i).1,e⟩
end Sharp

namespace Trap
/-- The host is restricted to [0,2m+5]. Block {2,...,m+1} and the
upper block {m+2,...,2m+5} are transitive in decreasing order. -/
def arc (m i j : ℕ) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ 2 ≤ j ∧ j ≤ m+1) ∨
  (2 ≤ i ∧ j = 0) ∨ (m+2 ≤ i ∧ j = 1) ∨
  (2 ≤ i ∧ i ≤ m+1 ∧ m+2 ≤ j) ∨
  (2 ≤ j ∧ j < i ∧ i ≤ m+1) ∨ (m+2 ≤ j ∧ j < i)

instance (m : ℕ) : DecidableRel (arc m) := fun i j => by unfold arc; infer_instance
def S (m : ℕ) := Icc 1 (2*m+4)
def X (m : ℕ) := (S m).filter (arc m 0)
def B (m : ℕ) := Icc 2 (m+1)
def host (m : ℕ) (i j : Fin (2*m+6)) := arc m i.val j.val

theorem oriented (m i j : ℕ) : arc m i j → ¬ arc m j i := by unfold arc; omega

theorem ordered {m i j : ℕ} (lt : i < j) : arc m i j ∨ arc m j i := by
  unfold arc
  by_cases h : i = 0
  · by_cases k : j = 1
    · exact .inl (.inl ⟨h,k⟩)
    · exact .inr (.inr (.inr (.inl ⟨by omega,h⟩)))
  by_cases l : i = 1
  · by_cases k : j ≤ m+1
    · exact .inl (.inr (.inl ⟨l,by omega,k⟩))
    · exact .inr (.inr (.inr (.inr (.inl ⟨by omega,l⟩))))
  by_cases a : m+2 ≤ i
  · right; right; right; right; right; right; right; exact ⟨a,lt⟩
  by_cases k : j ≤ m+1
  · right; right; right; right; right; right; left; exact ⟨by omega,lt,k⟩
  left; right; right; right; right; left; exact ⟨by omega,by omega,by omega⟩

theorem freeDegree (m : ℕ) (v : ℕ) (hv : v ∈ S m) :
    2*m+3 ≤ (Out (arc m) (S m) v).card + (Inn (arc m) (S m) v).card := by
  have c := completeDegree (arc m) (S m) (by
    intro x y ne
    rcases lt_or_gt_of_ne ne with e|e
    · exact ordered e
    · exact (ordered e).symm) v hv
  rw [show (S m).card = 2*m+4 by unfold S; rw [Nat.card_Icc]; omega] at c
  exact c

theorem complete (m : ℕ) :
    (fromRel (host m)).chromaticNumber = ((2*(m+4)-2 : ℕ) : ℕ∞) := by
  have he : fromRel (host m) = ⊤ := by
    ext i j
    rw [fromRel_adj,top_adj]
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    have : i.val ≠ j.val := fun q => h (Fin.ext q)
    rcases lt_or_gt_of_ne this with lt|gt
    · exact ordered lt
    · exact (ordered gt).symm
  rw [he,chromaticNumber_top,Fintype.card_fin,show 2*(m+4)-2 = 2*m+6 by omega]

theorem initial {r s m : ℕ} (hr : 0 < r) (hs : 0 < s) (hm : m = r+s) :
    arc m (2*m+5) 0 ∧ 1 ∈ X m ∧ 2 ∈ S m ∧ arc m 1 2 ∧
    Left (arc m) (S m) 1 2 = Icc 3 (m+1) ∧ Right (arc m) (S m) 1 2 = Icc 3 (m+1) ∧
    (Icc 3 (m+1)).card + 1 = r+s ∧ r ≤ (Icc 3 (m+1)).card ∧ s ≤ (Icc 3 (m+1)).card := by
  refine ⟨by unfold arc; omega,?_,?_,by unfold arc; omega,?_,?_,?_⟩
  · simp only [X,S,mem_filter,mem_Icc]; unfold arc; omega
  · simp only [S,mem_Icc]; omega
  · ext v; simp only [Left,Out,S,mem_erase,mem_filter,mem_Icc]; unfold arc; omega
  · ext v; simp only [Right,Inn,S,mem_erase,mem_filter,mem_Icc]; unfold arc; omega
  · rw [Nat.card_Icc]; omega

theorem blocked {r s m : ℕ} (hm : m = r+s) (pos : 0 < m) :
    ¬ Repair (arc m) (S m) (X m) (S m) r s := by
  rintro ⟨x,hx,y,_,xs,ys,e,P,hP,Q,hQ,p,q,d⟩
  have eq : x = 1 := by
    simp only [X,mem_filter,arc] at hx
    omega
  subst x
  have yb : y ∈ B m := by simp only [B,mem_Icc]; unfold arc at e; omega
  have small : P ∪ Q ⊆ (B m).erase y := by
    intro v hv
    rcases mem_union.mp hv with vP|vQ
    · have h := hP vP
      simp only [Left,Out,mem_filter,mem_erase,arc] at h
      simp only [mem_erase,B,mem_Icc]; omega
    · have h := hQ vQ
      simp only [Right,Inn,S,mem_filter,mem_erase,mem_Icc] at h
      unfold arc at h
      simp only [B,mem_Icc] at yb
      simp only [mem_erase,B,mem_Icc]; omega
  have le := card_le_card small
  rw [card_union_of_disjoint d,card_erase_of_mem yb] at le
  simp only [B,Nat.card_Icc] at le
  omega

/-- Freeing just the boundary vertex, keeping the third leaf 2m+5 fixed.
Use 1 for the new boundary, 2 and m+2 for the centres. -/
theorem released {r s m : ℕ} (hm : m = r+s) (pos : 0 < m) :
    arc m (2*m+5) 1 ∧ arc m 1 2 ∧ 1 ≠ 2*m+5 ∧
      Fits (arc m) (Icc 2 (2*m+4)) r s 2 (m+2) := by
  have u : Icc (m+3) (2*m+4) ⊆ Left (arc m) (Icc 2 (2*m+4)) 2 (m+2) := by
    intro j hj
    rw [mem_Icc] at hj
    simp only [Left,Out,mem_erase,mem_filter,mem_Icc]
    unfold arc
    omega
  have v : Icc (m+3) (2*m+4) ⊆ Right (arc m) (Icc 2 (2*m+4)) 2 (m+2) := by
    intro j hj
    rw [mem_Icc] at hj
    simp only [Right,Inn,mem_erase,mem_filter,mem_Icc]
    unfold arc
    omega
  refine ⟨by unfold arc; omega,by unfold arc; omega,by omega,?_⟩
  apply (exactPair _ (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)) (by unfold arc; omega)).mpr
  have k : (Icc (m+3) (2*m+4)).card = m+2 := by rw [Nat.card_Icc]; omega
  refine ⟨le_trans ?_ (card_le_card u),le_trans ?_ (card_le_card v),
    le_trans ?_ (card_le_card (u.trans subset_union_left))⟩ <;> omega
end Trap
end BurrBoundary
