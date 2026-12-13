import Batch
/- BURR-P02.1.4-L04. Select the core first by maximality and weighted colouring, then allocate
all leaves at once. h parents point to one hub and t private leaves,
or reverse all arcs. No assumption on undirected girth. -/
namespace BurrP1.Batch.Reservoir
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open scoped Classical
variable {V : Type} [Fintype V] (D : Digraph V) (b : Bool) {h t k : ℕ}
noncomputable def out (x : V) := univ.filter (arc D b x)

/- The list-colouring argument and the charging calculation are adapted
from BurrBoundary (listColor and chargedExtension). The change is that a
crossing edge costs one unit, an internal charge costs two. -/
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

/-- Precolour F, then extend across B. Each edge incident with B is paid by
one endpoint in B. A charge on a boundary edge also pays for a forbidden colour. -/
theorem weighted {B F : Finset V} {m : ℕ} (dis : Disjoint B F)
    (bill : V → Finset V) (budget : ∀ x ∈ B, (bill x \ F).card + (bill x).card ≤ 2*m)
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
      have tot : 2*(charge x).card + (bill x ∩ F).card ≤ 2*m := by
        have le : charge x ⊆ bill x \ F := fun y a => mem_sdiff.mpr
          ⟨(mem_filter.mp a).2,disjoint_left.mp dis (sub (mem_filter.mp a).1)⟩
        have := card_le_card le
        have := card_sdiff_add_card_inter (bill x) F
        have := budget x (sub hx)
        omega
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
end Weighted
def Fund (t : ℕ) (p : Fin h ↪ V) :=
  ∀ S : Finset (Fin h), S.Nonempty →
    ∃ i ∈ S, t < (out D b (p i) \ S.image p).card

theorem flexible (a : Fin t → Fin h) (onto : Function.Surjective a)
    (q : V) (p : Fin h ↪ V) (fund : Fund D b t p) :
    ∃ g : Fin t → V, Function.Injective g ∧
      ∀ j, g j ≠ q ∧ (∀ i, g j ≠ p i) ∧ arc D b (p (a j)) (g j) := by
  classical
  let L (j : Fin t) := univ.filter fun y => y ≠ q ∧ (∀ i, y ≠ p i) ∧ arc D b (p (a j)) y
  suffices ∀ S : Finset (Fin t), S.card ≤ (S.biUnion L).card by
    obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp this
    exact ⟨g,gi,fun j => (mem_filter.mp (gl j)).2⟩
  intro S
  by_cases ne : S.Nonempty
  · obtain ⟨i,hi,last⟩ := fund (S.image a) (ne.image a)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    let R := (univ \ S).image (fun l => p (a l))
    have cover : out D b (p (a j)) \ (S.image a).image p ⊆ insert q (R ∪ S.biUnion L) := by
      intro y hy
      obtain ⟨mem,avoid⟩ := mem_sdiff.mp hy
      have e := (mem_filter.mp mem).2
      by_cases eq : y = q
      · exact mem_insert.mpr (.inl eq)
      apply mem_insert.mpr
      right
      apply mem_union.mpr
      by_cases occ : ∃ u, y = p u
      · obtain ⟨u,rfl⟩ := occ
        obtain ⟨l,rfl⟩ := onto u
        have ls : l ∉ S := fun h => avoid (mem_image_of_mem p (mem_image_of_mem a h))
        exact .inl (mem_image.mpr ⟨l,mem_sdiff.mpr ⟨mem_univ _,ls⟩,rfl⟩)
      exact .inr (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,eq,not_exists.mp occ,e⟩⟩)
    have lo := last.trans_le (card_le_card cover)
    have r : R.card ≤ t - S.card := by
      apply card_image_le.trans
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have le : S.card ≤ t := by simpa using card_le_univ S
    have := card_insert_le q (R ∪ S.biUnion L)
    have := card_union_le R (S.biUnion L)
    omega
  simp [not_nonempty_iff_eq_empty.mp ne]

abbrev Shape (h t : ℕ) := Unit ⊕ (Fin h ⊕ Fin t)

def Link (a : Fin t → Fin h) : Shape h t → Shape h t → Prop
  | .inr (.inl _), .inl _ => True
  | .inr (.inl i), .inr (.inr j) => i = a j
  | _, _ => False

omit [Fintype V] in
theorem realize (a : Fin t → Fin h) (q : V) (p : Fin h ↪ V)
    (pq : ∀ i, p i ≠ q) (hit : ∀ i, arc D b (p i) q)
    (g : Fin t → V) (gi : Function.Injective g)
    (good : ∀ j, g j ≠ q ∧ (∀ i, g j ≠ p i) ∧ arc D b (p (a j)) (g j)) :
    ∃ f : Shape h t → V, Function.Injective f ∧
      ∀ i j, Link a i j → arc D b (f i) (f j) := by
  let f : Shape h t → V := Sum.elim (fun _ => q) (Sum.elim p g)
  refine ⟨f,?_,?_⟩
  · rintro (i | (i | i)) (j | (j | j))
    · simp
    · exact fun e => ((pq j) (Eq.symm e)).elim
    · exact fun e => ((good j).1 (Eq.symm e)).elim
    · exact fun e => ((pq i) e).elim
    · intro e; rw [p.injective (show p i = p j from e)]
    · exact fun e => ((good j).2.1 i (Eq.symm e)).elim
    · exact fun e => ((good i).1 e).elim
    · exact fun e => ((good i).2.1 j e).elim
    · intro e; rw [gi (show g i = g j from e)]
  · rintro (i | (i | i)) (j | (j | j)) e <;> simp only [Link] at e
    · exact hit i
    · subst i; exact (good j).2.2


def Rich (h t : ℕ) (F : Finset V) :=
  ∀ S ⊆ F, S.Nonempty → S.card ≤ h → ∃ x ∈ S, t < (out D b x \ S).card

/-- A maximal reservoir limits BOTH the total exits and the exits
within the complement. The first estimate uses absence of loops. -/
theorem maximalPool (irr : ∀ x, ¬arc D b x x) (h t : ℕ) :
    ∃ F, Rich D b h t F ∧ ∀ x ∉ F,
      (out D b x \ F).card ≤ t ∧ (out D b x).card < t+h := by
  classical
  let pools := univ.filter (Rich D b h t)
  have em : (∅ : Finset V) ∈ pools := by
    refine mem_filter.mpr ⟨mem_univ _,fun S sub ne _ => ?_⟩
    obtain ⟨i,hi⟩ := ne
    exact (notMem_empty _ (sub hi)).elim
  obtain ⟨F,hF,best⟩ := pools.exists_max_image Finset.card ⟨_,em⟩
  have rich := (mem_filter.mp hF).2
  refine ⟨F,rich,?_⟩
  intro x hx
  have fail : ¬Rich D b h t (insert x F) := fun yes =>
    (card_lt_card (ssubset_insert hx)).not_ge (best _ (mem_filter.mpr ⟨mem_univ _,yes⟩))
  unfold Rich at fail
  push Not at fail
  obtain ⟨S,sub,ne,sz,low⟩ := fail
  have xs : x ∈ S := by
    by_contra no
    obtain ⟨y,hy,e⟩ := rich S (fun z hz => (mem_insert.mp (sub hz)).resolve_left
      (fun eq => no (eq ▸ hz))) ne sz
    exact e.not_ge (low y hy)
  have ex (y) (hy : y ∈ out D b x) : y ≠ x := by
    rintro rfl
    exact irr _ (mem_filter.mp hy).2
  have lim := low x xs
  constructor
  · apply le_trans _ lim
    apply card_le_card
    intro y hy
    obtain ⟨yy,yf⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨yy,fun ys => yf ((mem_insert.mp (sub ys)).resolve_left (ex y yy))⟩
  have inside : out D b x ∩ S ⊆ S.erase x := fun y hy =>
    mem_erase.mpr ⟨ex _ (mem_inter.mp hy).1,(mem_inter.mp hy).2⟩
  have := card_le_card inside
  have := card_erase_add_one xs
  have := card_sdiff_add_card_inter (out D b x) S
  omega

theorem select (hh : 0 < h) (irr : ∀ x, ¬arc D b x x)
    (chi : ((2*(t+h) : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ q : V, ∃ p : Fin h ↪ V, (∀ i, arc D b (p i) q) ∧ Fund D b t p := by
  classical
  obtain ⟨F,rich,low⟩ := maximalPool D b irr h t
  let P (q : V) := F.filter fun x => arc D b x q
  suffices ∃ q, h ≤ (P q).card by
    obtain ⟨q,hq⟩ := this
    obtain ⟨S,sub,sz⟩ := exists_subset_card_eq hq
    let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans sz)).symm
    let p : Fin h ↪ V := ⟨fun i => (e i).val,fun _ _ eq => e.injective (Subtype.ext eq)⟩
    have pp (i) : p i ∈ P q := sub (e i).property
    refine ⟨q,p,fun i => (mem_filter.mp (pp i)).2,?_⟩
    intro R ne
    have rf : R.image p ⊆ F := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp (pp i)).1
    have size : (R.image p).card ≤ h := card_image_le.trans (by simpa using card_le_univ R)
    obtain ⟨x,hx,ok⟩ := rich _ rf (ne.image p) size
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨i,hi,ok⟩
  by_contra! small
  let G := fromRel D.Adj
  let m := t+h-1
  have edge (x y) (e : G.Adj x y) : arc D b x y ∨ arc D b y x := by
    have a := ((fromRel_adj _ _ _).mp e).2
    cases b
    · exact a.symm
    · exact a
  obtain ⟨f,_,proper⟩ := BurrBoundary.chargedExtension G (m:=m) (B:=F) (F:=∅)
    (by simp) P (fun x _ => by have := small x; unfold m; omega)
    (fun x hx y hy e => (edge x y e).symm.imp
      (fun r => mem_filter.mpr ⟨hy,r⟩) (fun r => mem_filter.mpr ⟨hx,r⟩))
    (by simp) (fun _ => ⟨0,by omega⟩) (by simp)
  let B := univ \ F
  let bill (x : V) := out D b x ∪ P x
  have budget (x) (hx : x ∈ B) : (bill x \ F).card + (bill x).card ≤ 2*m := by
    have sub : bill x \ F ⊆ out D b x \ F := by
      intro y hy
      obtain ⟨yb,yf⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨(mem_union.mp yb).resolve_right
        (fun py => yf (mem_filter.mp py).1),yf⟩
    obtain ⟨c,d⟩ := low x (mem_sdiff.mp hx).2
    have le := (card_le_card sub).trans c
    have tot : (bill x).card ≤ (out D b x).card + (P x).card := card_union_le _ _
    have := small x
    unfold m
    omega
  have pay (x y) (a : arc D b x y) : y ∈ bill x :=
    mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,a⟩))
  obtain ⟨g,_,pg⟩ := weighted G (B:=B) (F:=F)
    (disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2) bill budget
    (fun x _ y _ e => (edge x y e).imp (pay x y) (pay y x))
    (fun x _ y hy e => (edge x y e).elim (pay x y)
      (fun r => mem_union.mpr (.inr (mem_filter.mpr ⟨hy,r⟩)))) f
    (fun x hx y hy e => proper x (by simp [hx]) y (by simp [hy]) e)
  have all (x) : x ∈ B ∪ F := by by_cases a : x ∈ F <;> simp [B,a]
  have col : G.Colorable (2*m+1) :=
    ⟨Coloring.mk g (fun {x y} e => pg x (all x) y (all y) e)⟩
  have : 2*(t+h) ≤ 2*m+1 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  unfold m at this
  omega

/-- Burr's original bound for any positive number of parents with a
common hub and any positive private leaf counts, in either polarity. -/
theorem jointBound (T : Digraph (Fin k)) (hh : 0 < h) (a : Fin t → Fin h)
    (onto : Function.Surjective a) (e : Fin k ≃ Shape h t)
    (shape : ∀ i j, arc T b i j → Link a (e i) (e j))
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  have eq : k = 1 + (h+t) := by simpa [Shape] using Fintype.card_congr e
  obtain ⟨E,ori,sub,same⟩ := orientHost D
  have ch : ((2*(t+h) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rwa [same,show 2*(t+h)=2*k-2 by omega]
  have irr (x) : ¬arc E b x x := by intro a; cases b <;> exact ori _ _ a a
  obtain ⟨q,p,hit,fund⟩ := select E b hh irr ch
  have pq (i) : p i ≠ q := by
    intro he
    have v := hit i
    rw [he] at v
    exact irr _ v
  obtain ⟨g,gi,good⟩ := flexible E b a onto q p fund
  obtain ⟨f,fi,fe⟩ := realize E b a q p pq hit g gi good
  refine ⟨f ∘ e,fi.comp e.injective,?_⟩
  have pres (i j) (r : arc T b i j) := fe _ _ (shape i j r)
  intro i j r
  cases b
  · exact sub _ _ (pres j i r)
  · exact sub _ _ (pres i j r)
#print axioms weighted
#print axioms maximalPool
#print axioms select
#print axioms flexible
#print axioms realize
#print axioms jointBound
end BurrP1.Batch.Reservoir
