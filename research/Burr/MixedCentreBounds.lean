import Mathlib

/-!
# A chromatic lower bound for mixed centres and a signed Hall criterion

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Auxiliary results for oriented trees, motivated by @Falcury's reduction
in lefttosolve2/open-math-agents #304984. No proof of the general conjecture.

For a relation R covering the edges of the shadow of D, every t-colouring
of the vertices meeting the positive out- and in-thresholds a,b satisfies
chi(D) <= (2a-1) + (2b-1) + t. The degree thresholds refer to R.
In applications one chooses a spanning orientation inside D.
The small-outdegree argument below is due to @TheBeems (#393348),
following @zxcipo753 (#288807). The disjoint-sign idea comes from
@qwe75983 (#393811). For several centres the cross-disjointness used
by signedHall must be proved separately for every opposite-sign pair.
-/

namespace MixedCentreBounds
open Finset SimpleGraph
open scoped Classical

private theorem color_of_small_out {V : Type} (R : V → V → Prop) (S : Finset V)
    (a : ℕ) (ha : 0 < a) (hout : ∀ x ∈ S, (S.filter (R x)).card < a) :
    ∃ c : V → Fin (2*a-1), ∀ x ∈ S, ∀ y ∈ S, (fromRel R).Adj x y → c x ≠ c y := by
  classical
  let G := fromRel R
  let p := 2*a-1
  have hp : 0 < p := by unfold p; omega
  have small (U : Finset V) (sub : U ⊆ S) (hu : U.Nonempty) :
      ∃ x ∈ U, (U.filter (G.Adj x)).card < p := by
    by_contra! big
    have trans : (∑ x ∈ U, (U.filter (R x)).card) =
        ∑ y ∈ U, (U.filter (fun x => R x y)).card := by
      have cnt (T : Finset V) (q : V → Prop) [DecidablePred q] :
          (T.filter q).card = ∑ x ∈ T, if q x then 1 else 0 := by simp
      simp only [cnt]
      rw [Finset.sum_comm]
    have mass : (∑ x ∈ U, (U.filter (R x)).card) ≤ U.card * (a-1) := calc
      _ ≤ ∑ _x ∈ U, (a-1) := by
        apply sum_le_sum
        intro x hx
        have le : (U.filter (R x)).card ≤ (S.filter (R x)).card :=
          card_le_card fun y hy => mem_filter.mpr ⟨sub (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
        have := hout x (sub hx)
        omega
      _ = _ := by simp
    have deg : U.card * p ≤ (∑ x ∈ U, (U.filter (R x)).card) +
        ∑ x ∈ U, (U.filter (R x)).card := calc
      _ = ∑ _x ∈ U, p := by simp
      _ ≤ ∑ x ∈ U, (U.filter (G.Adj x)).card := sum_le_sum big
      _ ≤ ∑ x ∈ U, ((U.filter (R x)).card + (U.filter (fun y => R y x)).card) := by
        apply sum_le_sum
        intro x _
        have incl : U.filter (G.Adj x) ⊆ U.filter (R x) ∪ U.filter (fun y => R y x) := by
          intro y hy
          obtain ⟨hyU,hxy⟩ := mem_filter.mp hy
          rcases ((fromRel_adj _ _ _).mp hxy).2 with h|h
          · exact mem_union_left _ (mem_filter.mpr ⟨hyU,h⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hyU,h⟩)
        exact (card_le_card incl).trans (card_union_le _ _)
      _ = _ := by rw [sum_add_distrib, ← trans]
    have eq : p = (a-1)+(a-1)+1 := by unfold p; omega
    rw [eq,Nat.mul_add,Nat.mul_add,Nat.mul_one] at deg
    have := hu.card_pos
    omega
  have paint (T : Finset V) : T ⊆ S →
      ∃ c : V → Fin p, ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → c x ≠ c y := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro sub
      by_cases hs : T.Nonempty
      · obtain ⟨u, hu, hd⟩ := small T sub hs
        obtain ⟨f, hf⟩ := ih _ (erase_ssubset hu) (fun _ hx => sub (mem_of_mem_erase hx))
        obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card
          (show ((T.filter (G.Adj u)).image f).card < (univ : Finset (Fin p)).card by
            rw [card_univ, Fintype.card_fin]
            exact card_image_le.trans_lt hd)
        have avoid (y : V) (hy : y ∈ T) (h : G.Adj u y) : a ≠ f y :=
          fun e => ha (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy,h⟩, e.symm⟩)
        refine ⟨fun y => if y = u then a else f y, ?_⟩
        intro x hx y hy h
        by_cases ex : x = u
        · subst x
          simpa [h.ne.symm] using avoid y hy h
        by_cases ey : y = u
        · subst y
          simpa [ex] using (avoid x hx h.symm).symm
        simpa [ex,ey] using hf x (mem_erase.mpr ⟨ex,hx⟩) y (mem_erase.mpr ⟨ey,hy⟩) h
      · exact ⟨fun _ => ⟨0,hp⟩, fun x hx => (hs ⟨x,hx⟩).elim⟩
  exact paint S (fun _ hx => hx)

def eligible {V : Type} [Fintype V] (R : V → V → Prop) (a b : ℕ) (x : V) : Prop :=
  a ≤ (univ.filter (R x)).card ∧ b ≤ (univ.filter (fun y => R y x)).card

theorem budget {V : Type} [Fintype V] (D : Digraph V) (R : V → V → Prop)
    (cover : ∀ x y, (fromRel D.Adj).Adj x y → R x y ∨ R y x)
    (a b t n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : (n : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (c₀ : ∀ x, eligible R a b x → Fin t)
    (proper : ∀ x y (hx : eligible R a b x) (hy : eligible R a b y),
      (fromRel D.Adj).Adj x y → c₀ x hx ≠ c₀ y hy) :
    n ≤ (2*a-1) + (2*b-1) + t := by
  classical
  let A := fun x => (univ.filter (R x)).card < a
  let B := fun x => (univ.filter (fun y => R y x)).card < b
  have good (x : V) (u : ¬ A x) (v : ¬ B x) :
      a ≤ (univ.filter (R x)).card ∧ b ≤ (univ.filter (fun w => R w x)).card :=
    ⟨le_of_not_gt u, le_of_not_gt v⟩
  have smallA : ∀ x ∈ univ.filter A, ((univ.filter A).filter (R x)).card < a := by
    intro x hx
    have incl : (univ.filter A).filter (R x) ⊆ univ.filter (R x) :=
      fun y hy => mem_filter.mpr ⟨mem_univ y,(mem_filter.mp hy).2⟩
    exact (card_le_card incl).trans_lt (mem_filter.mp hx).2
  have smallB : ∀ x ∈ univ.filter B, ((univ.filter B).filter (fun y => R y x)).card < b := by
    intro x hx
    have incl : (univ.filter B).filter (fun y => R y x) ⊆ univ.filter (fun y => R y x) :=
      fun y hy => mem_filter.mpr ⟨mem_univ y,(mem_filter.mp hy).2⟩
    exact (card_le_card incl).trans_lt (mem_filter.mp hx).2
  obtain ⟨f,hf⟩ := color_of_small_out R _ a ha smallA
  obtain ⟨g,hg⟩ := color_of_small_out (fun x y => R y x) _ b hb smallB
  let P := (Fin (2*a-1) ⊕ Fin (2*b-1)) ⊕ Fin t
  let c : V → P := fun x =>
    if ax : A x then .inl (.inl (f x))
    else if bx : B x then .inl (.inr (g x))
    else .inr (c₀ x (good x ax bx))
  have sep {x y : V} (h : (fromRel D.Adj).Adj x y) : c x ≠ c y := by
    have rel := cover x y h
    by_cases ax : A x
    · by_cases ay : A y
      · have d := hf x (mem_filter.mpr ⟨mem_univ _,ax⟩) y (mem_filter.mpr ⟨mem_univ _,ay⟩)
          ((fromRel_adj _ _ _).mpr ⟨h.ne,rel⟩)
        simp only [c, dif_pos ax, dif_pos ay]
        exact fun e => d (Sum.inl.inj (Sum.inl.inj e))
      by_cases by' : B y <;> simp [c,ax,ay,by'] <;> (intro eq; cases eq)
    by_cases ay : A y
    · by_cases bx : B x <;> simp [c,ax,ay,bx] <;> (intro eq; cases eq)
    by_cases bx : B x
    · by_cases by' : B y
      · have d := hg x (mem_filter.mpr ⟨mem_univ _,bx⟩) y (mem_filter.mpr ⟨mem_univ _,by'⟩)
          ((fromRel_adj _ _ _).mpr ⟨h.ne,rel.symm⟩)
        simp only [c, dif_neg ax, dif_neg ay, dif_pos bx, dif_pos by']
        exact fun e => d (Sum.inr.inj (Sum.inl.inj e))
      simp [c,ax,ay,bx,by']
    by_cases by' : B y
    · simp [c,ax,ay,bx,by']
    simp only [c, dif_neg ax, dif_neg ay, dif_neg bx, dif_neg by']
    exact fun e => proper x y (good x ax bx) (good y ay by') h (Sum.inr.inj e)
  let q := Fintype.equivFin P
  have low : (fromRel D.Adj).chromaticNumber ≤ (Fintype.card P : ℕ∞) :=
    chromaticNumber_le_iff_colorable.mpr
      ⟨Coloring.mk (fun x => q (c x)) (fun {_ _} h => q.injective.ne (sep h))⟩
  have hn : n ≤ Fintype.card P := by exact_mod_cast hc.trans low
  simpa only [P, Fintype.card_sum, Fintype.card_fin] using hn

theorem prism (a b k t : ℕ) (ha : 0 < a) (hb : 0 < b)
    (cost : 2*k-2 ≤ (2*a-1)+(2*b-1)+t) : 2*(k-a-b) ≤ t := by
  omega

theorem degreeMass (a n outX total : ℕ) (ha : 1 ≤ a)
    (size : 2*a ≤ n)
    (upper : total ≤ (n-1)*(a-1)+outX)
    (lower : n*(2*a-1) ≤ 2*total) : 2*a-1 ≤ outX := by
  have id₁ : n*(2*a-1)+n = 2*(n*a) := by
    rw [← Nat.mul_succ, show (2*a-1).succ = 2*a by omega]
    ring
  have id₂ : (n-1)*(a-1)+(n-1)+(a-1)+1 = n*a := by
    rw [← Nat.mul_succ, show (a-1).succ = a by omega]
    rw [Nat.add_assoc, Nat.sub_add_cancel ha, ← Nat.succ_mul,
        show (n-1).succ = n by omega]
  omega

theorem signedHall {ι V : Type} [Fintype ι] [DecidableEq V]
    (L : ι → Finset V) (sgn : ι → Bool) (P Q : ℕ)
    (mass : Fintype.card ι = P+Q)
    (plus : ∀ i, sgn i = true → P ≤ (L i).card)
    (minus : ∀ i, sgn i = false → Q ≤ (L i).card)
    (np : (univ.filter (fun i => sgn i = true)).card = P)
    (nm : (univ.filter (fun i => sgn i = false)).card = Q)
    (cross : ∀ i j, sgn i = true → sgn j = false → Disjoint (L i) (L j)) :
    ∃ f : ι → V, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp
  intro s
  have sub (i : ι) (hi : i ∈ s) : L i ⊆ s.biUnion L :=
    fun x hx => mem_biUnion.mpr ⟨i, hi, hx⟩
  by_cases ep : ∃ i ∈ s, sgn i = true
  · obtain ⟨i,hi,ei⟩ := ep
    by_cases em : ∃ j ∈ s, sgn j = false
    · obtain ⟨j,hj,ej⟩ := em
      have inc := card_le_card (union_subset (sub i hi) (sub j hj))
      rw [card_union_of_disjoint (cross i j ei ej)] at inc
      have hp := plus i ei
      have hm := minus j ej
      have hn := card_le_univ s
      omega
    · have hsub : s ⊆ univ.filter (fun j => sgn j = true) := by
        intro j hj
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        cases ej : sgn j with
        | true => rfl
        | false => exact False.elim (em ⟨j,hj,ej⟩)
      exact (card_le_card hsub).trans (np.le.trans ((plus i ei).trans (card_le_card (sub i hi))))
  · have hsub : s ⊆ univ.filter (fun j => sgn j = false) := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      cases ej : sgn j with
      | false => rfl
      | true => exact False.elim (ep ⟨j,hj,ej⟩)
    by_cases h : s.Nonempty
    · obtain ⟨j,hj⟩ := h
      have ej := (mem_filter.mp (hsub hj)).2
      exact (card_le_card hsub).trans (nm.le.trans ((minus j ej).trans (card_le_card (sub j hj))))
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end MixedCentreBounds
