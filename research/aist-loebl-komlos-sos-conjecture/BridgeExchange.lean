import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Releasing old sites and adding a two-edge arm

Rafael Jeronimo de Lima e Silva (@rafajero) with OpenAI Codex, 2026.
E580-XSOI06. Auxiliary finite lemmas. The application to a cut of a tree,
including the choice of its fixed rows, is separate.
-/

namespace BridgeExchange
open Finset

variable {I V : Type*} [DecidableEq V] [Finite I]

/-- The old roles admit a joint placement outside a forbidden set. -/
def Fits (L : I → Finset V) (B : Finset V) : Prop :=
  ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ L i ∧ f i ∉ B

/-- Exact Hall condition with an arbitrary set of deleted sites. -/
theorem fits_iff (L : I → Finset V) (B : Finset V) :
    Fits L B ↔ ∀ S : Finset I, S.card ≤ (S.biUnion L \ B).card := by
  have h (S : Finset I) : S.biUnion (fun i => L i \ B) = S.biUnion L \ B := by
    ext v
    simp only [mem_biUnion, mem_sdiff]
    exact ⟨fun ⟨i, hi, hv, hB⟩ => ⟨⟨i, hi, hv⟩, hB⟩,
      fun ⟨⟨i, hi, hv⟩, hB⟩ => ⟨i, hi, hv, hB⟩⟩
  simpa only [Fits, h, mem_sdiff] using
    (all_card_le_biUnion_card_iff_existsInjective' (fun i => L i \ B)).symm

/-- Deleting a site fails precisely at a tight set that contains it. -/
theorem blocked_iff (L : I → Finset V) (B : Finset V) (h : Fits L B) (y : V) :
    ¬ Fits L (insert y B) ↔
      ∃ S : Finset I, (S.biUnion L \ B).card = S.card ∧ y ∈ S.biUnion L \ B := by
  have e (S : Finset I) : S.biUnion L \ insert y B = (S.biUnion L \ B) \ {y} := by
    ext z
    simp only [mem_sdiff, mem_insert, mem_singleton]
    tauto
  rw [fits_iff]
  push Not
  constructor
  · rintro ⟨S, low⟩
    rw [e] at low
    have high := (fits_iff L B).mp h S
    by_cases hy : y ∈ S.biUnion L \ B
    · have sub : ({y} : Finset V) ⊆ S.biUnion L \ B := singleton_subset_iff.mpr hy
      have c := card_sdiff_add_card_eq_card sub
      rw [card_singleton] at c
      exact ⟨S, by omega, hy⟩
    · have same : (S.biUnion L \ B) \ {y} = S.biUnion L \ B := by
        ext z
        rw [mem_sdiff, mem_singleton]
        exact ⟨And.left, fun hz => ⟨hz, fun eq => hy (eq ▸ hz)⟩⟩
      rw [same] at low
      omega
  · rintro ⟨S, tight, hy⟩
    refine ⟨S, ?_⟩
    rw [e]
    have c := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hy)
    rw [card_singleton] at c
    omega

/-- Submodularity implies closure of the tight sets under union. -/
theorem tight_union [DecidableEq I] (L : I → Finset V) (B : Finset V) (h : Fits L B)
    (S T : Finset I) (s : (S.biUnion L \ B).card = S.card)
    (t : (T.biUnion L \ B).card = T.card) :
    ((S ∪ T).biUnion L \ B).card = (S ∪ T).card := by
  have e : (S ∪ T).biUnion L \ B = (S.biUnion L \ B) ∪ (T.biUnion L \ B) := by
    rw [union_biUnion]
    ext v
    simp only [mem_union, mem_sdiff]
    tauto
  have sub : (S ∩ T).biUnion L \ B ⊆ (S.biUnion L \ B) ∩ (T.biUnion L \ B) := by
    intro v hv
    obtain ⟨p, q⟩ := mem_sdiff.mp hv
    obtain ⟨i, hi, hv'⟩ := mem_biUnion.mp p
    obtain ⟨a, b⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, a, hv'⟩, q⟩,
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, b, hv'⟩, q⟩⟩
  have low := ((fits_iff L B).mp h (S ∩ T)).trans (card_le_card sub)
  have high := (fits_iff L B).mp h (S ∪ T)
  have a := card_union_add_card_inter S T
  have b := card_union_add_card_inter (S.biUnion L \ B) (T.biUnion L \ B)
  rw [e] at high ⊢
  omega

/-- When y can be released, at most one originally free site can be
incompatible with it. The number of old roles is unrestricted. -/
theorem unique_veto (L : I → Finset V) (F : Finset V) (free : Fits L F)
    (y : V) (mobile : Fits L {y}) (p q : V) (hp : p ∈ F) (hq : q ∈ F)
    (xp : ¬ Fits L {p, y}) (xq : ¬ Fits L {q, y}) : p = q := by
  classical
  obtain ⟨S, hs, ps⟩ := (blocked_iff L {y} mobile p).mp xp
  obtain ⟨T, ht, qt⟩ := (blocked_iff L {y} mobile q).mp xq
  have tight := tight_union L {y} mobile S T hs ht
  have safe := (fits_iff L F).mp free (S ∪ T)
  have sub : ({p,q} : Finset V) ⊆ (S ∪ T).biUnion L ∩ F := by
    rw [union_biUnion]
    exact insert_subset (mem_inter.mpr ⟨mem_union.mpr (.inl (mem_sdiff.mp ps).1), hp⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr
        ⟨mem_union.mpr (.inr (mem_sdiff.mp qt).1), hq⟩))
  by_contra ne
  have c := card_le_card sub
  rw [card_pair ne] at c
  have d := card_sdiff_add_card_inter ((S ∪ T).biUnion L) F
  have e := card_le_card_sdiff_add_card (s := (S ∪ T).biUnion L) (t := {y})
  rw [card_singleton] at e
  omega

/-- Extra slack makes all endpoint vetoes from old roles unnecessary. -/
theorem robust_release (L : I → Finset V) (W : Finset V)
    (slack : ∀ S : Finset I, S.Nonempty → S.card + W.card + 2 ≤ (S.biUnion L).card)
    (y q : V) : Fits L (insert q (insert y W)) := by
  rw [fits_iff]
  intro S
  rcases eq_empty_or_nonempty S with rfl | h
  · simp
  have a := card_le_card_sdiff_add_card (s := S.biUnion L) (t := insert q (insert y W))
  have b := card_insert_le y W
  have c := card_insert_le q (insert y W)
  have d := slack S h
  omega

/-- Inside one previously placed pair either at most one site occurs,
or all occurrences use a single free endpoint, unless the pair splits. -/
theorem one_pair (F E : Finset V) (D : V → Finset V)
    (noSplit : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ y ∈ E, y ∈ D p →
      ∀ z ∈ E, z ∈ D q → y = z) :
    ∃ B C : Finset V, B.card ≤ 1 ∧ C.card ≤ 1 ∧
      (E.card ≤ 1 → B = ∅) ∧ ∀ p ∈ F, p ∉ B → ∀ y ∈ E, y ∈ D p → y ∈ C := by
  by_cases few : (E ∩ F.biUnion D).card ≤ 1
  · refine ⟨∅, E ∩ F.biUnion D, by simp, few, fun _ => rfl, ?_⟩
    exact fun p hp _ y hy yd => mem_inter.mpr ⟨hy, mem_biUnion.mpr ⟨p, hp, yd⟩⟩
  have big : ¬ E.card ≤ 1 := fun h => few ((card_le_card inter_subset_left).trans h)
  rw [card_le_one] at few
  push Not at few
  obtain ⟨y, hy, z, hz, ne⟩ := few
  obtain ⟨ye, yo⟩ := mem_inter.mp hy
  obtain ⟨ze, zo⟩ := mem_inter.mp hz
  obtain ⟨p, hp, yp⟩ := mem_biUnion.mp yo
  obtain ⟨q, hq, zq⟩ := mem_biUnion.mp zo
  have same : p = q := by
    by_contra bad
    exact ne (noSplit p hp q hq bad y ye yp z ze zq)
  subst q
  refine ⟨{p}, ∅, by simp, by simp, fun h => (big h).elim, ?_⟩
  intro r hr nr v ve vr
  have h := noSplit p hp r hr (Ne.symm (mt mem_singleton.mpr nr))
  exact (ne ((h y ye yp v ve vr).trans (h z ze zq v ve vr).symm)).elim

/-- Count only the pairs with two possible sites. -/
theorem count_double {J : Type*} (T : Finset J) (E B : J → Finset V)
    (small : ∀ i ∈ T, (B i).card ≤ 1)
    (skip : ∀ i ∈ T, (E i).card ≤ 1 → B i = ∅) :
    (T.biUnion B).card ≤ (T.filter fun i => 1 < (E i).card).card := by
  let R := T.filter fun i => 1 < (E i).card
  have sub : T.biUnion B ⊆ R.biUnion B := by
    intro x hx
    obtain ⟨i, hi, xi⟩ := mem_biUnion.mp hx
    have h : 1 < (E i).card := by
      by_contra! he
      rw [skip i hi he] at xi
      exact notMem_empty x xi
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi,h⟩, xi⟩
  have c := card_biUnion_le_card_mul R B 1 (fun i hi => small i (mem_filter.mp hi).1)
  rw [mul_one] at c
  exact (card_le_card sub).trans c

/-- A simultaneous obstruction if no new arm can be added. D p is the
set of middle sites seen by the root and the free high endpoint p.
A contains fixed or forced sites, U the mobile sites needing a veto.
E i consists of the sites on arm i that are adjacent to the new root.
The cover hypothesis expresses failure of direct placement at all
other sites. The last two hypotheses exclude the two local increases. -/
theorem obstruction {J : Type*} [Fintype J] (L : I → Finset V) (F A U : Finset V)
    (D : V → Finset V) (E : J → Finset V) (free : Fits L F)
    (mobile : ∀ y ∈ U, Fits L {y})
    (cover : ∀ p ∈ F, D p ⊆ A ∪ U ∪ univ.biUnion E)
    (noMove : ∀ y ∈ U, ∀ p ∈ F, y ∈ D p → ¬ Fits L {p,y})
    (noSplit : ∀ i, ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ y ∈ E i, y ∈ D p →
      ∀ z ∈ E i, z ∈ D q → y = z) :
    ∃ Q ⊆ F, F.card ≤ Q.card + U.card + (univ.filter fun i => 1 < (E i).card).card ∧
      (Q.biUnion D).card ≤ A.card + Fintype.card J := by
  classical
  let R (y : V) := F.filter fun p => y ∈ D p
  have cR : (U.biUnion R).card ≤ U.card := by
    suffices (U.biUnion R).card ≤ U.card * 1 by simpa only [mul_one] using this
    apply card_biUnion_le_card_mul
    intro y hy
    rw [card_le_one]
    intro p hp q hq
    obtain ⟨pf, yp⟩ := mem_filter.mp hp
    obtain ⟨qf, yq⟩ := mem_filter.mp hq
    exact unique_veto L F free y (mobile y hy) p q pf qf
      (noMove y hy p pf yp) (noMove y hy q qf yq)
  choose B C h using fun i => one_pair F (E i) D (noSplit i)
  have cB := count_double univ E B (fun i _ => (h i).1) (fun i _ => (h i).2.2.1)
  have cC := card_biUnion_le_card_mul univ C 1 (fun i _ => (h i).2.1)
  rw [mul_one, card_univ] at cC
  let Q := F \ (U.biUnion R ∪ univ.biUnion B)
  refine ⟨Q, sdiff_subset, ?_, ?_⟩
  · have a : F.card ≤ Q.card + (U.biUnion R ∪ univ.biUnion B).card :=
      card_le_card_sdiff_add_card
    have b := card_union_le (U.biUnion R) (univ.biUnion B)
    omega
  · have sub : Q.biUnion D ⊆ A ∪ univ.biUnion C := by
      intro y hy
      obtain ⟨p, hp, yp⟩ := mem_biUnion.mp hy
      obtain ⟨pf, ok⟩ := mem_sdiff.mp hp
      rcases mem_union.mp (cover p pf yp) with au | pair
      · rcases mem_union.mp au with ya | yu
        · exact mem_union.mpr (.inl ya)
        · exact (ok (mem_union.mpr (.inl
            (mem_biUnion.mpr ⟨y, yu, mem_filter.mpr ⟨pf, yp⟩⟩)))).elim
      · obtain ⟨i, hi, yi⟩ := mem_biUnion.mp pair
        have good : p ∉ B i := fun bad =>
          ok (mem_union.mpr (.inr (mem_biUnion.mpr ⟨i, hi, bad⟩)))
        exact mem_union.mpr (.inr (mem_biUnion.mpr
          ⟨i, hi, (h i).2.2.2 p pf good y yi yp⟩))
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left cC _))

/-- Expansion defeats the obstruction, including equality at the
endpoint threshold. -/
theorem expansion (D : V → Finset V) (F : Finset V) (a u v d t c : ℕ)
    (room : a + u + v ≤ F.card) (gap : d + t < c)
    (expand : ∀ Q ⊆ F, a ≤ Q.card → c ≤ (Q.biUnion D).card) :
    ¬ ∃ Q ⊆ F, F.card ≤ Q.card + u + v ∧ (Q.biUnion D).card ≤ d + t := by
  rintro ⟨Q, sub, size, budget⟩
  have := expand Q sub (by omega)
  omega

/-- In the robust case there are no vetoes from old roles. -/
theorem uniform_budget (a b m t r d c f v : ℕ)
    (stage : t < m) (mass : a+r+2*m ≤ b+3)
    (high : b+m ≤ f+r+2*t) (pairs : v ≤ t) (room : d+m ≤ c) :
    a+v ≤ f ∧ d+t < c := by
  omega

/-- Exact alternating-release test for two distinct sites, stated in
terms of the number of sites lost by each old set of roles. -/
theorem two_sites (L : I → Finset V) (p y : V) :
    Fits L {p,y} ↔ ∀ S : Finset I, S.card + (S.biUnion L ∩ {p,y}).card ≤
      (S.biUnion L).card := by
  rw [fits_iff]
  apply forall_congr'
  intro S
  have := card_sdiff_add_card_inter (S.biUnion L) {p,y}
  omega

/-- Rotation of a root. R consists of compatible roots including the
present one. E is a separate set of free endpoints. D contains available
neighbors only. The sites seen by E count once, those of R with multiplicity. -/
theorem root_rotation (R E Y : Finset V) (D : V → Finset V) (apart : Disjoint R E)
    (sites : ∀ p ∈ R ∪ E, D p ⊆ Y)
    (mass : Y.card < (∑ p ∈ R, (D p).card) + (E.biUnion D).card) :
    ∃ p ∈ R, ∃ q ∈ R ∪ E, p ≠ q ∧ ∃ y ∈ D p, y ∈ D q := by
  by_contra! bad
  have diff : (↑R : Set V).PairwiseDisjoint D := by
    intro p hp q hq ne
    exact disjoint_left.mpr fun y hy => bad p hp q (mem_union_left E hq) ne y hy
  have dis : Disjoint (R.biUnion D) (E.biUnion D) := by
    rw [disjoint_left]
    intro y hy hz
    obtain ⟨p, hp, yp⟩ := mem_biUnion.mp hy
    obtain ⟨q, hq, yq⟩ := mem_biUnion.mp hz
    exact bad p hp q (mem_union_right R hq) (disjoint_iff_ne.mp apart p hp q hq) y yp yq
  have sub : (R ∪ E).biUnion D ⊆ Y := biUnion_subset.mpr sites
  have c := card_le_card sub
  rw [union_biUnion, card_union_of_disjoint dis, card_biUnion diff] at c
  omega

/-- A degree-only threshold for the root rotation test. -/
theorem rotation_budget (R : Finset V) (D : V → Finset V) (x : V) (hx : x ∈ R)
    (k : ℕ) (low : ∀ p ∈ R, k ≤ (D p).card) (strict : k < (D x).card) :
    R.card * k + 1 ≤ ∑ p ∈ R, (D p).card := by
  have a := sum_le_sum (s := R.erase x) (f := fun _ => k) (g := fun p => (D p).card)
    (fun p hp => low p (mem_of_mem_erase hp))
  rw [sum_const_nat (m := k) (fun _ _ => rfl)] at a
  have b := card_erase_add_one hx
  have c : R.card * k = (R.erase x).card * k + k := by
    conv => lhs; rw [← b, Nat.add_mul, Nat.one_mul]
  have d := add_sum_erase R (fun p => (D p).card) hx
  omega

end BridgeExchange
