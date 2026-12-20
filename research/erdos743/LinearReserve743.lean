import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# A slack-sensitive packing lemma for Erdős 743

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
For a set of m distinct orders at most n, the theorem batch packs trees of
maximum degree at most D into K_n with maximum degree of the union at most
D + 64m, provided 1000000 (D + 64m) ≤ n. This is a partial result.

Insert the trees in decreasing order. After t insertions, the new tree has
order at most n - t. Reserve an independent set of b low-degree vertices.
A placed vertex receives weight equal to its number of reserve neighbours.
For a site y, let L(y) sum weights placed at sites cut off from y by edges
already occupied. The potential sums b L(y) + 1024 L(y)^2 across all y.
Averaging the incremental cost keeps this potential at most 256 b^2 t,
so at most t sites can lose half the reserve. These sites fit in the slack.
Hall's theorem uses the other sites of that same partial embedding.

The full transfer theorem has an explicit residual packing hypothesis.
Related work on tree packing includes Janzer and Montgomery (arXiv:2403.10515)
and Allen et al. (arXiv:2106.11720). No result from these papers is needed
in the proofs below. We use the finite Hall theorem in Mathlib.
-/

open Finset SimpleGraph
open scoped Classical

namespace LinearReserve743

variable {V W : Type*} [Fintype W]

/-- The graph H records edges already taken. The parameter t pays for at most
t unavailable *sites* when completing the reserve. -/
structure Sparse (H : SimpleGraph W) [DecidableRel H.Adj] (t : ℕ) : Prop where
  pos : 0 < Fintype.card W
  mass : ∑ x, H.degree x ≤ 2 * Fintype.card W * t
  cap : ∀ x, 1000000 * H.degree x ≤ Fintype.card W

def energy (b : ℕ) (L : W → ℕ) : ℕ :=
  ∑ y, (b * L y + 1024 * L y * L y)

def cost (H : SimpleGraph W) [DecidableRel H.Adj] (b : ℕ) (L : W → ℕ) (x : W) : ℕ :=
  ∑ y, if H.Adj x y then 2 * b + 2048 * L y else 0

variable {H : SimpleGraph W} [DecidableRel H.Adj] {t b : ℕ}

lemma flipSum (y : W) (a : ℕ) :
    (∑ x, if H.Adj x y then a else 0) = H.degree y * a := by
  have hh : univ.filter (fun x => H.Adj x y) = H.neighborFinset y := by
    ext x
    simp [adj_comm]
  rw [← sum_filter, hh, sum_const, card_neighborFinset_eq_degree, smul_eq_mul]

lemma cheap (h : Sparse H t) (bp : 0 < b) (L : W → ℕ)
    (hp : energy b L ≤ 256 * b * b * t) (A : Finset W)
    (ha : Fintype.card W ≤ 20 * A.card) :
    ∃ x ∈ A, cost H b L x ≤ 128 * b * t := by
  let n := Fintype.card W
  have hL : ∑ y, L y ≤ 256 * b * t := by
    apply Nat.le_of_mul_le_mul_left _ bp
    rw [mul_sum]
    calc
      _ ≤ energy b L := sum_le_sum fun y _ => Nat.le_add_right _ _
      _ ≤ 256 * b * b * t := hp
      _ = _ := by ac_rfl
  have hu : 1000000 * (∑ y, H.degree y * L y) ≤ n * (256 * b * t) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ y, n * L y := by
        apply sum_le_sum
        intro y _
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (h.cap y)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hL
  have hv : (∑ x, cost H b L x) ≤ 6 * n * b * t := by
    unfold cost
    rw [sum_comm]
    simp_rw [flipSum, mul_add, sum_add_distrib, ← sum_mul, mul_left_comm (H.degree _) 2048,
      ← mul_sum]
    have hm := Nat.mul_le_mul_right (2 * b) h.mass
    change (∑ x, H.degree x) * (2 * b) ≤ 2 * n * t * (2 * b) at hm
    nlinarith only [hu, hm, Nat.zero_le (n * b * t)]
  refine exists_le_of_sum_le (g := fun _ => 128 * b * t)
    (card_pos.mp (by have := h.pos; omega)) ?_
  rw [sum_const, smul_eq_mul]
  calc
    _ ≤ ∑ x, cost H b L x := sum_le_sum_of_subset (subset_univ A)
    _ ≤ 6 * n * b * t := hv
    _ ≤ A.card * (128 * b * t) := by
      have : 6 * n ≤ A.card * 128 := by unfold n; omega
      rw [← mul_assoc, ← mul_assoc A.card]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)

lemma increase (x : W) (w : ℕ) (L : W → ℕ) (hw : 1024 * w ≤ b) :
    energy b (fun y => (if H.Adj x y then w else 0) + L y)
      ≤ energy b L + w * cost H b L x := by
  unfold energy cost
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases hy : H.Adj x y
  · simp only [if_pos hy]
    nlinarith only [Nat.mul_le_mul_right w hw]
  · simp [hy]

lemma fewBad (bp : 0 < b) (L : W → ℕ) (hp : energy b L ≤ 256 * b * b * t) :
    (univ.filter fun y => b ≤ 2 * L y).card ≤ t := by
  let B := univ.filter fun y => b ≤ 2 * L y
  apply Nat.le_of_mul_le_mul_left (c := 256 * b * b) _ (by exact Nat.mul_pos (Nat.mul_pos (by decide) bp) bp)
  calc
    _ = ∑ _y ∈ B, 256 * b * b := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ B, (b * L y + 1024 * L y * L y) := by
      apply sum_le_sum
      intro y hy
      have h : b ≤ 2 * L y := (mem_filter.mp hy).2
      nlinarith only [Nat.mul_le_mul h h, Nat.zero_le (b * L y)]
    _ ≤ energy b L := sum_le_sum_of_subset (subset_univ B)
    _ ≤ _ := hp


/-- Every nonempty induced subforest has a vertex with at most one neighbour
inside it. A spanning tree of the complete graph extending that subforest
provides the witness, even when that subforest is disconnected. -/
lemma peel [Fintype V] {T : SimpleGraph V} (hT : T.IsAcyclic)
    {S : Finset V} (hs : S.Nonempty) :
    ∃ u ∈ S, ∃ p : V, ∀ v ∈ S, T.Adj u v → v = p := by
  have : Nonempty ↥S := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  obtain ⟨F, hF, _, hf⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic
    le_top (hT.induce (S : Set V))
  rcases subsingleton_or_nontrivial ↥S with hi | hi
  · obtain ⟨u, hu⟩ := hs
    refine ⟨u, hu, u, fun v hv _ => ?_⟩
    exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : ↥S) ⟨u, hu⟩)
  · obtain ⟨u, hu⟩ := hf.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, _, hp⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
    exact ⟨u, u.property, p, fun v hv hadj =>
      congrArg Subtype.val (hp ⟨v, hv⟩ (hF (induce_adj.mpr hadj)))⟩

def load (H : SimpleGraph W) [DecidableRel H.Adj] (w : V → ℕ)
    (S : Finset V) (f : V → W) (y : W) : ℕ :=
  ∑ v ∈ S, if H.Adj (f v) y then w v else 0

/-- An adaptive greedy embedding. Every site of the core had degree at most
64t in the forbidden graph before this step. The same embedding has low
quadratic cost for the full vector of reserve loads. -/
theorem embedCore [Fintype V] {T : SimpleGraph V} (hT : T.IsAcyclic)
    (h : Sparse H t) (bp : 0 < b) (w : V → ℕ) (hw : ∀ v, 1024 * w v ≤ b)
    (S : Finset V) (hs : 12 * S.card ≤ 11 * Fintype.card W)
    (hm : ∑ v ∈ S, w v ≤ 2 * b) :
    ∃ f : V → W, Set.InjOn f S ∧ (∀ v ∈ S, H.degree (f v) ≤ 64 * t) ∧
      (∀ u ∈ S, ∀ v ∈ S, T.Adj u v → ¬ H.Adj (f u) (f v)) ∧
      energy b (load H w S f) ≤ (∑ v ∈ S, w v) * (128 * b * t) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with hem | hne
  · subst S
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp h.pos
    exact ⟨fun _ => a, by simp [energy, load]⟩
  obtain ⟨u, hu, p, hp⟩ := peel hT hne
  let R := S.erase u
  have hR : R ⊂ S := erase_ssubset hu
  have hRcard : R.card + 1 = S.card := card_erase_add_one hu
  have hRm := (sum_le_sum_of_subset (f := w) hR.1).trans hm
  obtain ⟨f, fi, fd, fe, fp⟩ := ih R hR (by omega) hRm
  let A := (univ \ R.image f) \ H.neighborFinset (f p)
  have hA : Fintype.card W ≤ 20 * A.card := by
    have h1 := card_le_card_sdiff_add_card (s := univ \ R.image f)
      (t := H.neighborFinset (f p))
    rw [card_univ_sdiff, card_neighborFinset_eq_degree] at h1
    have h2 := card_image_le (s := R) (f := f)
    have h3 := h.cap (f p)
    unfold A
    omega
  have fp' : energy b (load H w R f) ≤ 256 * b * b * t :=
    fp.trans (by nlinarith only [Nat.mul_le_mul_right (128 * b * t) hRm])
  obtain ⟨x, hx, hcost⟩ := cheap h bp _ fp' A hA
  have hx' : ∀ v ∈ R, f v ≠ x := fun v hv hvx =>
    (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_image.mpr ⟨v, hv, hvx⟩)
  have hxf : ¬ H.Adj x (f p) :=
    fun he => (mem_sdiff.mp hx).2 ((H.mem_neighborFinset _ _).mpr he.symm)
  have hxd : H.degree x ≤ 64 * t := by
    have hc : H.degree x * (2 * b) ≤ 128 * b * t := by
      rw [← flipSum (H := H)]
      refine le_trans (sum_le_sum ?_) hcost
      intro y _
      by_cases hv : H.Adj y x
      · simp [hv, hv.symm]
      · simp [hv]
    apply Nat.le_of_mul_le_mul_right (c := 2 * b) _ (by omega)
    nlinarith only [hc]
  let g : V → W := fun v => if v = u then x else f v
  have gu : g u = x := by simp [g]
  have gr : ∀ v ∈ R, g v = f v := fun v hv => if_neg (mem_erase.mp hv).1
  have casesS : ∀ v ∈ S, v = u ∨ v ∈ R := by
    intro v hv
    by_cases he : v = u
    · exact Or.inl he
    exact Or.inr (mem_erase.mpr ⟨he, hv⟩)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro v hv a ha he
    rcases casesS v hv with rfl | hv'
    · rcases casesS a ha with rfl | ha'
      · rfl
      · rw [gu, gr a ha'] at he
        exact (hx' a ha' he.symm).elim
    rcases casesS a ha with rfl | ha'
    · rw [gr v hv', gu] at he
      exact (hx' v hv' he).elim
    rw [gr v hv', gr a ha'] at he
    exact fi hv' ha' he
  · intro v hv
    rcases casesS v hv with rfl | hv'
    · rw [gu]; exact hxd
    rw [gr v hv']; exact fd v hv'
  · intro v hv a ha he
    rcases casesS v hv with rfl | hv'
    · have ha' : a ∈ R := mem_erase.mpr ⟨he.ne.symm, ha⟩
      rw [gu, gr a ha', hp a ha he]; exact hxf
    rcases casesS a ha with rfl | ha'
    · rw [gr v hv', gu, hp v hv he.symm]; exact fun e => hxf e.symm
    rw [gr v hv', gr a ha']; exact fe v hv' a ha' he
  · have eq : load H w S g = fun y =>
        (if H.Adj x y then w u else 0) + load H w R f y := by
      funext y
      unfold load
      rw [← add_sum_erase _ _ hu, gu]
      exact congrArg (_ + ·) (sum_congr (show S.erase u = R from rfl)
        (fun v hv => by rw [gr v hv]))
    rw [eq, ← add_sum_erase S w hu, add_mul]
    exact (increase x (w u) _ (hw u)).trans
      (by rw [add_comm (w u * _)]; exact Nat.add_le_add fp (Nat.mul_le_mul_left _ hcost))


/-- A rectangular Hall criterion. Small sets have a large single list, and
large sets see every column except at most t of them. -/
lemma slackHall {I : Type*} [Fintype I] (Y : Finset W) (R : I → Finset W)
    (hY : Fintype.card I + t ≤ Y.card)
    (hr : ∀ i, Fintype.card I ≤ 2 * (Y \ R i).card)
    (hc : (univ.filter fun y => Fintype.card I ≤
      2 * (univ.filter fun i => y ∈ R i).card).card ≤ t) :
    ∃ g : I → W, Function.Injective g ∧ ∀ i, g i ∈ Y \ R i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro S
  rcases S.eq_empty_or_nonempty with hem | hs
  · simp [hem]
  by_cases small : 2 * S.card ≤ Fintype.card I
  · obtain ⟨i, hi⟩ := hs
    have hh : Y \ R i ⊆ S.biUnion (fun a => Y \ R a) :=
      fun _ hy => mem_biUnion.mpr ⟨i, hi, hy⟩
    exact le_trans (by have := hr i; omega) (card_le_card hh)
  let B := univ.filter fun y => Fintype.card I ≤ 2 * (univ.filter fun i => y ∈ R i).card
  have hh : Y \ B ⊆ S.biUnion (fun a => Y \ R a) := by
    intro y hy
    obtain ⟨hyY, hyB⟩ := mem_sdiff.mp hy
    by_contra hnot
    apply hyB
    have sub : S ⊆ univ.filter fun i => y ∈ R i := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ i, ?_⟩
      by_contra hn
      exact hnot (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hyY, hn⟩⟩)
    have := card_le_card sub
    exact mem_filter.mpr ⟨mem_univ y, by omega⟩
  have hb : B.card ≤ t := hc
  have hw := card_le_card_sdiff_add_card (s := Y) (t := B)
  have hi := card_le_univ S
  exact le_trans (by omega) (card_le_card hh)

variable [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- Independent reserve with only one or two old neighbours per vertex
(and possibly zero neighbours in the one-vertex tree). -/
lemma reserve (hT : T.IsTree) :
    ∃ Z : Finset V, Fintype.card V ≤ 6 * Z.card ∧
      (∀ u ∈ Z, T.degree u ≤ 2) ∧ ∀ u ∈ Z, ∀ v ∈ Z, ¬ T.Adj u v := by
  let S := univ.filter fun u => T.degree u ≤ 2
  let R := univ.filter fun u => ¬ T.degree u ≤ 2
  have ha : S.card + R.card = Fintype.card V := by
    simpa only [card_univ] using card_filter_add_card_filter_not
      (s := univ) (fun u => T.degree u ≤ 2)
  have hb : 3 * R.card ≤ 2 * Fintype.card V := by
    calc
      _ = ∑ _u ∈ R, (3 : ℕ) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ R, T.degree u := sum_le_sum fun _ hu =>
        Nat.lt_of_not_le (mem_filter.mp hu).2
      _ ≤ ∑ u, T.degree u := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := by rw [sum_degrees_eq_twice_card_edges]; have := hT.card_edgeFinset; omega
  let c := hT.coloringTwo
  let A := S.filter fun u => c u = 0
  let B := S.filter fun u => ¬ c u = 0
  have hc : A.card + B.card = S.card := card_filter_add_card_filter_not _
  by_cases big : B.card ≤ A.card
  · refine ⟨A, by omega, fun _ hu => (mem_filter.mp (mem_filter.mp hu).1).2, ?_⟩
    exact fun _ hu _ hv e =>
      c.valid e ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  · refine ⟨B, by omega, fun _ hu => (mem_filter.mp (mem_filter.mp hu).1).2, ?_⟩
    intro u hu v hv he
    have h1 : c u ≠ 0 := (mem_filter.mp hu).2
    have h2 : c v ≠ 0 := (mem_filter.mp hv).2
    exact c.valid he (by omega)

def weight (T : SimpleGraph V) [DecidableRel T.Adj] (Z : Finset V) (v : V) : ℕ :=
  (Z.filter fun u => T.Adj u v).card

lemma weightSum (Z S : Finset V) (hz : ∀ u ∈ Z, T.degree u ≤ 2) :
    ∑ v ∈ S, weight T Z v ≤ 2 * Z.card := by
  simp only [weight, card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _u ∈ Z, (2 : ℕ) := by
      apply sum_le_sum
      intro u hu
      rw [← card_filter]
      refine le_trans (card_le_card (t := T.neighborFinset u) ?_) ?_
      · exact fun v hv => (T.mem_neighborFinset u v).mpr (mem_filter.mp hv).2
      · rw [card_neighborFinset_eq_degree]; exact hz u hu
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

noncomputable def denied (T : SimpleGraph V) [DecidableRel T.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] (S : Finset V) (f : V → W) (u : V) : Finset W :=
  (S.filter fun v => T.Adj u v).biUnion fun v => H.neighborFinset (f v)

omit [Fintype V] in
lemma deniedCol (Z S : Finset V) (f : V → W) (y : W) :
    (univ.filter fun u : ↥Z => y ∈ denied T H S f u).card ≤
      load H (weight T Z) S f y := by
  rw [card_filter, sum_coe_sort Z (fun u => if y ∈ denied T H S f u then 1 else 0)]
  have h1 : ∀ v, (if H.Adj (f v) y then weight T Z v else 0) =
      ∑ u ∈ Z, if T.Adj u v ∧ H.Adj (f v) y then 1 else 0 := by
    intro v
    by_cases h : H.Adj (f v) y <;> simp [h, weight]
  unfold load
  simp_rw [h1]
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  split
  next h =>
    obtain ⟨v, hv, hy⟩ := mem_biUnion.mp h
    have := single_le_sum (f := fun a => if T.Adj u a ∧ H.Adj (f a) y then 1 else (0 : ℕ))
      (fun _ _ => Nat.zero_le _) (mem_filter.mp hv).1
    simpa only [if_pos (And.intro (mem_filter.mp hv).2
      ((H.mem_neighborFinset _ _).mp hy))] using this
  next => exact Nat.zero_le _


/-- At most t new sites can be lost in a host of order n, when the guest has
at most n−t vertices. All vertices of degree above two go to sites of old
degree at most 64t. No asymptotic threshold and no lower bound on t. -/
theorem insertTree (hT : T.IsTree) (h : Sparse H t)
    (hs : Fintype.card V + t ≤ Fintype.card W)
    (hd : 12288 * T.maxDegree ≤ Fintype.card W) :
    ∃ f : V ↪ W, Disjoint (T.map f) H ∧
      ∀ v, H.degree (f v) ≤ 64 * t ∨ T.degree v ≤ 2 := by
  have hp := h.pos
  by_cases small : 2 * Fintype.card V ≤ Fintype.card W
  · obtain ⟨f, fi, fd, fe, _⟩ := embedCore hT.isAcyclic h hp (fun _ => 0)
      (by simp) univ (by rw [card_univ]; omega) (by simp)
    let e : V ↪ W := ⟨f, fun _ _ => fi (mem_univ _) (mem_univ _)⟩
    refine ⟨e, SimpleGraph.disjoint_left.mpr ?_, fun v => Or.inl (fd v (mem_univ _))⟩
    intro x y he
    obtain ⟨u, v, huv, rfl, rfl⟩ := (map_adj e T x y).mp he
    exact fe u (mem_univ _) v (mem_univ _) huv
  obtain ⟨Z, hz, low, indep⟩ := reserve hT
  let S := univ \ Z
  have sc : S.card + Z.card = Fintype.card V := by
    unfold S
    rw [card_univ_sdiff]
    have := card_le_univ Z
    omega
  have bp : 0 < Z.card := by omega
  have hw : ∀ v, 1024 * weight T Z v ≤ Z.card := by
    intro v
    have hh : weight T Z v ≤ T.degree v := by
      rw [← card_neighborFinset_eq_degree]
      exact card_le_card fun u hu => (T.mem_neighborFinset _ _).mpr (mem_filter.mp hu).2.symm
    have := T.degree_le_maxDegree v
    omega
  have hm := weightSum Z S low
  obtain ⟨f, fi, fd, fe, fp⟩ := embedCore hT.isAcyclic h bp _ hw S (by omega) hm
  let Y := univ \ S.image f
  let R : ↥Z → Finset W := fun u => denied T H S f u
  have hY : Fintype.card ↥Z + t ≤ Y.card := by
    unfold Y
    rw [Fintype.card_coe, card_univ_sdiff, card_image_of_injOn fi]
    omega
  have hr : ∀ u, Fintype.card ↥Z ≤ 2 * (Y \ R u).card := by
    intro u
    let D := S.filter fun v => T.Adj u v
    have hD : D.card ≤ 2 := by
      have hh : D ⊆ T.neighborFinset u := fun _ hv =>
        (T.mem_neighborFinset _ _).mpr (mem_filter.mp hv).2
      exact (card_le_card hh).trans (by rw [card_neighborFinset_eq_degree]; exact low u u.2)
    have hu : 1000000 * (R u).card ≤ 2 * Fintype.card W := by
      calc
        _ ≤ 1000000 * ∑ v ∈ D, (H.neighborFinset (f v)).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
        _ ≤ ∑ _v ∈ D, Fintype.card W := by
          rw [mul_sum]
          apply sum_le_sum
          intro v _
          rw [card_neighborFinset_eq_degree]
          exact h.cap _
        _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hD
    have hy := card_le_card_sdiff_add_card (s := Y) (t := R u)
    rw [Fintype.card_coe] at hY ⊢
    omega
  have hc : (univ.filter fun y => Fintype.card ↥Z ≤
      2 * (univ.filter fun u => y ∈ R u).card).card ≤ t := by
    have hh : energy Z.card (load H (weight T Z) S f) ≤ 256 * Z.card * Z.card * t :=
      fp.trans (by nlinarith only [Nat.mul_le_mul_right (128 * Z.card * t) hm])
    refine le_trans (card_le_card ?_) (fewBad bp _ hh)
    intro y hy
    have hy' := (mem_filter.mp hy).2
    rw [Fintype.card_coe] at hy'
    exact mem_filter.mpr ⟨mem_univ _, hy'.trans
      (Nat.mul_le_mul_left 2 (deniedCol Z S f y))⟩
  obtain ⟨g, gi, good⟩ := slackHall Y R hY hr hc
  let f' : V → W := fun u => if hu : u ∈ Z then g ⟨u, hu⟩ else f u
  have gz : ∀ u (hu : u ∈ Z), f' u = g ⟨u, hu⟩ := fun _ hu => dif_pos hu
  have gs : ∀ u, u ∉ Z → f' u = f u := fun _ hu => dif_neg hu
  have ins : ∀ u, u ∉ Z → u ∈ S := fun _ hu => mem_sdiff.mpr ⟨mem_univ _, hu⟩
  have sep : ∀ u ∈ Z, ∀ v ∈ S, f' u ≠ f' v := by
    intro u hu v hv he
    rw [gz u hu, gs v (mem_sdiff.mp hv).2] at he
    exact (mem_sdiff.mp (mem_sdiff.mp (good ⟨u, hu⟩)).1).2
      (mem_image.mpr ⟨v, hv, he.symm⟩)
  have inj : Function.Injective f' := by
    intro u v e
    by_cases hu : u ∈ Z
    · by_cases hv : v ∈ Z
      · rw [gz u hu, gz v hv] at e
        exact congrArg Subtype.val (gi e)
      exact (sep u hu v (ins _ hv) e).elim
    by_cases hv : v ∈ Z
    · exact (sep v hv u (ins _ hu) e.symm).elim
    rw [gs u hu, gs v hv] at e
    exact fi (ins _ hu) (ins _ hv) e
  have cross : ∀ u ∈ Z, ∀ v, T.Adj u v → ¬ H.Adj (f' u) (f' v) := by
    intro u hu v huv he
    have hv := fun hv => indep u hu v hv huv
    rw [gz u hu, gs v hv] at he
    exact (mem_sdiff.mp (good ⟨u, hu⟩)).2 (mem_biUnion.mpr
      ⟨v, mem_filter.mpr ⟨ins _ hv, huv⟩, (H.mem_neighborFinset _ _).mpr he.symm⟩)
  let e : V ↪ W := ⟨f', inj⟩
  refine ⟨e, SimpleGraph.disjoint_left.mpr ?_, ?_⟩
  · intro x y he
    obtain ⟨u, v, huv, rfl, rfl⟩ := (map_adj e T x y).mp he
    change ¬ H.Adj (f' u) (f' v)
    by_cases hu : u ∈ Z
    · exact cross u hu v huv
    by_cases hv : v ∈ Z
    · exact fun he => cross v hv u huv.symm he.symm
    rw [gs u hu, gs v hv]
    exact fe u (ins _ hu) v (ins _ hv) huv
  · intro v
    by_cases hv : v ∈ Z
    · exact Or.inr (low v hv)
    left
    change H.degree (f' v) ≤ _
    rw [gs v hv]
    exact fd v (ins _ hv)


lemma unionDegree (H K : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel K.Adj]
    [DecidableRel (H ⊔ K).Adj] (x : W) :
    (H ⊔ K).degree x ≤ H.degree x + K.degree x := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sup,
    ← H.card_neighborFinset_eq_degree, ← K.card_neighborFinset_eq_degree]
  exact card_union_le _ _

lemma imageDegree (e : V ↪ W) [DecidableRel (T.map e).Adj] (u : V) :
    (T.map e).degree (e u) ≤ T.degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply le_trans _ (card_image_le (s := T.neighborFinset u) (f := e))
  apply card_le_card
  intro y hy
  obtain ⟨a, b', hab, he, rfl⟩ := (map_adj e T _ _).mp
    (((T.map e).mem_neighborFinset _ _).mp hy)
  obtain rfl := e.injective he
  exact mem_image.mpr ⟨b', (T.mem_neighborFinset _ _).mpr hab, rfl⟩

omit [Fintype V] [DecidableRel T.Adj] in
lemma outsideDegree (e : V ↪ W) [DecidableRel (T.map e).Adj] (x : W)
    (hx : ¬ ∃ u, e u = x) : (T.map e).degree x = 0 := by
  rw [← card_neighborFinset_eq_degree, card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨a, _, _, ha, _⟩ := (map_adj e T _ _).mp
    (((T.map e).mem_neighborFinset _ _).mp hy)
  exact hx ⟨a, ha⟩

/-- One insertion preserves the linear degree bound for the union. -/
lemma advance {D : ℕ} (hT : T.IsTree) (ht : T.maxDegree ≤ D)
    (h : Sparse H t) (hd : 1000000 * D ≤ Fintype.card W)
    (hc : ∀ x, H.degree x ≤ D + 64 * t) (hs : Fintype.card V + t ≤ Fintype.card W) :
    ∃ e : V ↪ W, Disjoint (T.map e) H ∧
      (H ⊔ T.map e).edgeFinset.card ≤ H.edgeFinset.card + Fintype.card V - 1 ∧
      ∀ x, (H ⊔ T.map e).degree x ≤ D + 64 * (t + 1) := by
  obtain ⟨e, he, hd'⟩ := insertTree hT h hs (by omega)
  refine ⟨e, he, ?_, ?_⟩
  · rw [edgeFinset_sup]
    apply le_trans (card_union_le _ _)
    rw [card_edgeFinset_map]
    have := hT.card_edgeFinset
    omega
  · intro x
    apply le_trans (unionDegree _ _ _)
    by_cases hx : ∃ u, e u = x
    · obtain ⟨u, rfl⟩ := hx
      have h1 := imageDegree (T := T) e u
      have h2 := T.degree_le_maxDegree u
      have h3 := hc (e u)
      have h4 := hd' u
      omega
    · have := hc x
      rw [outsideDegree e x hx]
      omega

variable {n : ℕ}

/-- Pairwise disjoint copies with a common upper bound on their union. -/
def Inside (G : SimpleGraph (Fin n)) (S : Finset ℕ) (F : (k : ℕ) → SimpleGraph (Fin k))
    (f : (k : ℕ) → Fin k → Fin n) : Prop :=
  (∀ k ∈ S, Function.Injective (f k)) ∧
  (∀ k ∈ S, (F k).map (f k) ≤ G) ∧
  ∀ k ∈ S, ∀ l ∈ S, k < l → Disjoint ((F k).map (f k)) ((F l).map (f l))

/-- Distinct orders supply the slack automatically. No gap between consecutive
orders is assumed, and the set may contain the spanning tree. -/
theorem batch {D : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (F : (k : ℕ) → SimpleGraph (Fin k)) [∀ k, DecidableRel (F k).Adj]
    (ht : ∀ k ∈ S, k ≤ n ∧ (F k).IsTree ∧ (F k).maxDegree ≤ D)
    (budget : 1000000 * (D + 64 * S.card) ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (f : (k : ℕ) → Fin k → Fin n),
      Inside G S F f ∧ G.edgeFinset.card ≤ ∑ k ∈ S, (k - 1) ∧
      ∀ x, G.degree x ≤ D + 64 * S.card := by
  induction S using Finset.induction_on_min with
  | empty =>
    refine ⟨⊥, fun _ _ => ⟨0, hn⟩, by simp [Inside], by simp, ?_⟩
    intro x
    rw [← card_neighborFinset_eq_degree]
    simp
  | insert k S hlt ih =>
    have hk : k ∉ S := fun hk => (lt_irrefl k) (hlt k hk)
    rw [card_insert_of_notMem hk] at budget ⊢
    have hT := ht k (mem_insert_self k S)
    have ht' := fun l (hl : l ∈ S) => ht l (mem_insert_of_mem hl)
    obtain ⟨H, f, ⟨fi, fm, fj⟩, hm, hc⟩ := ih ht' (by omega)
    have hsubset : S ⊆ Ioc k n := fun l hl => mem_Ioc.mpr ⟨hlt l hl, (ht' l hl).1⟩
    have hsize := card_le_card hsubset
    rw [Nat.card_Ioc] at hsize
    have htotal : ∑ i ∈ S, (i - 1) ≤ S.card * n := by
      simpa only [smul_eq_mul] using
        sum_le_card_nsmul S (fun i => i - 1) n (fun i hi => by have := (ht' i hi).1; omega)
    have hs : Sparse H S.card := by
      constructor
      · simpa only [Fintype.card_fin] using hn
      · rw [sum_degrees_eq_twice_card_edges, Fintype.card_fin, mul_assoc, mul_comm n]
        exact Nat.mul_le_mul_left 2 (hm.trans htotal)
      · intro x
        rw [Fintype.card_fin]
        have := hc x
        omega
    obtain ⟨e, he, hnew, hdeg⟩ := advance hT.2.1 hT.2.2 hs
      (by rw [Fintype.card_fin]; omega) hc (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    let f' : (l : ℕ) → Fin l → Fin n := Function.update f k e
    have fk : f' k = e := Function.update_self _ _ _
    have fr : ∀ l ∈ S, f' l = f l := fun l hl => Function.update_of_ne (hlt l hl).ne' _ _
    refine ⟨H ⊔ (F k).map e, f', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · rw [fk]; exact e.injective
      rw [fr _ hl]; exact fi l hl
    · intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · rw [fk]; exact le_sup_right
      rw [fr _ hl]; exact le_sup_of_le_left (fm l hl)
    · intro i hi j hj hij
      have hj' : j ∈ S := by
        rcases mem_insert.mp hj with rfl | hj
        · rcases mem_insert.mp hi with rfl | hi
          · exact (lt_irrefl _ hij).elim
          have := hlt i hi
          omega
        exact hj
      rw [fr j hj']
      rcases mem_insert.mp hi with rfl | hi
      · rw [fk]; exact he.mono_right (fm _ hj')
      rw [fr i hi]; exact fj i hi j hj' hij
    · rw [sum_insert hk]
      rw [Fintype.card_fin] at hnew
      apply le_trans _ (le_trans hnew (by omega))
      exact le_of_eq (congrArg Finset.card (congrArg (@SimpleGraph.edgeFinset _ _)
        (Subsingleton.elim _ _)))
    · intro x
      apply le_trans _ (hdeg x)
      exact le_of_eq (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _))

noncomputable def common (B : SimpleGraph (Fin n)) (U : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun y => ∀ x ∈ U, B.Adj x y

/-- The loss for a common neighbourhood is bounded even for sets meeting
the images of the large-degree vertices. The extra unit accounts for loops. -/
lemma commonBound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ)
    (hg : ∀ x, G.degree x ≤ d) (U : Finset (Fin n)) :
    n ≤ (common Gᶜ U).card + U.card * (d + 1) := by
  let M := U.biUnion fun x => insert x (G.neighborFinset x)
  have hm : M.card ≤ U.card * (d + 1) := by
    apply le_trans card_biUnion_le
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro x _
    exact (card_insert_le _ _).trans (by rw [card_neighborFinset_eq_degree]; have := hg x; omega)
  have hs : univ \ M ⊆ common Gᶜ U := by
    unfold common
    intro y hy
    have hy' := (mem_sdiff.mp hy).2
    simp only [mem_filter, mem_univ, true_and]
    intro x hx
    refine (G.compl_adj _ _).mpr ⟨?_, ?_⟩
    · rintro rfl
      exact hy' (mem_biUnion.mpr ⟨_, hx, mem_insert_self _ _⟩)
    · intro he
      exact hy' (mem_biUnion.mpr ⟨x, hx, mem_insert_of_mem ((G.mem_neighborFinset x y).mpr he)⟩)
  have hc := card_le_card hs
  rw [card_univ_sdiff, Fintype.card_fin] at hc
  omega

lemma triangular (n : ℕ) : ∑ k ∈ Icc 2 n, (k - 1) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have eq : Icc 2 (n+1) = insert (n+1) (Icc 2 n) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [eq, sum_insert (by simp), ih, Nat.choose_succ_succ]
    simp

lemma residual (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {S : Finset ℕ}
    (hs : S ⊆ Icc 2 n) (hm : G.edgeFinset.card ≤ ∑ k ∈ S, (k - 1)) :
    ∑ k ∈ Icc 2 n \ S, (k - 1) ≤ Gᶜ.edgeFinset.card := by
  have h := sum_sdiff (f := fun k => k - 1) hs
  rw [triangular] at h
  have hh : n.choose 2 ≤ G.edgeFinset.card + Gᶜ.edgeFinset.card := by
    have hu := card_union_le G.edgeFinset Gᶜ.edgeFinset
    have heq : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      rw [← edgeFinset_sup]
      ext e
      simp only [mem_edgeFinset]
      rw [sup_compl_eq_top]
    rw [heq, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hu
    exact hu
  omega

end LinearReserve743

-- Verbatim definition from google-deepmind/formal-conjectures, file
-- FormalConjectures/ErdosProblems/743.lean, revision
-- 9097e2f90e66d2f6244209cb1c07f7120d17ec53 (Apache-2.0).
namespace Erdos743

def IsPacking (n : ℕ) (S : Set ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ f : (k : S) → Fin k → Fin n, (∀ k : S, Function.Injective (f k)) ∧
    ∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet
end Erdos743

namespace LinearReserve743
variable {n D : ℕ} {F : (k : ℕ) → SimpleGraph (Fin k)}

lemma restrictPacking {G : SimpleGraph (Fin n)} {S : Finset ℕ}
    {f : (k : ℕ) → Fin k → Fin n} (hf : Inside G S F f) :
    Erdos743.IsPacking n (↑S : Set ℕ) F := by
  refine ⟨fun k => f k, fun k => hf.1 k k.property, ?_⟩
  exact fun i j hij => disjoint_edgeSet.mpr (hf.2.2 i i.property j j.property hij)

/-- A standalone unconditional packing result on the set of exceptional orders. -/
theorem packExceptions (hn : 0 < n) (S : Finset ℕ)
    (F : (k : ℕ) → SimpleGraph (Fin k)) [∀ k, DecidableRel (F k).Adj]
    (ht : ∀ k ∈ S, k ≤ n ∧ (F k).IsTree ∧ (F k).maxDegree ≤ D)
    (budget : 1000000 * (D + 64 * S.card) ≤ n) :
    Erdos743.IsPacking n (↑S : Set ℕ) F := by
  obtain ⟨_, _, h, _⟩ := batch hn S F ht budget
  exact restrictPacking h

/-- Only the completion in a dense host is an additional premise. In the
asymptotic application it follows on paper from Theorem 8 of Allen, Böttcher,
Clemens, Hladký, Piguet and Taraz, arXiv:2106.11720. That external theorem
is not asserted or assumed as an axiom in this file. -/
theorem packingOfCompletion (hn : 0 < n) (S : Finset ℕ)
    (F : (k : ℕ) → SimpleGraph (Fin k)) [∀ k, DecidableRel (F k).Adj]
    (hs : S ⊆ Icc 2 n) (ht : ∀ k ∈ S, (F k).IsTree ∧ (F k).maxDegree ≤ D)
    (budget : 1000000 * (D + 64 * S.card) ≤ n)
    (finish : ∀ B : SimpleGraph (Fin n),
      (∑ k ∈ Icc 2 n \ S, (k - 1)) ≤ B.edgeFinset.card →
      (∀ U : Finset (Fin n), n ≤ (common B U).card +
        U.card * (D + 64 * S.card + 1)) →
      ∃ g, Inside B (Icc 2 n \ S) F g) :
    Erdos743.IsPacking n (Set.Icc 2 n) F := by
  obtain ⟨G, f, hf, hm, hc⟩ := batch hn S F
    (fun k hk => ⟨(mem_Icc.mp (hs hk)).2, ht k hk⟩) budget
  obtain ⟨g, hg⟩ := finish Gᶜ (by
    apply le_trans (residual G hs hm)
    exact le_of_eq (congrArg Finset.card (congrArg (@SimpleGraph.edgeFinset _ _)
      (Subsingleton.elim _ _)))) (commonBound G _ hc)
  let a : (k : ℕ) → Fin k → Fin n := fun k => if k ∈ S then f k else g k
  have other : ∀ k ∈ Set.Icc 2 n, k ∉ S → k ∈ Icc 2 n \ S :=
    fun _ hk h => mem_sdiff.mpr ⟨mem_Icc.mpr hk, h⟩
  refine ⟨fun k => a k, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    change Function.Injective (a k)
    unfold a
    split
    next h => exact hf.1 _ h
    next h => exact hg.1 _ (other _ hk h)
  · rintro ⟨k, hk⟩ ⟨l, hl⟩ hkl
    apply disjoint_edgeSet.mpr
    change Disjoint ((F k).map (a k)) ((F l).map (a l))
    unfold a
    by_cases h : k ∈ S <;> by_cases j : l ∈ S <;> simp only [h, j, if_true, if_false]
    · exact hf.2.2 k h l j hkl
    · exact disjoint_compl_right.mono (hf.2.1 _ h) (hg.2.1 _ (other _ hl j))
    · exact (disjoint_compl_right.mono (hf.2.1 _ j) (hg.2.1 _ (other _ hk h))).symm
    · exact hg.2.2 k (other _ hk h) l (other _ hl j) hkl

end LinearReserve743
