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


/-!
# Marked batches in two layers of occupied edges
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 2026-12-20.
Companion to LinearReserve743.lean at b0df780460e5f042bc60a0f84d8b1622d7107ff2.
For distinct decreasing orders, core vertices respect both degree budgets.
See TR.markedBatch for the exact hypotheses on the external prescriptions.
TR.dichotomy gives a separated set or a fan of original leaves.
No general tree packing conjecture or external completion theorem is assumed.
-/

open Finset SimpleGraph LinearReserve743
open scoped Classical
namespace TR
variable {W V : Type} [Fintype W] {A B : SimpleGraph W}
  [DecidableRel A.Adj] [DecidableRel B.Adj] {a t D : ℕ}

lemma subEst (x y : ℕ) : x ≤ x-y+y := by omega

def pairs (D : ℕ) (L : W → ℕ) : ℕ := ∑ y, (L y * L y - D * L y)

def cst (A : SimpleGraph W) [DecidableRel A.Adj] (L : W → ℕ) (x : W) :=
  ∑ y, if A.Adj x y then L y else 0

lemma step (x : W) (L : W → ℕ) {w : ℕ} (h : w ≤ D) :
    pairs D (fun y => (if A.Adj x y then w else 0) + L y)
    ≤ pairs D L + 2*w*cst A L x := by
  unfold pairs cst
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases hx : A.Adj x y <;> simp only [hx, if_true,if_false]
  · apply Nat.sub_le_iff_le_add.mpr
    nlinarith only [Nat.mul_le_mul_right w h, subEst (L y * L y) (D * L y)]
  · simp

lemma charge (S : Finset V) (w : V → ℕ) (f : V → W)
    (fd : ∀ v ∈ S, A.degree (f v) ≤ 200*a) (c : ℕ)
    (cap : ∀ x, 100000000*c*A.degree x ≤ Fintype.card W) :
    100000000*c*(∑ x, cst A (load A w S f) x) ≤
      Fintype.card W * (200*a*(∑ v ∈ S, w v)) := by
  have mass : ∑ y, load A w S f y ≤ 200*a*(∑ v ∈ S, w v) := by
    unfold load
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro v hv
    simp_rw [adj_comm (u := f v)]
    rw [flipSum]
    exact Nat.mul_le_mul_right _ (fd _ hv)
  unfold cst
  rw [sum_comm]
  simp_rw [flipSum]
  refine le_trans ?_ (Nat.mul_le_mul_left _ mass)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (cap y)

def phi (D t : ℕ) (L M : W → ℕ) := (t+1)*pairs D L + 2*pairs D M

set_option maxHeartbeats 1200000 in
lemma chooseSite (S : Finset V) (w : V → ℕ) (f : V → W)
    (fa : ∀ v ∈ S, A.degree (f v) ≤ 200*a)
    (fb : ∀ v ∈ S, B.degree (f v) ≤ 200*t)
    (ca : ∀ x, 100000000*(a+1)*A.degree x ≤ Fintype.card W)
    (cb : ∀ x, 100000000*B.degree x ≤ Fintype.card W)
    (pos : 0 < Fintype.card W) (C : Finset W) (hc : Fintype.card W ≤ 50*C.card) :
    ∃ x ∈ C, 1000*((t+1)*cst A (load A w S f) x + 2*cst B (load B w S f) x)
      ≤ (t+1)*(∑ v ∈ S, w v) := by
  let n := Fintype.card W
  let M := ∑ v ∈ S, w v
  have ha := charge S w f fa (a+1) ca
  have hb := charge S w f fb 1 (by simpa using cb)
  let u := cst A (load A w S f)
  let v := cst B (load B w S f)
  have h1 : 100000000*(∑ x, u x) ≤ n*200*M := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos a)
    change 100000000*(a+1)*(∑ x, u x) ≤ n*(200*a*M) at ha
    nlinarith only [ha, Nat.zero_le (n*M)]
  have h2 : 100000000*1*(∑ x, v x) ≤ n*(200*t*M) := hb
  refine exists_le_of_sum_le (g := fun _ => (t+1)*M) (card_pos.mp (by omega)) ?_
  rw [sum_const,smul_eq_mul]
  refine le_trans (sum_le_sum_of_subset (subset_univ C)) ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
  change 1000*((t+1)*(∑ x, u x)+2*(∑ x, v x)) ≤ C.card*((t+1)*M)
  have h3 := Nat.mul_le_mul_right ((t+1)*M) hc
  change n*((t+1)*M) ≤ _ at h3
  nlinarith only [Nat.mul_le_mul_left (t+1) h1,h2,h3,Nat.zero_le (n*M),Nat.zero_le (n*t*M)]

lemma badCount (L : W → ℕ) {b : ℕ} (hd : 16*D ≤ b) :
    (univ.filter fun y => b ≤ 8*L y).card*(b*b) ≤ 128*pairs D L := by
  unfold pairs
  rw [mul_sum]
  let I := univ.filter fun y => b ≤ 8*L y
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ I))
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have h := (mem_filter.mp hy).2
  have h1 : 2*D ≤ L y := by omega
  nlinarith only [Nat.mul_le_mul h h,Nat.mul_le_mul_right (L y) h1,
    subEst (L y*L y) (D*L y)]

set_option maxHeartbeats 1200000 in
lemma bad (L M : W → ℕ) {b : ℕ} (hp : 0 < b) (hd : 16*D ≤ b)
    (h : 1000 * phi D t L M ≤ (t+1)*((2*b)*(2*b))) :
    (univ.filter fun y => b ≤ 2*(L y + M y)).card ≤ t/2 := by
  let I := univ.filter fun y => b ≤ 8*L y
  let J := univ.filter fun y => b ≤ 8*M y
  have hi : I.card*(b*b) ≤ 128*pairs D L := badCount L hd
  have hj : J.card*(b*b) ≤ 128*pairs D M := badCount M hd
  have h1 : (t+1)*I.card + 2*J.card < t+1 := by
    suffices aux : ((t+1)*I.card + 2*J.card)*(b*b) < (t+1)*(b*b) from Nat.lt_of_mul_lt_mul_right aux
    unfold phi at h
    nlinarith only [Nat.mul_le_mul_left (t+1) hi,hj,h,Nat.mul_pos hp hp,Nat.zero_le (t*b*b)]
  have h2 : I.card = 0 := by nlinarith
  refine le_trans (card_le_card (t := I ∪ J) ?_) ((card_union_le _ _).trans (by omega))
  intro y hy
  simp only [I,J,mem_union,mem_filter,mem_univ,true_and]
  have := (mem_filter.mp hy).2
  omega
end TR

open Finset SimpleGraph LinearReserve743
open scoped Classical
namespace TR
variable {W V : Type} [Fintype W] {A B : SimpleGraph W}
  [DecidableRel A.Adj] [DecidableRel B.Adj] {a t D : ℕ}
variable [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] {Q : ℕ}


structure Layer (A B : SimpleGraph W) [DecidableRel A.Adj] [DecidableRel B.Adj]
    (a t Q D : ℕ) : Prop where
  size : 1000000*(Q+1)*(a+2*Q+1) ≤ (Fintype.card W)
  massA : ∑ x, A.degree x ≤ 2*(Fintype.card W)*a
  massB : ∑ x, B.degree x ≤ 2*(Fintype.card W)*t
  capA : ∀ x, 100000000*(a+1)*A.degree x ≤ (Fintype.card W)
  capB : ∀ x, 100000000*B.degree x ≤ (Fintype.card W)
  deg : 100000000*D ≤ (Fintype.card W)

lemma Layer.room (h : Layer A B a t Q D) : 1000000*(Q+1) ≤ (Fintype.card W) :=
  le_trans (Nat.le_mul_of_pos_right _ (by omega)) h.size

def hot (A : SimpleGraph W) [DecidableRel A.Adj] (a : ℕ) :=
  univ.filter fun x => 200*a < A.degree x

lemma countHot (m : ∑ x, A.degree x ≤ 2*(Fintype.card W)*a) : 100*(hot A a).card ≤ (Fintype.card W) := by
  have hu : (hot A a).card*(200*a+1) ≤ 2*(Fintype.card W)*a := by
    rw [← smul_eq_mul,← sum_const]
    exact le_trans (sum_le_sum (s := hot A a) (fun _ hx => (mem_filter.mp hx).2))
      ((sum_le_sum_of_subset (subset_univ _)).trans m)
  by_contra! hn
  nlinarith [Nat.mul_le_mul_right a hn.le]

omit [Fintype W] [Fintype V] in
lemma loadAdd (S : Finset V) (w : V → ℕ) (f g : V → W) {u : V} (hu : u ∈ S)
    (gr : ∀ v ∈ S.erase u, g v = f v) :
    load A w S g = fun y => (if A.Adj (g u) y then w u else 0) + load A w (S.erase u) f y := by
  funext y
  unfold load
  rw [← add_sum_erase _ _ hu]
  exact congrArg (_ + ·) (sum_congr rfl fun v hv => by rw [gr v hv])

variable [DecidableRel (A ⊔ B).Adj]

set_option maxHeartbeats 1200000 in
omit [DecidableRel T.Adj] in
theorem core (h : Layer A B a t Q D) (ht : T.IsAcyclic)
    (P : Finset V) (L : V → Finset W) (pc : P.card ≤ 2*Q)
    (pe : t < 2*Q ∨ P = ∅) (ln : ∀ u, (Fintype.card W) ≤ 3*(L u).card)
    (lp : ∀ u, u ∉ P → L u = univ)
    (w : V → ℕ) (hw : ∀ u, w u ≤ D)
    (S : Finset V) (sc : 16*S.card ≤ 15*(Fintype.card W)) :
    ∃ f : V → W, Set.InjOn f S ∧
      (∀ v ∈ S, A.degree (f v) ≤ 200*a ∧ B.degree (f v) ≤ 200*t ∧ f v ∈ L v) ∧
      (∀ u ∈ S, ∀ v ∈ S, T.Adj u v → ¬ (A ⊔ B).Adj (f u) (f v)) ∧
      1000*phi D t (load A w S f) (load B w S f) ≤ (t+1)*((∑ v ∈ S,w v)*(∑ v ∈ S,w v)) := by
  have big := h.room
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with hem | hne
  · subst S
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < (Fintype.card W) by omega)
    exact ⟨fun _ => x, by simp [load,phi,pairs]⟩
  obtain ⟨u,hu,p,hp,small⟩ : ∃ u ∈ S, ∃ p : V,
      (∀ v ∈ S, T.Adj u v → v = p ∨ v ∈ P) ∧ (u ∈ P → S ⊆ P) := by
    by_cases hh : S ⊆ P
    · obtain ⟨u,hu,p,hp⟩ := peel ht hne
      exact ⟨u,hu,p,fun v hv e => Or.inl (hp v hv e),fun _ => hh⟩
    obtain ⟨u,hu,p,hp⟩ := peel ht (sdiff_nonempty.mpr hh)
    refine ⟨u,(mem_sdiff.mp hu).1,p,?_,fun h' => ((mem_sdiff.mp hu).2 h').elim⟩
    intro v hv e
    exact or_iff_not_imp_right.mpr fun hvp => hp v (mem_sdiff.mpr ⟨hv,hvp⟩) e
  let R := S.erase u
  have hr : R ⊂ S := erase_ssubset hu
  have rc : R.card + 1 = S.card := card_erase_add_one hu
  obtain ⟨f,fi,fd,fe,fp⟩ := ih R hr (by omega)
  let H := A ⊔ B
  let I := R ∩ P
  let F := I.biUnion fun v => H.neighborFinset (f v)
  let E := H.neighborFinset (f p)
  let C := ((((L u \ R.image f) \ hot A a) \ hot B t) \ E) \ F
  have ef : 1000000*E.card ≤ (Fintype.card W) := by
    unfold E H
    rw [card_neighborFinset_eq_degree]
    have ca := h.capA (f p)
    have cb := h.capB (f p)
    have := unionDegree A B (f p)
    nlinarith [Nat.zero_le (a*A.degree (f p))]
  have ff : 100*F.card ≤ (Fintype.card W) := by
    rcases pe with pt|pt
    · have hi : I.card ≤ 2*Q := (card_le_card inter_subset_right).trans pc
      have hh : F.card ≤ (2*Q)*(200*a+200*t) := by
        refine le_trans card_biUnion_le ?_
        refine le_trans (sum_le_card_nsmul _ _ (200*a+200*t) ?_) ?_
        · intro v hv
          rw [card_neighborFinset_eq_degree]
          exact (unionDegree A B _).trans (Nat.add_le_add (fd v (mem_inter.mp hv).1).1
            (fd v (mem_inter.mp hv).1).2.1)
        · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hi
      nlinarith only [hh,h.size,Nat.mul_le_mul_left Q pt.le,Nat.zero_le (Q*Q),
        Nat.zero_le (a*Q),Nat.zero_le Q,Nat.zero_le a]
    · simp [F,I,pt]
  have hc : (Fintype.card W) ≤ 50*C.card := by
    have ja := countHot h.massA
    have jb := countHot h.massB
    have hL : 16*(R.image f).card + (Fintype.card W) ≤ 16*(L u).card := by
      have hz := card_image_le (s := R) (f := f)
      by_cases hq : u ∈ P
      · have := card_le_card (small hq); have := ln u; omega
      rw [lp u hq,card_univ]
      omega
    have hd (s d : Finset W) : s.card ≤ (s \ d).card + d.card := card_le_card_sdiff_add_card
    let M := L u \ R.image f
    let K := M \ hot A a
    let J := K \ hot B t
    have z1 := hd (L u) (R.image f)
    have z2 := hd M (hot A a)
    have z3 := hd K (hot B t)
    have z4 := hd J E
    have z5 := hd (J \ E) F
    unfold C
    unfold J K M at *
    omega
  obtain ⟨x,hx,cx⟩ := chooseSite R w f (fun v hv => (fd v hv).1)
    (fun v hv => (fd v hv).2.1) h.capA h.capB (by omega) C hc
  simp only [C,mem_sdiff,hot,mem_filter,mem_univ,true_and,not_lt] at hx
  obtain ⟨⟨⟨⟨⟨xl,xr⟩,xa⟩,xb⟩,xe⟩,xf⟩ := hx
  have hx' : ∀ v ∈ R, f v ≠ x := fun v hv hvx => xr (mem_image.mpr ⟨v,hv,hvx⟩)
  have hxf (v : V) (hv : v ∈ R) (e : T.Adj u v) : ¬ H.Adj x (f v) := by
    rcases hp v (hr.1 hv) e with rfl | q
    · exact fun hh => xe ((H.mem_neighborFinset _ _).mpr hh.symm)
    exact fun hh => xf (mem_biUnion.mpr ⟨v,mem_inter.mpr ⟨hv,q⟩,(H.mem_neighborFinset _ _).mpr hh.symm⟩)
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
    · rw [gu]; exact ⟨xa,xb,xl⟩
    rw [gr v hv']; exact fd v hv'
  · intro v hv a ha he
    rcases casesS v hv with rfl | hv'
    · have ha' : a ∈ R := mem_erase.mpr ⟨he.ne.symm, ha⟩
      rw [gu, gr a ha']; exact hxf a ha' he
    rcases casesS a ha with rfl | ha'
    · rw [gr v hv', gu]; exact fun e => hxf v hv' he.symm e.symm

    rw [gr v hv',gr a ha']; exact fe v hv' a ha' he
  · rw [loadAdd S w f g hu gr,loadAdd S w f g hu gr,gu,← add_sum_erase S w hu]
    change 1000*phi D t _ _ ≤ (t+1)*((w u + ∑ v ∈ R,w v)*(w u + ∑ v ∈ R,w v))
    unfold phi at fp ⊢
    have ha := step (A:=A) x (load A w R f) (hw u)
    have hb := step (A:=B) x (load B w R f) (hw u)
    nlinarith only [fp,Nat.mul_le_mul_left (t+1) ha,hb,
      Nat.mul_le_mul_left (w u) cx,Nat.zero_le (t*w u*w u),Nat.zero_le (w u*w u)]
end TR

open Finset SimpleGraph LinearReserve743
open scoped Classical
namespace TR
variable {W V : Type} [Fintype W] {A B : SimpleGraph W}
  [DecidableRel A.Adj] [DecidableRel B.Adj] {a t D : ℕ}
variable [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] {Q : ℕ}

variable [DecidableRel (A ⊔ B).Adj]

set_option maxHeartbeats 1200000 in
theorem row (h : Layer A B a t Q D) (ht : T.IsAcyclic)
    (deg : ∀ u, T.degree u ≤ D)
    (P : Finset V) (L : V → Finset W) (pc : P.card ≤ 2*Q)
    (pe : t < 2*Q ∨ P = ∅) (ln : ∀ u, (Fintype.card W) ≤ 3*(L u).card)
    (lp : ∀ u, u ∉ P → L u = univ)
    (hs : Fintype.card V + t/2 ≤ (Fintype.card W)) :
    ∃ e : V ↪ W, Disjoint (T.map e) (A ⊔ B) ∧
      (∀ v, B.degree (e v) ≤ 200*t ∨ T.degree v ≤ 2) ∧ ∀ v, e v ∈ L v := by
  let H := A ⊔ B
  have big := h.room
  have cap (x : W) : 1000000 * H.degree x ≤ (Fintype.card W) := by
    unfold H
    nlinarith only [unionDegree A B x,h.capA x,h.capB x,Nat.zero_le (a*A.degree x)]
  by_cases small : 2*Fintype.card V ≤ (Fintype.card W)
  · obtain ⟨f,fi,fd,fe,_⟩ := core h ht P L pc pe ln lp (fun _ => 0)
      (by simp) univ (by rw [card_univ]; omega)
    let e : V ↪ W := ⟨f, fun _ _ => fi (mem_univ _) (mem_univ _)⟩
    refine ⟨e, SimpleGraph.disjoint_left.mpr ?_, fun v => Or.inl (fd v (mem_univ _)).2.1,
      fun v => (fd v (mem_univ _)).2.2⟩
    intro x y he
    obtain ⟨u,v,huv,rfl,rfl⟩ := (map_adj e T x y).mp he
    exact fe u (mem_univ _) v (mem_univ _) huv
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F, hf, _, htree⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top ht
  obtain ⟨Z',hz',low',indep'⟩ := reserve htree
  let Z := Z' \ P
  have hz : (Fintype.card W) ≤ 16*Z.card := by
    have := card_le_card_sdiff_add_card (s := Z') (t := P)
    unfold Z; omega
  have low : ∀ u ∈ Z, T.degree u ≤ 2 := fun u hu =>
    (degree_le_of_le hf).trans (low' _ (mem_sdiff.mp hu).1)
  have indep : ∀ u ∈ Z, ∀ v ∈ Z, ¬ T.Adj u v := fun u hu v hv e =>
    indep' u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 (hf e)
  let S := univ \ Z
  have sc : S.card + Z.card = Fintype.card V := by
    unfold S
    rw [card_univ_sdiff]
    have := card_le_univ Z
    omega
  have bp : 0 < Z.card := by omega
  have hw : ∀ v, weight T Z v ≤ D := by
    intro v
    refine le_trans ?_ (deg v)
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card fun u hu => (T.mem_neighborFinset _ _).mpr (mem_filter.mp hu).2.symm
  have hm := weightSum Z S low
  obtain ⟨f,fi,fd,fe,fp⟩ := core h ht P L pc pe ln lp _ hw S (by omega)
  let Y := univ \ S.image f
  let R : ↥Z → Finset W := fun u => denied T H S f u
  have hY : Fintype.card ↥Z + t/2 ≤ Y.card := by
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
          exact cap _
        _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hD
    have hy := card_le_card_sdiff_add_card (s := Y) (t := R u)
    rw [Fintype.card_coe] at hY ⊢
    omega
  have hc : (univ.filter fun y => Fintype.card ↥Z ≤
      2 * (univ.filter fun u => y ∈ R u).card).card ≤ t/2 := by
    have hh := bad (load A (weight T Z) S f) (load B (weight T Z) S f)
      bp (show 16*D ≤ Z.card by have := h.deg; omega)
      (fp.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hm)))
    refine le_trans (card_le_card ?_) hh
    intro y hy
    have hy' := (mem_filter.mp hy).2
    rw [Fintype.card_coe] at hy'
    refine mem_filter.mpr ⟨mem_univ _,hy'.trans (Nat.mul_le_mul_left 2
      ((deniedCol (H:=H) Z S f y).trans ?_))⟩
    unfold load
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    simp only [H,sup_adj]
    split_ifs <;> first | omega | tauto
  obtain ⟨g, gi, good⟩ := slackHall (t:=t/2) Y R hY hr hc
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
  refine ⟨e, SimpleGraph.disjoint_left.mpr ?_, ?_, ?_⟩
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
    change B.degree (f' v) ≤ _
    rw [gs v hv]
    exact (fd v (ins _ hv)).2.1

  · intro v
    by_cases hv : v ∈ Z
    · rw [lp v (mem_sdiff.mp hv).2]
      exact mem_univ _
    change f' v ∈ _
    rw [gs v hv]
    exact (fd v (ins _ hv)).2.2
end TR

open Finset SimpleGraph LinearReserve743
open scoped Classical
namespace TR
variable {W V : Type} [Fintype W] {A B : SimpleGraph W}
  [DecidableRel A.Adj] [DecidableRel B.Adj] {a t D : ℕ}
variable {X : Type} [Fintype X]

lemma forestEdges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.IsAcyclic) : G.edgeFinset.card ≤ Fintype.card V := by
  cases isEmpty_or_nonempty V with
  | inl e =>
    rw [← Nat.mul_le_mul_left_iff (show 0 < 2 by decide),← sum_degrees_eq_twice_card_edges]
    simp
  | inr e =>
    obtain ⟨F,hf,_,htree⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top ht
    exact (card_le_card (edgeFinset_mono hf)).trans (by have := htree.card_edgeFinset; omega)

structure Ticket [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (R : X → Finset V) (N t D : ℕ) : Prop where
  tree : T.IsAcyclic
  deg : ∀ v, T.degree v ≤ D
  slack : Fintype.card V + t/2 ≤ N
  few : ∀ x, (R x).card ≤ 2
  sep : ∀ x y v, v ∈ R x → v ∈ R y → x = y
  late : 2*(Fintype.card X) ≤ t → ∀ x, R x = ∅

set_option maxHeartbeats 1200000 in
lemma useRow [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {R : X → Finset V} (h : Layer A B a t (Fintype.card X) D) (ticket : Ticket T R (Fintype.card W) t D)
    (U J : X → Finset W) (hu : ∀ x, (Fintype.card W) ≤ 2*(U x).card)
    (hj : ∀ x, (J x).card ≤ 2 * min t (2*(Fintype.card X)))
    (bd : ∀ x, B.degree x ≤ D + 200*t) :
    ∃ e : V ↪ W, Disjoint (T.map e) (A ⊔ B) ∧
      (∀ x, (R x).image e ⊆ U x \ J x) ∧
      (B ⊔ T.map e).edgeFinset.card ≤ (Fintype.card W)*(t+1) ∧
      ∀ x, (B ⊔ T.map e).degree x ≤ D+200*(t+1) := by
  let P := univ.biUnion R
  let L := fun v => univ.filter fun y => ∀ x, v ∈ R x → y ∈ U x \ J x
  have pc : P.card ≤ 2*(Fintype.card X) := by
    refine le_trans card_biUnion_le ?_
    simpa only [card_univ,smul_eq_mul,mul_comm] using
      sum_le_card_nsmul univ (fun x => (R x).card) 2 (fun x _ => ticket.few x)
  have pe : t < 2*(Fintype.card X) ∨ P = ∅ := by
    by_cases ht : t < 2*(Fintype.card X)
    · exact Or.inl ht
    right
    ext v
    simp [P,ticket.late (by omega)]
  have lp : ∀ v, v ∉ P → L v = univ := by
    intro v hv
    exact filter_true_of_mem fun _ _ x hx => False.elim (hv (mem_biUnion.mpr ⟨x,mem_univ _,hx⟩))
  have ln : ∀ v, (Fintype.card W) ≤ 3*(L v).card := by
    intro v
    by_cases hv : v ∈ P
    · obtain ⟨x,_,hx⟩ := mem_biUnion.mp hv
      have sub : U x \ J x ⊆ L v := by
        intro y hy
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        intro z hz
        rwa [ticket.sep z x v hz hx]
      have := card_le_card sub
      have := card_le_card_sdiff_add_card (s := U x) (t := J x)
      have := hj x
      have := hu x
      have := h.room
      omega
    rw [lp v hv,card_univ]
    omega
  obtain ⟨e,he,hd,el⟩ := row h ticket.tree ticket.deg P L pc pe ln lp ticket.slack
  refine ⟨e,he,?_,?_,?_⟩
  · intro x y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (el v)).2 x hv
  · rw [edgeFinset_sup]
    apply le_trans (card_union_le _ _)
    rw [card_edgeFinset_map,mul_add,mul_one]
    apply Nat.add_le_add
    · have hh := h.massB
      rw [sum_degrees_eq_twice_card_edges,mul_assoc] at hh
      omega
    exact (forestEdges T ticket.tree).trans ((Nat.le_add_right _ _).trans ticket.slack)
  · intro x
    apply le_trans (unionDegree _ _ _)
    by_cases hx : ∃ u, e u = x
    · obtain ⟨u,rfl⟩ := hx
      have := imageDegree (T:=T) e u
      have := ticket.deg u
      have := bd (e u)
      have := hd u
      omega
    rw [outsideDegree e x hx]
    have := bd x
    omega

variable {I : ℕ → Type} [∀ i, Fintype (I i)]
variable (G : (i : ℕ) → SimpleGraph (I i)) (R : (i : ℕ) → X → Finset (I i))

def Copies (m : ℕ) (f : (i : ℕ) → I i → W) (B : SimpleGraph W) (J : X → Finset W) : Prop :=
  (∀ i < m, Function.Injective (f i)) ∧
  (∀ i < m, (G i).map (f i) ≤ B) ∧
  (∀ i < m, ∀ x, (R i x).image (f i) ⊆ J x) ∧
  (∀ i j, i < j → j < m → Disjoint ((G i).map (f i)) ((G j).map (f j))) ∧
  ∀ i j, i < j → j < m → ∀ x, Disjoint ((R i x).image (f i)) ((R j x).image (f j))

set_option maxHeartbeats 1200000 in
theorem batch [∀ i, DecidableRel (G i).Adj] (U : X → Finset W)
    (size : 1000000*((Fintype.card X)+1)*(a+2*(Fintype.card X)+1) ≤ (Fintype.card W))
    (mass : A.edgeFinset.card ≤ a*(Fintype.card W))
    (cap : ∀ x, 100000000*(a+1)*A.degree x ≤ (Fintype.card W))
    (hu : ∀ x, (Fintype.card W) ≤ 2*(U x).card)
    (m : ℕ) (budget : 100000000*(D+200*m) ≤ (Fintype.card W))
    (ht : ∀ i < m, Ticket (G i) (R i) (Fintype.card W) i D) :
    ∃ (B : SimpleGraph W) (J : X → Finset W) (f : (i : ℕ) → I i → W),
      Copies G R m f B J ∧ Disjoint B A ∧
      (∀ x, J x ⊆ U x ∧ (J x).card ≤ 2*min m (2*(Fintype.card X))) ∧
      B.edgeFinset.card ≤ (Fintype.card W)*m ∧ ∀ x, B.degree x ≤ D+200*m := by
  induction m with
  | zero =>
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp (show 0 < (Fintype.card W) by
      have : 0 < 1000000*((Fintype.card X)+1)*(a+2*(Fintype.card X)+1) := by positivity
      omega)
    refine ⟨⊥,fun _ => ∅,fun _ _ => w,by simp [Copies],by simp,by simp,by simp,?_⟩
    intro x
    rw [← card_neighborFinset_eq_degree]
    simp
  | succ m ih =>
    obtain ⟨B,J,f,⟨fi,fm,fr,fj,fx⟩,ba,ju,be,bd⟩ := ih (by omega)
      (fun i hi => ht i (by omega))
    have h : Layer A B a m (Fintype.card X) D := by
      refine ⟨size,?_,?_,cap,fun x => by have := bd x; omega,by omega⟩
      · rw [sum_degrees_eq_twice_card_edges,mul_assoc,mul_comm (Fintype.card W)]
        exact Nat.mul_le_mul_left _ mass
      rw [sum_degrees_eq_twice_card_edges,mul_assoc]
      exact Nat.mul_le_mul_left _ be
    have tk := ht m (by omega)
    obtain ⟨e,he,ex,em,ed⟩ := useRow h tk U J hu (fun x => (ju x).2) bd
    let g : (i : ℕ) → I i → W := Function.update f m e
    have gm : g m = e := Function.update_self _ _ _
    have gr : ∀ i < m, g i = f i := fun i hi => Function.update_of_ne hi.ne _ _
    let K := fun x => (R m x).image e
    refine ⟨B ⊔ (G m).map e,fun x => J x ∪ K x,g,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · rw [gm]; exact e.injective
      rw [gr _ lt]; exact fi _ lt
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | lt
      · rw [eq,gm]; exact le_sup_right
      rw [gr _ lt]; exact le_sup_of_le_left (fm _ lt)
    · intro i hi x
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | lt
      · rw [eq,gm]; exact subset_union_right
      rw [gr _ lt]; exact (fr _ lt _).trans subset_union_left
    · intro i j hij hj
      have hi : i < m := by omega
      rw [gr _ hi]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with eq | lt
      · rw [eq,gm]
        exact (he.mono_right (le_sup_of_le_right (fm i hi))).symm
      rw [gr _ lt]; exact fj i j hij lt
    · intro i j hij hj x
      have hi : i < m := by omega
      rw [gr _ hi]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with eq | lt
      · rw [eq,gm]
        exact Finset.disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (ex x h2)).2 (fr i hi x h1)
      rw [gr _ lt]; exact fx i j hij lt x
    · exact disjoint_sup_left.mpr ⟨ba,he.mono_right le_sup_left⟩
    · intro x
      refine ⟨union_subset (ju x).1 (fun _ hy => (mem_sdiff.mp (ex x hy)).1),?_⟩
      apply le_trans (card_union_le _ _)
      have := (ju x).2
      by_cases late : 2*(Fintype.card X) ≤ m
      · simp only [K,tk.late late,image_empty,card_empty]; omega
      have hk : (K x).card ≤ 2 := card_image_le.trans (tk.few x)
      omega
    · apply le_trans _ (le_trans em (by omega))
      exact le_of_eq (congrArg Finset.card (congrArg (@SimpleGraph.edgeFinset _ _)
        (Subsingleton.elim _ _)))
    · intro x
      apply le_trans _ (ed x)
      exact le_of_eq (congrArg (@SimpleGraph.degree _ _ _) (Subsingleton.elim _ _))
end TR

open Finset SimpleGraph LinearReserve743
open scoped Classical
namespace TR
variable {W V : Type} [Fintype W] {A B : SimpleGraph W}
  [DecidableRel A.Adj] [DecidableRel B.Adj] {a t D : ℕ}
variable {X : Type} [Fintype X]

abbrev Interior (E : Finset V) := {v : V // v ∉ E}
abbrev inner (T : SimpleGraph V) (E : Finset V) : SimpleGraph (Interior E) :=
  T.induce {v | v ∉ E}

noncomputable def requests [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] {E : Finset V}
    (r : E ↪ X) (x : X) : Finset (Interior E) :=
  univ.filter fun v => ∃ z : E, r z = x ∧ T.Adj z v

structure Marked [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (E : Finset V) (D : ℕ) : Prop where
  tree : T.IsTree
  deg : T.maxDegree ≤ D
  low : ∀ v ∈ E, T.degree v ≤ 2
  independent : ∀ u ∈ E, ∀ v ∈ E, ¬ T.Adj u v
  separated : ∀ u ∈ E, ∀ v ∈ E, ∀ z, T.Adj u z → T.Adj v z → u = v

variable [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] {E : Finset V}

set_option maxHeartbeats 1200000 in
lemma trim (h : Marked T E D) (r : E ↪ X) {N : ℕ}
    (s : Fintype.card V - E.card + t/2 ≤ N)
    (l : 2*(Fintype.card X) ≤ t → E = ∅) :
    Ticket (inner T E) (requests T r) N t D := by
  refine ⟨h.tree.isAcyclic.induce _,?_,?_,?_,?_,?_⟩
  · intro v
    apply le_trans _ ((T.degree_le_maxDegree v).trans h.deg)
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply card_le_card_of_injOn Subtype.val _ (Subtype.val_injective.injOn)
    intro u hu
    exact (T.mem_neighborFinset _ _).mpr (induce_adj.mp (((inner T E).mem_neighborFinset _ _).mp hu))
  · have he : Fintype.card (Interior E) = Fintype.card V - E.card := by
      unfold Interior
      simp [Fintype.card_subtype_compl]
    rw [he]; exact s
  · intro x
    by_cases hx : ∃ z, r z = x
    · obtain ⟨z,rfl⟩ := hx
      refine le_trans ?_ (h.low z z.2)
      rw [← card_neighborFinset_eq_degree]
      apply card_le_card_of_injOn Subtype.val _ (Subtype.val_injective.injOn)
      intro v hv
      obtain ⟨u,hu,eu⟩ := (mem_filter.mp hv).2
      obtain rfl := r.injective hu
      exact (T.mem_neighborFinset _ _).mpr eu
    have h0 : requests T r x = ∅ := by
      ext v
      simp only [requests,mem_filter,notMem_empty,iff_false]
      rintro ⟨_,z,hz,_⟩
      exact hx ⟨z,hz⟩
    rw [h0]; simp
  · intro x y v hx hy
    obtain ⟨u,rfl,eu⟩ := (mem_filter.mp hx).2
    obtain ⟨z,rfl,ez⟩ := (mem_filter.mp hy).2
    exact congrArg r (Subtype.ext (h.separated u u.2 z z.2 v eu ez))
  · intro hl x
    ext v
    simp only [requests,mem_filter,notMem_empty,iff_false]
    rintro ⟨_,z,_⟩
    exact (Finset.nonempty_iff_ne_empty.mp ⟨_,z.2⟩) (l hl)

omit [Fintype V] [Fintype X] [Fintype W] in
noncomputable def put (r : E ↪ X) (f : Interior E → W) (v : V) : W ⊕ X :=
  if h : v ∈ E then Sum.inr (r ⟨v,h⟩) else Sum.inl (f ⟨v,h⟩)

omit [Fintype V] [Fintype X] [Fintype W] in
lemma putInj (r : E ↪ X) (f : Interior E → W) (fi : Function.Injective f) :
    Function.Injective (put r f) := by
  intro u v h
  unfold put at h
  split at h <;> split at h
  · exact congrArg Subtype.val (r.injective (Sum.inr.inj h))
  · contradiction
  · contradiction
  exact congrArg Subtype.val (fi (Sum.inl.inj h))

def covers (B : SimpleGraph W) (J : X → Finset W) : W ⊕ X → W ⊕ X → Prop
  | .inl u,.inl v => B.Adj u v
  | .inl u,.inr x => u ∈ J x
  | .inr x,.inl u => u ∈ J x
  | .inr _,.inr _ => False

set_option maxHeartbeats 1200000 in
omit [Fintype W] [Fintype X] in
lemma coverEdge (h : Marked T E D) (r : E ↪ X) (f : Interior E → W)
    (fi : Function.Injective f) {u v : W ⊕ X} (e : (T.map (put r f)).Adj u v) :
    covers ((inner T E).map f) (fun x => (requests T r x).image f) u v := by
  obtain ⟨i,j,ij,rfl,rfl⟩ := (map_adj ⟨put r f,putInj r f fi⟩ T u v).mp e
  change covers _ _ (put r f i) (put r f j)
  unfold put
  split <;> rename_i hi <;> split <;> rename_i hj
  · exact (h.independent i hi j hj ij).elim
  · exact mem_image.mpr ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,⟨⟨i,hi⟩,rfl,ij⟩⟩,rfl⟩
  · exact mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,⟨⟨j,hj⟩,rfl,ij.symm⟩⟩,rfl⟩
  exact (map_adj ⟨f,fi⟩ (inner T E) _ _).mpr ⟨⟨i,hi⟩,⟨j,hj⟩,ij,rfl,rfl⟩

end TR

open Finset SimpleGraph LinearReserve743
open scoped Classical
namespace TR
variable {W V : Type} [Fintype W] {A B : SimpleGraph W}
  [DecidableRel A.Adj] [DecidableRel B.Adj] {a t D : ℕ}
variable {X : Type} [Fintype X]

set_option maxHeartbeats 1200000 in
theorem markedBatch (U : X → Finset W) (m : ℕ)
    {F : ℕ → Type} [∀ i, Fintype (F i)] (T : (i : ℕ) → SimpleGraph (F i))
    [∀ i, DecidableRel (T i).Adj] (E : (i : ℕ) → Finset (F i))
    (r : (i : ℕ) → E i ↪ X)
    (size : 1000000*((Fintype.card X)+1)*(a+2*(Fintype.card X)+1) ≤ (Fintype.card W))
    (mass : A.edgeFinset.card ≤ a*(Fintype.card W))
    (cap : ∀ x, 100000000*(a+1)*A.degree x ≤ (Fintype.card W))
    (hu : ∀ x, (Fintype.card W) ≤ 2*(U x).card)
    (budget : 100000000*(D+200*m) ≤ (Fintype.card W))
    (topord : ∀ i < m, Fintype.card (F i) ≤ (Fintype.card W)+(Fintype.card X))
    (desc : ∀ i, i+1 < m → Fintype.card (F (i+1)) < Fintype.card (F i))
    (ht : ∀ i < m, Marked (T i) (E i) D)
    (early : ∀ i < m, i < 2*(Fintype.card X) → Fintype.card (F i) - (E i).card + i/2 ≤ (Fintype.card W))
    (late : ∀ i < m, 2*(Fintype.card X) ≤ i → E i = ∅) :
    ∃ (B : SimpleGraph W) (J : X → Finset W) (g : (i : ℕ) → F i → W ⊕ X),
      Disjoint B A ∧ (∀ x, B.degree x ≤ D + 200*m) ∧
      (∀ x, J x ⊆ U x ∧ (J x).card ≤ 4*(Fintype.card X)) ∧
      (∀ i < m, Function.Injective (g i)) ∧
      (∀ i < m, ∀ v : E i, g i v = Sum.inr (r i v)) ∧
      (∀ i < m, ∀ v, v ∉ E i → ∃ w, g i v = Sum.inl w) ∧
      (∀ i < m, ∀ u v, ((T i).map (g i)).Adj u v → covers B J u v) ∧
      ∀ i j, i < j → j < m → Disjoint ((T i).map (g i)) ((T j).map (g j)) := by
  have kt : ∀ i < m, Fintype.card (F i) + i ≤ (Fintype.card W)+(Fintype.card X) := by
    intro i
    induction i with
    | zero => exact topord 0
    | succ i ih => intro h; have := desc i h; have := ih (by omega); omega
  let G := fun i => inner (T i) (E i)
  let R := fun i => requests (T i) (r i)
  have valid : ∀ i < m, Ticket (G i) (R i) (Fintype.card W) i D := by
    intro i hi
    refine trim (ht i hi) (r i) ?_ (late i hi)
    by_cases h : i < 2*(Fintype.card X)
    · exact early i hi h
    have := kt i hi
    omega
  obtain ⟨B,J,f,⟨fi,fm,fr,fj,fx⟩,ba,ju,_,bd⟩ :=
    TR.batch G R U size mass cap hu m budget valid
  let g := fun i => put (r i) (f i)
  have ec (i : ℕ) (hi : i < m) {u v} (e : ((T i).map (g i)).Adj u v) :
      covers ((G i).map (f i)) (fun x => (R i x).image (f i)) u v :=
    coverEdge (ht i hi) (r i) (f i) (fi i hi) e
  refine ⟨B,J,g,ba,bd,fun x => ⟨(ju x).1,by have := (ju x).2; omega⟩,
    fun i hi => putInj _ _ (fi i hi),?_,?_,?_,?_⟩
  · intro i _ v; simp [g,put,v.2]
  · intro i _ v hv; exact ⟨f i ⟨v,hv⟩,dif_neg hv⟩
  · intro i hi u v e
    have h := ec i hi e
    cases u <;> cases v
    · exact fm i hi h
    · exact fr i hi _ h
    · exact fr i hi _ h
    exact h
  · intro i j hij hj
    apply SimpleGraph.disjoint_left.mpr
    intro u v e e'
    have h := ec i (lt_trans hij hj) e
    have h' := ec j hj e'
    cases u <;> cases v
    · exact SimpleGraph.disjoint_left.mp (fj i j hij hj) _ _ h h'
    · exact Finset.disjoint_left.mp (fx i j hij hj _) h h'
    · exact Finset.disjoint_left.mp (fx i j hij hj _) h h'
    exact h
end TR

open Finset SimpleGraph
open scoped Classical
namespace TR
variable {V : Type} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
def near (T : SimpleGraph V) (x y : V) :=
  x=y ∨ T.Adj x y ∨ ∃ z, T.Adj x z ∧ T.Adj y z
def apart (T : SimpleGraph V) (E : Finset V) :=
  ∀ u ∈ E, ∀ v ∈ E, u ≠ v → ¬near T u v

set_option maxHeartbeats 1200000 in
omit [Fintype V] [DecidableRel T.Adj] in
lemma greedy (S : Finset V) (q b : ℕ) (large : (q-1)*b < S.card)
    (cap : ∀ x ∈ S, (S.filter (near T x)).card ≤ b) :
    ∃ E ⊆ S, E.card = q ∧ apart T E := by
  induction q generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [apart]⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt large)
    by_cases kh : k = 0
    · subst k; exact ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp [apart]⟩
    let R := S \ S.filter (near T x)
    have hr : R ⊆ S := sdiff_subset
    have hc : (k-1)*b < R.card := by
      have a := card_le_card_sdiff_add_card (s := S) (t := S.filter (near T x))
      have := cap x hx
      unfold R
      rw [Nat.sub_mul,one_mul]
      simp only [Nat.add_sub_cancel] at large
      have := Nat.mul_le_mul_right b (show 1 ≤ k by omega)
      omega
    obtain ⟨E,hs,he,ha⟩ := ih R hc (fun v hv =>
      (card_le_card (filter_subset_filter _ hr)).trans (cap v (hr hv)))
    have sep (v) (hv : v ∈ E) : ¬ near T x v :=
      fun hn => (mem_sdiff.mp (hs hv)).2 (mem_filter.mpr ⟨hr (hs hv),hn⟩)
    have xn : x ∉ E := fun h => sep x h (Or.inl rfl)
    refine ⟨insert x E,insert_subset hx (hs.trans hr),by rw [card_insert_of_notMem xn,he],?_⟩
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl|h
    · exact sep _ ((mem_insert.mp hv).resolve_left ne.symm)
    rcases mem_insert.mp hv with rfl|hv
    · rintro (eq|a|⟨z,e,f⟩)
      · exact ne eq
      · exact sep _ h (.inr (.inl a.symm))
      · exact sep _ h (.inr (.inr ⟨z,f,e⟩))
    exact ha u h v hv ne

set_option maxHeartbeats 1200000 in
lemma ballBound (u : V) (S : Finset V) (b : ℕ) (bd : ∀ v, T.degree v ≤ b) :
    (S.filter (near T u)).card ≤ 1 + T.degree u * b := by
  let C := fun z => insert z ((T.neighborFinset z).erase u)
  have cap : ∀ z ∈ T.neighborFinset u, (C z).card ≤ b := by
    intro z hz
    have ez := ((T.mem_neighborFinset _ _).mp hz).symm
    have h := card_erase_add_one ((T.mem_neighborFinset _ _).mpr ez)
    rw [card_neighborFinset_eq_degree] at h
    exact (card_insert_le _ _).trans (h.le.trans (bd z))
  refine le_trans (card_le_card (t := insert u ((T.neighborFinset u).biUnion C)) ?_) ?_
  · intro y hy
    rcases (mem_filter.mp hy).2 with eq|a|⟨z,uz,yz⟩
    · exact mem_insert.mpr (Or.inl eq.symm)
    · exact mem_insert.mpr (.inr (mem_biUnion.mpr
        ⟨y,(T.mem_neighborFinset _ _).mpr a,mem_insert_self _ _⟩))
    by_cases he : y=u
    · exact mem_insert.mpr (.inl he)
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨z,(T.mem_neighborFinset _ _).mpr uz,
      mem_insert.mpr (.inr (mem_erase.mpr ⟨he,(T.mem_neighborFinset _ _).mpr yz.symm⟩))⟩))
  have h := card_biUnion_le (s := T.neighborFinset u) (t := C)
  have hh := sum_le_card_nsmul _ _ b cap
  rw [card_neighborFinset_eq_degree,smul_eq_mul] at hh
  exact (card_insert_le _ _).trans (by omega)

lemma degreeLeaves (h : T.IsTree) [Nontrivial V] (v : V) :
    T.degree v ≤ (univ.filter fun u => T.degree u = 1).card := by
  let L := univ.filter fun u => T.degree u = 1
  have aux : ∑ u, (2 + if u=v then T.degree v else 0) ≤
      ∑ u, (T.degree u + (if T.degree u = 1 then 1 else 0) + if u=v then 2 else 0) := by
    apply sum_le_sum
    intro u _
    have hp := (T.degree_pos_iff_exists_adj u).mpr (h.connected.preconnected.exists_adj_of_nontrivial u)
    split_ifs <;> subst_vars <;> omega
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
    smul_eq_mul,sum_degrees_eq_twice_card_edges,← card_filter] at aux
  have := h.card_edgeFinset
  omega

lemma onlyNeighbor {u x y : V} (hu : T.degree u = 1) (a : T.Adj u x) (b : T.Adj u y) : x=y :=
  card_le_one.mp (show (T.neighborFinset u).card ≤ 1 by rw [card_neighborFinset_eq_degree,hu])
    x ((T.mem_neighborFinset _ _).mpr a) y ((T.mem_neighborFinset _ _).mpr b)

lemma noPair (h : T.IsTree) (big : 2 < Fintype.card V) {u v : V}
    (hu : T.degree u = 1) (hv : T.degree v = 1) (a : T.Adj u v) : False := by
  have all : ∀ x : V, x=u ∨ x=v := by
    intro x
    have r := h.connected.preconnected u x
    rw [reachable_eq_reflTransGen] at r
    induction r with
    | refl => exact Or.inl rfl
    | tail _ e ih =>
      rcases ih with rfl|rfl
      · exact Or.inr (onlyNeighbor hu e a)
      exact Or.inl (onlyNeighbor hv e a.symm)
  have h1 : (univ : Finset V) ⊆ {u,v} := fun x _ => by simpa using all x
  have := card_le_card h1
  rw [card_univ] at this
  have := card_insert_le u ({v} : Finset V)
  rw [card_singleton] at this
  omega

set_option maxHeartbeats 1200000 in
theorem dichotomy (h : T.IsTree) {q : ℕ} (hq : 2 ≤ q)
    (big : 3*(q-1)*(1+2*((q-1)*(q-1))) < Fintype.card V) :
    (∃ E : Finset V, E.card = q ∧ (∀ u ∈ E, T.degree u ≤ 2) ∧ apart T E) ∨
    ∃ p : V, ∃ E : Finset V, E.card = q ∧ ∀ u ∈ E, T.degree u = 1 ∧ T.Adj u p := by
  have big' : 2 < Fintype.card V := by
    have := Nat.le_mul_of_pos_right (3*(q-1)) (show 0 < 1+2*((q-1)*(q-1)) by omega)
    omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let L := univ.filter fun u => T.degree u = 1
  let b := (q-1)*(q-1)
  by_cases star : ∃ p : V, q ≤ (L.filter fun u => T.Adj u p).card
  · obtain ⟨p,hp⟩ := star
    obtain ⟨E,es,ec⟩ := exists_subset_card_eq hp
    exact Or.inr ⟨p,E,ec,fun u hu =>
      ⟨(mem_filter.mp (mem_filter.mp (es hu)).1).2,(mem_filter.mp (es hu)).2⟩⟩
  left
  by_cases many : b < L.card
  · have cap (x : V) (hx : x ∈ L) : (L.filter (near T x)).card ≤ q-1 := by
      obtain ⟨p,hp⟩ := h.connected.preconnected.exists_adj_of_nontrivial x
      have low := (mem_filter.mp hx).2
      have sm : (L.filter fun u => T.Adj u p).card < q :=
        Nat.lt_of_not_le fun hh => star ⟨p,hh⟩
      refine le_trans (card_le_card (t := L.filter fun u => T.Adj u p) ?_) (by omega)
      intro y hy
      obtain ⟨yl,yn⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨yl,?_⟩
      rcases yn with rfl|a|⟨z,xz,yz⟩
      · exact hp
      · exact (noPair h big' low (mem_filter.mp yl).2 a).elim
      rw [← onlyNeighbor low xz hp]
      exact yz
    obtain ⟨E,es,ec,ea⟩ := greedy L q (q-1) many cap
    exact ⟨E,ec,fun _ hv => by have := (mem_filter.mp (es hv)).2; omega,ea⟩
  let S := univ.filter fun u => T.degree u ≤ 2
  have hs : Fintype.card V ≤ 3*S.card := by
    let R := univ.filter fun u => ¬ T.degree u ≤ 2
    have hh : S.card+R.card = Fintype.card V := by
      simpa only [card_univ] using card_filter_add_card_filter_not
        (s := univ) (fun u => T.degree u ≤ 2)
    have hr : 3*R.card ≤ 2*Fintype.card V := by
      calc
        _ = ∑ _u ∈ R, (3 : ℕ) := by rw [sum_const,smul_eq_mul,mul_comm]
        _ ≤ ∑ u ∈ R, T.degree u := sum_le_sum fun _ hu =>
          Nat.lt_of_not_le (mem_filter.mp hu).2
        _ ≤ ∑ u, T.degree u := sum_le_sum_of_subset (subset_univ _)
        _ ≤ _ := by rw [sum_degrees_eq_twice_card_edges]; have := h.card_edgeFinset; omega
    omega
  have bd : ∀ u, T.degree u ≤ b := fun u => (degreeLeaves h u).trans (le_of_not_gt many)
  have lg : (q-1)*(1+2*b) < S.card := by unfold b; rw [mul_assoc] at big; omega
  obtain ⟨E,es,ec,ea⟩ := greedy (T:=T) S q (1+2*b) lg (fun x hx =>
    (ballBound x S b bd).trans (Nat.add_le_add_left (Nat.mul_le_mul_right b
      (mem_filter.mp hx).2) _))
  exact ⟨E,ec,fun _ hv => (mem_filter.mp (es hv)).2,ea⟩
end TR

open SimpleGraph Finset
open scoped Classical
namespace TR
variable {Y : Type} [Fintype Y] {m : ℕ}

set_option maxHeartbeats 1200000 in
theorem transfer (k : ℕ → ℕ) (T : (d : ℕ) → SimpleGraph (Fin d))
    (g : (i : ℕ) → Fin (k i) → Y)
    (gi : ∀ i < m, Function.Injective (g i))
    (gd : ∀ i j, i < j → j < m → Disjoint ((T (k i)).map (g i)) ((T (k j)).map (g j))) :
    Erdos743.IsPacking (Fintype.card Y) (k '' Set.Iio m) T := by
  let S := k '' Set.Iio m
  have ex (d : S) : ∃ i < m, k i = d.val := d.property
  choose r hr he using ex
  have one (d : S) : ∃ f : Fin d.val → Y, Function.Injective f ∧
      (T d.val).map f = (T (k (r d))).map (g (r d)) := by
    rw [← he d]
    exact ⟨g (r d),gi _ (hr d),rfl⟩
  choose f hf eq using one
  let e := (Fintype.equivFin Y).toEmbedding
  refine ⟨fun d => e ∘ f d,fun d => e.injective.comp (hf d),?_⟩
  intro i j hij
  apply disjoint_edgeSet.mpr
  rw [← SimpleGraph.map_map,← SimpleGraph.map_map,eq i,eq j]
  have h : Disjoint ((T (k (r i))).map (g (r i))) ((T (k (r j))).map (g (r j))) := by
    rcases lt_trichotomy (r i) (r j) with lt|same|gt
    · exact gd _ _ lt (hr j)
    · have h := he i
      rw [same,he j] at h
      exact (hij.ne h.symm).elim
    exact (gd _ _ gt (hr i)).symm
  apply SimpleGraph.disjoint_left.mpr
  intro u v hu hv
  obtain ⟨x,y,hxy,rfl,rfl⟩ := (map_adj e _ _ _).mp hu
  obtain ⟨x',y',h',hx,hy⟩ := (map_adj e _ _ _).mp hv
  obtain rfl := e.injective hx
  obtain rfl := e.injective hy
  exact SimpleGraph.disjoint_left.mp h _ _ hxy h'
end TR

open SimpleGraph Finset
open scoped Classical
namespace TR
variable {W X V : Type} [Fintype X]

/-- The anchors are selected from the actual surviving masks. -/
theorem anchors (M U L : X → Finset W) (Y : Finset W) (r : ℕ)
    (allOn : ∀ x, Y ⊆ M x)
    (free : ∀ x, M x \ L x ⊆ U x)
    (budget : r + ∑ x, (L x).card ≤ Y.card) :
    ∃ z : Fin r ↪ W, ∀ i x, z i ∈ M x ∧ z i ∈ U x ∧ z i ∉ L x := by
  let B := univ.biUnion L
  have h : r ≤ (Y \ B).card := by
    have : B.card ≤ ∑ x, (L x).card := card_biUnion_le
    have := card_le_card_sdiff_add_card (s:=Y) (t:=B)
    omega
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq h
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = r by simpa using hc)).symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _),?_⟩
  intro i x
  change (e i).val ∈ M x ∧ (e i).val ∈ U x ∧ (e i).val ∉ L x
  obtain ⟨a,b⟩ := mem_sdiff.mp (hs (e i).2)
  have c : (e i).val ∉ L x := fun hh => b (mem_biUnion.mpr ⟨x,mem_univ _,hh⟩)
  exact ⟨allOn x a,free x (mem_sdiff.mpr ⟨allOn x a,c⟩),c⟩

/-- Accounting after spending a common anchor. A debt is discharged exactly
when the consumed edge was outside the mask. -/
lemma payment (U M C : Finset W) (hm : M ⊆ U) (hc : C ⊆ U) :
    ((U \ C) \ (M \ C)) = (U \ M) \ C ∧
    ((U \ C) \ (M \ C)).card + (C \ M).card = (U \ M).card ∧
    (M \ C).card + (C ∩ M).card = M.card ∧ M \ C ⊆ U \ C := by
  have he : ((U \ C) \ (M \ C)) = (U \ M) \ C := by ext; simp; tauto
  refine ⟨he,?_,?_,sdiff_subset_sdiff hm (Subset.refl _)⟩
  · rw [he]
    have eq : (U \ M) \ C = (U \ M) \ (C \ M) := by ext; simp; tauto
    rw [eq]
    exact card_sdiff_add_card_eq_card (sdiff_subset_sdiff hc (Subset.refl _))
  rw [inter_comm, card_sdiff_add_card_inter]

/- One preassigned parent is omitted from the random or greedy loads.
Its full contribution to a column is paid just once. -/
set_option maxHeartbeats 1200000 in
theorem oneParent [Fintype W] (L M loss : W → ℕ) {D t b : ℕ}
    (bp : 0 < b) (hd : 16*D ≤ b) (cap : ∀ y, loss y ≤ L y + M y + D)
    (h : 1000 * phi D t L M ≤ (t+1)*((2*b)*(2*b))) :
    (univ.filter fun y => b ≤ 2*loss y).card ≤ t/2 := by
  let I := univ.filter fun y => b ≤ 8*L y
  let J := univ.filter fun y => b ≤ 8*M y
  have hi : I.card*(b*b) ≤ 128*pairs D L := badCount L hd
  have hj : J.card*(b*b) ≤ 128*pairs D M := badCount M hd
  have h1 : (t+1)*I.card + 2*J.card < t+1 := by
    suffices aux : ((t+1)*I.card + 2*J.card)*(b*b) < (t+1)*(b*b) from Nat.lt_of_mul_lt_mul_right aux
    unfold phi at h
    nlinarith only [Nat.mul_le_mul_left (t+1) hi,hj,h,Nat.mul_pos bp bp,Nat.zero_le (t*b*b)]
  have h2 : I.card = 0 := by nlinarith
  refine le_trans (card_le_card (t := I ∪ J) ?_) ((card_union_le _ _).trans (by omega))
  intro y hy
  simp only [I,J,mem_union,mem_filter,mem_univ,true_and]
  have := (mem_filter.mp hy).2
  have := cap y
  omega

/-- A set separated by distance at least three injects into any dominating set. -/
lemma dominant (T : SimpleGraph V) (S E : Finset V) (h : apart T E)
    (hd : ∀ v ∈ E, ∃ x ∈ S, x = v ∨ T.Adj v x) : E.card ≤ S.card := by
  have H : ∀ v : E, ∃ x : S, x.val = v.val ∨ T.Adj v x := by
    intro v
    obtain ⟨x,hx,he⟩ := hd v v.2
    exact ⟨⟨x,hx⟩,he⟩
  choose f hf using H
  have inj : Function.Injective f := by
    intro u v eq
    by_contra ne
    apply h u u.2 v v.2 (fun e => ne (Subtype.ext e))
    have b := hf u
    rw [eq] at b
    rcases b with b|b <;> rcases hf v with c|c
    · exact .inl (b.symm.trans c)
    · exact .inr (.inl (b ▸ c.symm))
    · exact .inr (.inl (c ▸ b))
    exact .inr (.inr ⟨_,b,c⟩)
  simpa using Fintype.card_le_of_injective f inj
end TR
