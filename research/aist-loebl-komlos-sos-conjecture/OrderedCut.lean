import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max

/-!
# Cut obstructions to ordered exchanges and a block escape bound

@rafajero and OpenAI Codex, 2026. A conditional tool for tree embeddings.
Restates the graph form of the certificate in OrderedExchange (4daa5e66). The motivating
examples come from the two-side constructions of the Erdos 580 project.
-/

namespace OrderedCut
open Finset

section Cut

variable {V : Type*} [LinearOrder V] {S R : Finset V} {A : V → Finset V}
  {E G : V → V → Prop} {k : ℕ}

/-- S consists of the original sites, R of the movable ones. Frozen sites
are excluded from every menu. E is the mandatory graph, G the host. -/
structure Frame (S R : Finset V) (A : V → Finset V)
    (E G : V → V → Prop) (k : ℕ) : Prop where
  part : R ⊆ S
  symE : ∀ i j, E i j → E j i
  symG : ∀ x y, G x y → G y x
  irr : ∀ i, ¬ E i i
  down : ∀ i ∈ R, ∀ x ∈ A i, x ∈ R → x < i
  keep : ∀ i ∈ R, ∀ j ∈ R, i < j → ∀ y, y = j ∨ y ∈ A j → i ≠ y →
    i = y ∨ (E i j → G i y)
  spare : ∀ i ∈ R, ∀ f : V → V, (∀ j ∈ R, i < j → f j = j ∨ f j ∈ A j) →
    ∃ T ⊆ A i, k ≤ T.card ∧ ∀ x ∈ T, ∀ j ∈ R, i < j →
      x = f j ∨ (E i j → G x (f j))
  room : ∀ i ∈ R, ∀ x ∈ A i, x ∈ S → x ∈ R
  fixed : ∀ i ∈ R, ∀ x ∈ A i, ∀ j ∈ S, j ∉ R → E i j → G x j

/-- A necessary test obtained by setting the entire later suffix to its
original images. Equality is counted as compatible for this test only. -/
theorem old_choices (q : Frame S R A E G k) (i : V) (hi : i ∈ R) :
    ∃ T ⊆ A i, k ≤ T.card ∧
      ∀ x ∈ T, ∀ j ∈ S, E i j → x = j ∨ G x j := by
  obtain ⟨T, ta, tk, tc⟩ := q.spare i hi id (fun _ _ _ => Or.inl rfl)
  refine ⟨T, ta, tk, ?_⟩
  intro x hx j hj edge
  by_cases jr : j ∈ R
  · have ne : i ≠ j := by
      rintro rfl
      exact q.irr i edge
    rcases lt_or_gt_of_ne ne with ij | ji
    · rcases tc x hx j jr ij with e | c
      · exact Or.inl e
      · exact Or.inr (c edge)
    · by_cases e : x = j
      · exact Or.inl e
      · have t := q.keep j jr i hi ji x (Or.inr (ta hx)) (Ne.symm e)
        exact Or.inr (q.symG j x ((t.resolve_left (Ne.symm e)) (q.symE i j edge)))
  · exact Or.inr (q.fixed i hi x (ta hx) j hj jr edge)

/-- Every internally closed set of original positions is entirely frozen.
This applies to every possible order and every choice of menus. -/
theorem frozen (q : Frame S R A E G k) (B : Finset V) (bs : B ⊆ S)
    (blocked : ∀ i ∈ B, ∀ T : Finset V,
      (∀ x ∈ T, x ∉ B ∧ ∀ j ∈ S, E i j → x = j ∨ G x j) → T.card < k) :
    ∀ i ∈ B, i ∉ R := by
  intro i ib ir
  have non : (B ∩ R).Nonempty := ⟨i, mem_inter.mpr ⟨ib, ir⟩⟩
  let u := (B ∩ R).min' non
  have hu : u ∈ B ∩ R := min'_mem _ non
  obtain ⟨ub, ur⟩ := mem_inter.mp hu
  obtain ⟨T, ta, tk, tc⟩ := old_choices q u ur
  apply (not_lt_of_ge tk) (blocked u ub T ?_)
  intro x xt
  refine ⟨?_, tc x xt⟩
  intro xb
  have xr := q.room u ur x (ta xt) (bs xb)
  have le : u ≤ x := min'_le _ _ (mem_inter.mpr ⟨xb, xr⟩)
  exact (not_lt_of_ge le) (q.down u ur x (ta xt) xr)

variable {L : Type*} {tag : V → Option L} {Z : Finset V}

/-- None marks the separator. Every separator site is occupied, and each
of its original roles has mandatory neighbors on two different sides. -/
structure Saturated (S Z : Finset V) (E G : V → V → Prop)
    (tag : V → Option L) : Prop where
  occupied : Z ⊆ S
  gate : ∀ x, tag x = none ↔ x ∈ Z
  separate : ∀ x y, G x y → x ∉ Z → y ∉ Z → tag x = tag y
  bridge : ∀ i ∈ Z, ∃ a ∈ S, ∃ b ∈ S, E i a ∧ E i b ∧
    a ∉ Z ∧ b ∉ Z ∧ tag a ≠ tag b

omit [LinearOrder V] in
theorem same_side (cut : Saturated S Z E G tag) {x y : V}
    (h : x = y ∨ G x y) (xn : x ∉ Z) (yn : y ∉ Z) : tag x = tag y := by
  rcases h with rfl | edge
  · rfl
  · exact cut.separate _ _ edge xn yn

theorem gates_frozen (q : Frame S R A E G k) (pos : 0 < k)
    (cut : Saturated S Z E G tag) : ∀ i ∈ Z, i ∉ R := by
  apply frozen q Z cut.occupied
  intro i iz T good
  by_contra! ge
  obtain ⟨x, xt⟩ := card_pos.mp (pos.trans_le ge)
  obtain ⟨out, edges⟩ := good x xt
  obtain ⟨a, sa, b, sb, ea, eb, oa, ob, diff⟩ := cut.bridge i iz
  exact diff ((same_side cut (edges a sa ea) out oa).symm.trans
    (same_side cut (edges b sb eb) out ob))

/-- Every non-gate role with a non-gate neighbor stays on its side.
Only the original and final embeddings and the ordered certificate are
needed. No bound on the number of changed sites is used. -/
theorem side_invariant (q : Frame S R A E G k) (pos : 0 < k)
    (cut : Saturated S Z E G tag) (f : V → V)
    (allowed : ∀ i ∈ S, f i = i ∨ (i ∈ R ∧ f i ∈ A i))
    (old : ∀ i ∈ S, ∀ j ∈ S, E i j → G i j)
    (new : ∀ i ∈ S, ∀ j ∈ S, E i j → G (f i) (f j))
    (i : V) (si : i ∈ S) (oi : i ∉ Z)
    (neighbor : ∃ j ∈ S, j ∉ Z ∧ E i j) : tag (f i) = tag i := by
  have out : ∀ j ∈ S, j ∉ Z → f j ∉ Z := by
    intro j sj oj
    rcases allowed j sj with fix | ⟨jr, change⟩
    · rwa [fix]
    · exact fun h => gates_frozen q pos cut _ h (q.room j jr _ change (cut.occupied h))
  have upper : ∀ a ∈ S, ∀ b ∈ S, a ∉ Z → b ∉ Z → a < b → E a b →
      tag (f b) = tag a := by
    intro a sa b sb oa ob ab e
    apply same_side cut _ (out b sb ob) oa
    rcases allowed b sb with fix | ⟨br, change⟩
    · rw [fix]
      exact Or.inr (q.symG _ _ (old a sa b sb e))
    · by_cases ar : a ∈ R
      · by_cases eq : a = f b
        · exact Or.inl eq.symm
        · have c := q.keep a ar b br ab _ (Or.inr change) eq
          exact Or.inr (q.symG _ _ ((c.resolve_left eq) e))
      · exact Or.inr (q.fixed b br _ change a sa ar (q.symE _ _ e))
  obtain ⟨j, sj, oj, edge⟩ := neighbor
  have ne : i ≠ j := by
    rintro rfl
    exact q.irr i edge
  rcases lt_or_gt_of_ne ne with ij | ji
  · exact (cut.separate _ _ (new i si j sj edge) (out i si oi) (out j sj oj)).trans
      (upper i si j sj oi oj ij edge)
  · exact (upper j sj i si oj oi ji (q.symE _ _ edge)).trans
      (cut.separate i j (old i si j sj edge) oi oj).symm

end Cut

section Blocks
variable {I V : Type*}

/-- Each slot in W misses at most t gates. A gate occurs in the boundary
of at most b blocks. A large enough total budget guarantees one block
with d i + h slots compatible with its whole boundary. -/
theorem block_escape (M : Finset I) (W Z : Finset V) (J : I → Finset V)
    (d : I → ℕ) (G : V → V → Prop) (b t h : ℕ)
    (boundary : ∀ i ∈ M, J i ⊆ Z)
    (load : ∀ z ∈ Z, ∃ Q : Finset I, Q.card ≤ b ∧ ∀ i ∈ M, z ∈ J i → i ∈ Q)
    (miss : ∀ x ∈ W, ∃ D ⊆ Z, D.card ≤ t ∧ ∀ z ∈ Z, z ∉ D → G x z)
    (budget : b*t*W.card + (∑ i ∈ M, d i) + M.card*h < M.card*W.card + M.card) :
    ∃ i ∈ M, ∃ Y ⊆ W, d i + h ≤ Y.card ∧ ∀ x ∈ Y, ∀ z ∈ J i, G x z := by
  classical
  let ok := fun (i : I) (x : V) => ∀ z ∈ J i, G x z
  let users := fun z => M.filter (fun i => z ∈ J i)
  have limit : ∀ z ∈ Z, (users z).card ≤ b := by
    intro z hz
    obtain ⟨Q, qs, qc⟩ := load z hz
    apply le_trans _ qs
    apply card_le_card
    intro i hi
    obtain ⟨im, ji⟩ := mem_filter.mp hi
    exact qc i im ji
  have per : ∀ x ∈ W, (M.filter (fun i => ¬ ok i x)).card ≤ b*t := by
    intro x hx
    obtain ⟨D, dz, ds, dc⟩ := miss x hx
    have sub : M.filter (fun i => ¬ ok i x) ⊆ D.biUnion users := by
      intro i hi
      obtain ⟨im, no⟩ := mem_filter.mp hi
      by_contra notin
      apply no
      intro z zj
      apply dc z (boundary i im zj)
      exact fun zd => notin (mem_biUnion.mpr ⟨z, zd, mem_filter.mpr ⟨im, zj⟩⟩)
    calc
      _ ≤ (D.biUnion users).card := card_le_card sub
      _ ≤ ∑ z ∈ D, (users z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ D, b := sum_le_sum (fun z zd => limit z (dz zd))
      _ = D.card*b := by simp
      _ ≤ b*t := by rw [Nat.mul_comm b]; exact Nat.mul_le_mul_right b ds
  have left : (∑ i ∈ M, (W.filter (fun x => ¬ ok i x)).card) ≤ b*t*W.card := by
    calc
      _ = ∑ i ∈ M, ∑ x ∈ W, if ¬ ok i x then 1 else 0 := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter]
        simp
      _ = ∑ x ∈ W, ∑ i ∈ M, if ¬ ok i x then 1 else 0 := sum_comm
      _ ≤ ∑ _x ∈ W, b*t := by
        apply sum_le_sum
        intro x hx
        rw [← sum_filter]
        simpa using per x hx
      _ = b*t*W.card := by simp [Nat.mul_comm]
  by_contra fail
  have right : ∀ i ∈ M, W.card + 1 ≤
      (W.filter (fun x => ¬ ok i x)).card + d i + h := by
    intro i hi
    have small : (W.filter (ok i)).card < d i + h := by
      by_contra! ge
      apply fail
      exact ⟨i, hi, _, filter_subset _ _, ge, fun _ hx => (mem_filter.mp hx).2⟩
    have split := card_filter_add_card_filter_not (s := W) (ok i)
    omega
  have tot := sum_le_sum right
  simp [sum_add_distrib, Nat.mul_add] at tot
  omega

end Blocks

section Replant
variable {V : Type*} [LinearOrder V] {G E : V → V → Prop}

/-- After ordering parents first, at most one earlier site imposes an
edge. All slots of Y already respect the external boundary. -/
theorem plant_forest (S Y : Finset V) (h : ℕ) (bad : V → Finset V)
    (loss : ∀ x ∈ Y, (bad x).card ≤ h ∧ ∀ y ∈ Y, y ≠ x → y ∉ bad x → G x y)
    (parent : ∀ j ∈ S, ∃ p, ∀ i ∈ S, i < j → E i j → i = p)
    (size : S.card + h ≤ Y.card) :
    ∃ f : V → V, Set.InjOn f S ∧ (∀ i ∈ S, f i ∈ Y) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → E i j → G (f i) (f j) := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨id, by simp, by simp, by simp⟩
  | insert a S lt ih =>
    have out : a ∉ S := fun m => lt_irrefl a (lt a m)
    have inc : S ⊆ insert a S := subset_insert _ _
    rw [card_insert_of_notMem out] at size
    obtain ⟨f, inj, fy, edges⟩ := ih (by
      intro j hj
      obtain ⟨p, hp⟩ := parent j (inc hj)
      exact ⟨p, fun i hi => hp i (inc hi)⟩) (by omega)
    obtain ⟨p, hp⟩ := parent a (mem_insert_self _ _)
    let D := if p ∈ S then bad (f p) else ∅
    have db : D.card ≤ h := by
      by_cases ps : p ∈ S
      · simpa only [D, if_pos ps] using (loss _ (fy p ps)).1
      · simp [D, ps]
    have small : (S.image f ∪ D).card < Y.card := by
      have a₁ := card_union_le (S.image f) D
      have a₂ : (S.image f).card ≤ S.card := card_image_le
      omega
    obtain ⟨z, zy, zn⟩ := exists_mem_notMem_of_card_lt_card small
    have fresh : ∀ j ∈ S, f j ≠ z := by
      intro j hj eq
      exact zn (mem_union_left _ (mem_image.mpr ⟨j, hj, eq⟩))
    let g := Function.update f a z
    have ga : g a = z := Function.update_self _ _ _
    have gs : ∀ j ∈ S, g j = f j :=
      fun j hj => Function.update_of_ne (lt j hj).ne _ _
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i hi j hj e
      rcases mem_insert.mp hi with rfl | si <;> rcases mem_insert.mp hj with rfl | sj
      · rfl
      · exact (fresh j sj ((gs j sj).symm.trans (e.symm.trans ga))).elim
      · exact (fresh i si ((gs i si).symm.trans (e.trans ga))).elim
      · rw [gs i si, gs j sj] at e
        exact inj si sj e
    · intro j hj
      rcases mem_insert.mp hj with rfl | sj
      · rw [ga]
        exact zy
      · rw [gs j sj]
        exact fy j sj
    · intro i hi j hj ij e
      have si : i ∈ S := by
        rcases mem_insert.mp hi with rfl | si
        · rcases mem_insert.mp hj with rfl | sj
          · exact (lt_irrefl _ ij).elim
          · exact (lt_asymm ij (lt j sj)).elim
        · exact si
      rw [gs i si]
      rcases mem_insert.mp hj with rfl | sj
      · rw [ga]
        have ip := hp i hi ij e
        subst p
        apply (loss _ (fy i si)).2 _ zy (Ne.symm (fresh i si))
        intro fail
        apply zn
        apply mem_union_right
        simpa only [D, if_pos si] using fail
      · rw [gs j sj]
        exact edges i si j sj ij e

end Replant

section Anchors
variable {V : Type*} [LinearOrder V] {G E : V → V → Prop}

/-- Replant all chosen blocks together. The anchors P are independent,
and their lists encode all external contacts. Each other role has at most
r earlier neighbors, counting anchors as earlier. The product r*h is paid
only once. The loss sets may be empty off W. -/
theorem anchored_replant (P S W : Finset V) (L : P → Finset V)
    (r h : ℕ) (bad earlier : V → Finset V)
    (sep : ∀ j ∈ S, j ∉ P)
    (lists : ∀ i, L i ⊆ W)
    (hall : ∀ T : Finset P, T.card ≤ (T.biUnion L).card)
    (loss : ∀ x, (bad x).card ≤ h)
    (safe : ∀ x ∈ W, ∀ y ∈ W, y ≠ x → y ∉ bad x → G x y)
    (bound : ∀ j, (earlier j).card ≤ r)
    (covers : ∀ j ∈ S, ∀ i ∈ P ∪ S, i ∈ P ∨ i < j → E i j → i ∈ earlier j)
    (size : P.card + S.card + r*h ≤ W.card) :
    ∃ f : V → V, Set.InjOn f (↑(P ∪ S) : Set V) ∧ (∀ i ∈ P ∪ S, f i ∈ W) ∧
      (∀ i : P, f i ∈ L i) ∧
      ∀ j ∈ S, ∀ i ∈ P ∪ S, i ∈ P ∨ i < j → E i j → G (f i) (f j) := by
  induction S using Finset.induction_on_max with
  | empty =>
    obtain ⟨g, inj, hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
    let f : V → V := fun i => if hi : i ∈ P then g ⟨i, hi⟩ else i
    have eq : ∀ i : P, f i = g i := by
      intro i
      simp only [f, dif_pos i.property]
    rw [union_empty]
    refine ⟨f, ?_, ?_, ?_, by simp⟩
    · intro i hi j hj e
      exact congrArg Subtype.val (inj ((eq ⟨i, hi⟩).symm.trans (e.trans (eq ⟨j, hj⟩))))
    · intro i hi
      exact lists ⟨i, hi⟩ ((eq ⟨i, hi⟩).symm ▸ hg ⟨i, hi⟩)
    · intro i
      rw [eq i]
      exact hg i
  | insert a S lt ih =>
    have out : a ∉ S := fun m => lt_irrefl a (lt a m)
    have ap : a ∉ P := sep a (mem_insert_self _ _)
    have inc : S ⊆ insert a S := subset_insert _ _
    have sub : P ∪ S ⊆ P ∪ insert a S := union_subset_union Subset.rfl inc
    rw [card_insert_of_notMem out] at size
    obtain ⟨f, inj, inside, pin, edges⟩ := ih (fun j hj => sep j (inc hj))
      (fun j hj i hi => covers j (inc hj) i (sub hi)) (by omega)
    let D := (earlier a).biUnion (fun i => bad (f i))
    have db : D.card ≤ r*h := by
      calc
        _ ≤ ∑ i ∈ earlier a, (bad (f i)).card := card_biUnion_le
        _ ≤ ∑ _i ∈ earlier a, h := sum_le_sum (fun i _ => loss (f i))
        _ = (earlier a).card*h := by simp
        _ ≤ r*h := Nat.mul_le_mul_right _ (bound _)
    have small : ((P ∪ S).image f ∪ D).card < W.card := by
      have a₁ := card_union_le ((P ∪ S).image f) D
      have a₂ : ((P ∪ S).image f).card ≤ (P ∪ S).card := card_image_le
      have a₃ := card_union_le P S
      omega
    obtain ⟨z, zw, zn⟩ := exists_mem_notMem_of_card_lt_card small
    have fresh : ∀ j ∈ P ∪ S, f j ≠ z := by
      intro j hj eq
      exact zn (mem_union_left _ (mem_image.mpr ⟨j, hj, eq⟩))
    let g := Function.update f a z
    have ga : g a = z := Function.update_self _ _ _
    have gs : ∀ j ∈ P ∪ S, g j = f j := by
      intro j hj
      apply Function.update_of_ne
      rintro rfl
      exact (mem_union.mp hj).elim ap out
    have split : ∀ j ∈ P ∪ insert a S, j = a ∨ j ∈ P ∪ S := by
      intro j hj
      rcases mem_union.mp hj with p | h
      · exact Or.inr (mem_union_left _ p)
      · rcases mem_insert.mp h with eq | sj
        · exact Or.inl eq
        · exact Or.inr (mem_union_right _ sj)
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj e
      rcases split i hi with rfl | si <;> rcases split j hj with rfl | sj
      · rfl
      · exact (fresh j sj ((gs j sj).symm.trans (e.symm.trans ga))).elim
      · exact (fresh i si ((gs i si).symm.trans (e.trans ga))).elim
      · rw [gs i si, gs j sj] at e
        exact inj si sj e
    · intro j hj
      rcases split j hj with rfl | sj
      · rw [ga]
        exact zw
      · rw [gs j sj]
        exact inside j sj
    · intro i
      rw [gs i (mem_union_left _ i.property)]
      exact pin i
    · intro j hj i hi before e
      have si : i ∈ P ∪ S := by
        rcases split i hi with rfl | si
        · have aj := before.resolve_left ap
          rcases mem_insert.mp hj with rfl | sj
          · exact (lt_irrefl _ aj).elim
          · exact (lt_asymm aj (lt j sj)).elim
        · exact si
      rw [gs i si]
      rcases mem_insert.mp hj with rfl | sj
      · rw [ga]
        apply safe _ (inside i si) z zw (fresh i si).symm
        intro badz
        exact zn (mem_union_right _ (mem_biUnion.mpr ⟨i, covers _ hj _ hi before e, badz⟩))
      · rw [gs j (mem_union_right _ sj)]
        exact edges j sj i si before e

end Anchors

/-- Select and place a block using only the two loss bounds, the loads
of the fixed gates, and the mass inequality. The conclusion enforces all
boundary contacts, even if some of them are unnecessary. -/
theorem replant_one {I V : Type*} [LinearOrder V] (M : Finset I) (W Z : Finset V)
    (J S : I → Finset V) (G E : V → V → Prop) (b t h : ℕ) (bad : V → Finset V)
    (boundary : ∀ i ∈ M, J i ⊆ Z)
    (load : ∀ z ∈ Z, ∃ Q : Finset I, Q.card ≤ b ∧ ∀ i ∈ M, z ∈ J i → i ∈ Q)
    (miss : ∀ x ∈ W, ∃ D ⊆ Z, D.card ≤ t ∧ ∀ z ∈ Z, z ∉ D → G x z)
    (loss : ∀ x ∈ W, (bad x).card ≤ h ∧ ∀ y ∈ W, y ≠ x → y ∉ bad x → G x y)
    (parent : ∀ i ∈ M, ∀ v ∈ S i, ∃ p, ∀ u ∈ S i, u < v → E u v → u = p)
    (budget : b*t*W.card + (∑ i ∈ M, (S i).card) + M.card*h < M.card*W.card + M.card) :
    ∃ i ∈ M, ∃ f : V → V, Set.InjOn f (S i) ∧
      (∀ u ∈ S i, f u ∈ W ∧ ∀ z ∈ J i, G (f u) z) ∧
      ∀ u ∈ S i, ∀ v ∈ S i, u < v → E u v → G (f u) (f v) := by
  obtain ⟨i, im, Y, yw, ys, yz⟩ := block_escape M W Z J (fun j => (S j).card)
    G b t h boundary load miss budget
  obtain ⟨f, inj, inside, edge⟩ := plant_forest (S i) Y h bad (G := G) (by
    intro x xy
    have l := loss x (yw xy)
    exact ⟨l.1, fun y yy => l.2 y (yw yy)⟩) (parent i im) ys
  exact ⟨i, im, f, inj, fun u hu => ⟨yw (inside u hu), yz _ (inside u hu)⟩, edge⟩

/-- Arithmetic for the six-interval instance. At most eleven exposed
ends need distinct images. Two internal losses per earlier neighbor
cost four slots, even after reserving 4*d+3 slots for other uses. -/
theorem interval_budget (d e w : ℕ) (hd : 3 ≤ d) (hw : 10*d+7+2*e ≤ w) :
    6*d + 2*e + 2*2 ≤ w - (4*d+3) ∧
    11 + (16*d+7+2*e+5)/6 ≤ w - (4*d+3) := by
  omega

end OrderedCut
