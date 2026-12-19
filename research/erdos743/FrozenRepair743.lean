import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/-! Repair with a protected family of arcs.
Adapted from the reduction by tembot-kerefov and the proof by sprajs.
Source: https://github.com/lefttosolve2/open-math-agents/pull/67655
Source: https://github.com/lefttosolve2/open-math-agents/pull/84097
-/
open Finset
open scoped Classical
namespace FrozenBase743
variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]

/-- In a fixed test set, each gain or loss is an incident change. -/
theorem inter_changes {D E : V → Finset V} (v : V) (L : Finset V) :
    ((E v ∩ L).card : ℝ) ≤ (D v ∩ L).card + (univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t))).card ∧
    ((D v ∩ L).card : ℝ) ≤ (E v ∩ L).card + (univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t))).card := by
  have up : (E v ∩ L) \ (D v ∩ L) ⊆ univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t)) := by
    intro t ht
    simp only [Finset.mem_sdiff, mem_inter] at ht
    simp only [mem_filter, mem_univ, true_and]
    exact Or.inl (by simp [ht.1.1, show t ∉ D v by tauto])
  have dn : (D v ∩ L) \ (E v ∩ L) ⊆ univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t)) := by
    intro t ht
    simp only [Finset.mem_sdiff, mem_inter] at ht
    simp only [mem_filter, mem_univ, true_and]
    exact Or.inl (by simp [ht.1.1, show t ∉ E v by tauto])
  have hu := (card_le_card_sdiff_add_card : (E v ∩ L).card ≤ _ + (D v ∩ L).card)
  have hd := (card_le_card_sdiff_add_card : (D v ∩ L).card ≤ _ + (E v ∩ L).card)
  have hu' := card_le_card up
  have hd' := card_le_card dn
  constructor <;> exact_mod_cast (by omega : _ ≤ _)

def Robust : Prop :=
  ∀ n (D : Fin n → Finset (Fin n)) (w : Fin n → ℕ) (b M : ℕ), 0<M →
  (∀ u v, v∈D u → u∉D v) → (∑ u, (D u).card) = ∑ u, w u →
  (∀ u, (D u).card ≤ w u+b ∧ w u ≤ (D u).card+b) →
  (∀ x y, x≠y → 2*(b+2*M)+n*b/(2*M) < (univ.filter fun z => z∈D x ∧ y∈D z).card + 2) →
  ∃ E : Fin n → Finset (Fin n),
    (∀ u v, v∈E u → u∉E v) ∧ (∀ u v, v∈E u → v∈D u ∨ u∈D v) ∧
    (∀ v, (E v).card = w v) ∧
    (∀ v, (univ.filter fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t)).card ≤ b+2*M)


end FrozenBase743
/-! Adjust outdegrees by reversing two-edge paths. A reversed edge can add only its opposite endpoint to the changed neighbors of a vertex. -/

namespace FrozenMoves743
open Finset
open scoped Classical

variable {n : ℕ}

/-- Vertices whose edge with `v` changed between `D` and `E`. -/
def ch (D E : Fin n → Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t)

/-- Reverse the arc `a → c`. -/
def rev (E : Fin n → Finset (Fin n)) (a c : Fin n) : Fin n → Finset (Fin n) :=
  fun u => if u = a then (E a).erase c else if u = c then insert a (E c) else E u

theorem mem_rev (E : Fin n → Finset (Fin n)) {a c : Fin n} (hac : a ≠ c) (u v : Fin n) :
    v ∈ rev E a c u ↔ (v ∈ E u ∧ ¬(u = a ∧ v = c)) ∨ (u = c ∧ v = a) := by
  by_cases hu : u = a
  · subst u
    simp [rev, hac, and_comm]
  · by_cases hv : u = c
    · subst u
      simp [rev, hu, or_comm]
    · simp [rev, hu, hv]

theorem rev_asym {E : Fin n → Finset (Fin n)} {a c : Fin n}
    (has : ∀ u v, v∈E u → u∉E v) (hc : c ∈ E a) :
    ∀ u v, v ∈ rev E a c u → u ∉ rev E a c v := by
  have hac : a ≠ c := by rintro rfl; exact has _ _ hc hc
  intro u v h1 h2
  rw [mem_rev E hac] at h1 h2
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1a, h1b⟩
  · rcases h2 with ⟨h2, h2'⟩ | ⟨h2a, h2b⟩
    · exact has _ _ h1 h2
    · exact h1' ⟨h2b, h2a⟩
  · rcases h2 with ⟨h2, h2'⟩ | ⟨h2a, h2b⟩
    · exact h2' ⟨h1b, h1a⟩
    · exact hac (h1b.symm.trans h2a)

theorem rev_sub {D E : Fin n → Finset (Fin n)} {a c : Fin n}
    (has : ∀ u v, v∈E u → u∉E v) (hsub : ∀ u v, v∈E u → v∈D u ∨ u∈D v) (hc : c ∈ E a) :
    ∀ u v, v ∈ rev E a c u → v∈D u ∨ u∈D v := by
  have hac : a ≠ c := by rintro rfl; exact has _ _ hc hc
  intro u v h1
  rw [mem_rev E hac] at h1
  rcases h1 with ⟨h1, _⟩ | ⟨h1a, h1b⟩
  · exact hsub _ _ h1
  · subst h1a; subst h1b; exact (hsub _ _ hc).symm

theorem rev_card (E : Fin n → Finset (Fin n)) {a c : Fin n} (hac : a ≠ c)
    (hc : c ∈ E a) (ha : a ∉ E c) (v : Fin n) :
    (rev E a c v).card + (if v = a then 1 else 0) = (E v).card + (if v = c then 1 else 0) := by
  unfold rev
  by_cases hva : v = a
  · subst hva
    have := Finset.card_pos.mpr ⟨c, hc⟩
    simp only [if_true, if_neg hac, Finset.card_erase_of_mem hc]
    omega
  · by_cases hvc : v = c
    · subst hvc
      simp only [if_neg hva, if_true, Finset.card_insert_of_notMem ha]
    · simp only [if_neg hva, if_neg hvc]

theorem ch_rev (D E : Fin n → Finset (Fin n)) {a c : Fin n} (hac : a ≠ c) (v : Fin n) :
    (ch D (rev E a c) v).card ≤
      (ch D E v).card + (if v = a then 1 else 0) + (if v = c then 1 else 0) := by
  -- Only the opposite endpoint can newly appear among the changed neighbors.
  let extra : Finset (Fin n) := if v = a then {c} else if v = c then {a} else ∅
  have hs : ch D (rev E a c) v ⊆ ch D E v ∪ extra := by
    intro t ht
    by_cases ht' : t ∈ extra
    · exact mem_union_right _ ht'
    · apply mem_union_left
      simp only [ch, mem_filter, mem_univ, true_and, mem_rev E hac] at ht ⊢
      by_cases hv : v = a <;> by_cases hw : v = c <;> simp_all [extra]
  have hc := (card_le_card hs).trans (card_union_le _ _)
  by_cases hv : v = a <;> by_cases hw : v = c <;> simp_all [extra, Nat.add_assoc]

theorem step (D E : Fin n → Finset (Fin n)) {x y z : Fin n}
    (has : ∀ u v, v∈E u → u∉E v) (hsub : ∀ u v, v∈E u → v∈D u ∨ u∈D v)
    (hxz : z ∈ E x) (hzy : y ∈ E z) :
    ∃ E' : Fin n → Finset (Fin n),
      (∀ u v, v∈E' u → u∉E' v) ∧ (∀ u v, v∈E' u → v∈D u ∨ u∈D v) ∧
      (∀ v, (E' v).card + (if v = x then 1 else 0) = (E v).card + (if v = y then 1 else 0)) ∧
      (∀ v, (ch D E' v).card ≤ (ch D E v).card + (if v = x then 1 else 0)
        + (if v = y then 1 else 0) + (if v = z then 2 else 0)) := by
  have hxz' : x ≠ z := by rintro rfl; exact has _ _ hxz hxz
  have hzy' : z ≠ y := by rintro rfl; exact has _ _ hzy hzy
  have h1as := rev_asym has hxz
  have h1sub := rev_sub (D := D) has hsub hxz
  have hzy1 : y ∈ rev E x z z :=
    (mem_rev E hxz' z y).mpr (Or.inl ⟨hzy, fun h => hxz' h.1.symm⟩)
  refine ⟨rev (rev E x z) z y, rev_asym h1as hzy1, rev_sub h1as h1sub hzy1, ?_, ?_⟩
  · intro v
    have e1 := rev_card E hxz' hxz (has _ _ hxz) v
    have e2 := rev_card (rev E x z) hzy' hzy1 (h1as _ _ hzy1) v
    omega
  · intro v
    have c1 := ch_rev D E hxz' v
    have c2 := ch_rev D (rev E x z) hzy' v
    split_ifs at c1 c2 ⊢ <;> omega

theorem main_ind (D : Fin n → Finset (Fin n)) (w : Fin n → ℕ) (b M : ℕ) (hM : 0 < M)
    (hp : ∀ x y, x≠y → 2*(b+2*M)+n*b/(2*M) < (univ.filter fun z => z∈D x ∧ y∈D z).card + 2) :
    ∀ (k : ℕ) (E : Fin n → Finset (Fin n)) (m : Fin n → ℕ),
      (∑ v, ((E v).card - w v)) = k →
      (∀ u v, v∈E u → u∉E v) → (∀ u v, v∈E u → v∈D u ∨ u∈D v) →
      (∑ u, (E u).card) = ∑ u, w u →
      (∀ v, (ch D E v).card + ((E v).card - w v) + (w v - (E v).card) ≤ b + 2 * m v) →
      (∀ v, m v ≤ M) →
      2 * ((∑ v, m v) + (∑ v, ((E v).card - w v))) ≤ n * b →
      ∃ E' : Fin n → Finset (Fin n),
        (∀ u v, v∈E' u → u∉E' v) ∧ (∀ u v, v∈E' u → v∈D u ∨ u∈D v) ∧
        (∀ v, (E' v).card = w v) ∧ (∀ v, (ch D E' v).card ≤ b+2*M) := by
  intro k
  induction k with
  | zero =>
    intro E m hk has hsub htot hinv hm _
    have h0 : ∀ v, (E v).card - w v = 0 := by
      intro v
      exact (Finset.sum_eq_zero_iff.mp hk) v (mem_univ v)
    have hle : ∀ v ∈ (univ : Finset (Fin n)), (E v).card ≤ w v := fun v _ => by
      have := h0 v; omega
    have heq : ∀ v, (E v).card = w v := fun v =>
      (Finset.sum_eq_sum_iff_of_le hle).mp htot v (mem_univ v)
    refine ⟨E, has, hsub, heq, ?_⟩
    intro v
    have := hinv v
    have := hm v
    omega
  | succ k ih =>
    intro E m hk has hsub htot hinv hm hbud
    -- a vertex with surplus
    obtain ⟨x, hx⟩ : ∃ x, w x < (E x).card := by
      by_contra hno
      push Not at hno
      have : (∑ v, ((E v).card - w v)) = 0 :=
        Finset.sum_eq_zero (fun v _ => by have := hno v; omega)
      omega
    -- a vertex with deficit
    obtain ⟨y, hy⟩ : ∃ y, (E y).card < w y := by
      by_contra hno
      push Not at hno
      have : (∑ u, w u) < ∑ u, (E u).card :=
        Finset.sum_lt_sum (fun v _ => hno v) ⟨x, mem_univ x, hx⟩
      omega
    have hxy : x ≠ y := by rintro rfl; omega
    -- a usable middle vertex
    obtain ⟨z, hzx, hzy, hzcx, hzcy, hzm⟩ :
        ∃ z, z ∈ D x ∧ y ∈ D z ∧ z ∉ ch D E x ∧ z ∉ ch D E y ∧ m z < M := by
      by_contra hno
      push Not at hno
      have hsubset : (univ.filter fun z => z∈D x ∧ y∈D z) ⊆
          ch D E x ∪ ch D E y ∪ (univ.filter fun z => M ≤ m z) := by
        intro z hz
        rw [mem_filter] at hz
        by_cases h1 : z ∈ ch D E x
        · exact mem_union_left _ (mem_union_left _ h1)
        · by_cases h2 : z ∈ ch D E y
          · exact mem_union_left _ (mem_union_right _ h2)
          · exact mem_union_right _
              (mem_filter.mpr ⟨mem_univ z, hno z hz.2.1 hz.2.2 h1 h2⟩)
      have hc1 := card_le_card hsubset
      have hc2 := card_union_le (ch D E x ∪ ch D E y) (univ.filter fun z => M ≤ m z)
      have hc3 := card_union_le (ch D E x) (ch D E y)
      have hsat : (univ.filter fun z => M ≤ m z).card ≤ n * b / (2*M) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*M), ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
        have h1 : (univ.filter fun z => M ≤ m z).card • M ≤
            ∑ z ∈ (univ.filter fun z => M ≤ m z), m z :=
          Finset.card_nsmul_le_sum _ _ _ (fun z hz => (mem_filter.mp hz).2)
        have h2 : (∑ z ∈ (univ.filter fun z => M ≤ m z), m z) ≤ ∑ z, m z :=
          Finset.sum_le_sum_of_subset (subset_univ _)
        rw [smul_eq_mul] at h1
        omega
      have := hp x y hxy
      have := hinv x
      have := hinv y
      have := hm x
      have := hm y
      omega
    have hzEx : z ∈ E x := by
      simp only [ch, mem_filter, mem_univ, true_and, not_or] at hzcx
      by_contra h
      exact hzcx.1 ⟨fun _ => h, fun _ => hzx⟩
    have hyEz : y ∈ E z := by
      simp only [ch, mem_filter, mem_univ, true_and, not_or] at hzcy
      by_contra h
      exact hzcy.2 ⟨fun _ => h, fun _ => hzy⟩
    have hxz' : x ≠ z := by rintro rfl; exact has _ _ hzEx hzEx
    have hzy' : z ≠ y := by rintro rfl; exact has _ _ hyEz hyEz
    obtain ⟨E', has', hsub', hcard, hch⟩ := step D E has hsub hzEx hyEz
    -- pointwise bookkeeping
    have hpt : ∀ v, ((E' v).card - w v) + (if v = x then 1 else 0) = ((E v).card - w v) := by
      intro v
      have := hcard v
      by_cases hvx : v = x
      · subst hvx
        rw [if_pos rfl, if_neg hxy] at this
        rw [if_pos rfl]
        omega
      · by_cases hvy : v = y
        · subst hvy
          rw [if_neg hvx, if_pos rfl] at this
          rw [if_neg hvx]
          omega
        · rw [if_neg hvx, if_neg hvy] at this
          rw [if_neg hvx]
          omega
    have hsum1 : (∑ v, ((E' v).card - w v)) + 1 = ∑ v, ((E v).card - w v) := by
      rw [← Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_add_distrib]
      simp
    have hsumc : (∑ v, (E' v).card) + 1 = (∑ v, (E v).card) + 1 := by
      have := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun v _ => hcard v)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
      simpa using this
    have hsumm : (∑ v, (if v = z then m v + 1 else m v)) = (∑ v, m v) + 1 := by
      have : ∀ v, (if v = z then m v + 1 else m v) = m v + (if v = z then 1 else 0) := by
        intro v; split_ifs <;> rfl
      rw [Finset.sum_congr rfl (fun v _ => this v), Finset.sum_add_distrib]
      simp
    refine ih E' (fun v => if v = z then m v + 1 else m v) (by omega) has' hsub' (by omega)
      ?_ ?_ (by omega)
    · intro v
      have h1 := hch v
      have h2 := hinv v
      have h3 := hcard v
      by_cases hvx : v = x
      · subst hvx
        rw [if_pos rfl, if_neg hxy, if_neg hxz'] at h1
        rw [if_pos rfl, if_neg hxy] at h3
        simp only [if_neg hxz']
        omega
      · by_cases hvy : v = y
        · subst hvy
          rw [if_neg hvx, if_pos rfl, if_neg (Ne.symm hzy')] at h1
          rw [if_neg hvx, if_pos rfl] at h3
          simp only [if_neg (Ne.symm hzy')]
          omega
        · by_cases hvz : v = z
          · subst hvz
            rw [if_neg hvx, if_neg hvy, if_pos rfl] at h1
            rw [if_neg hvx, if_neg hvy] at h3
            simp only [if_true]
            omega
          · rw [if_neg hvx, if_neg hvy, if_neg hvz] at h1
            rw [if_neg hvx, if_neg hvy] at h3
            simp only [if_neg hvz]
            omega
    · intro v
      have := hm v
      show (if v = z then m v + 1 else m v) ≤ M
      split_ifs with h
      · subst h; omega
      · exact this

end FrozenMoves743

theorem GCL743.repairInput : FrozenBase743.Robust := by
  intro n D w b M hM hasD htot hcl hp
  have hch0 : ∀ v, (FrozenMoves743.ch D D v).card = 0 := by
    intro v
    rw [Finset.card_eq_zero]
    ext t
    simp [FrozenMoves743.ch]
  have hbud : 2 * ((∑ v : Fin n, (0:ℕ)) + (∑ v, ((D v).card - w v))) ≤ n * b := by
    have compare : (∑ v, (2 * ((D v).card - w v) + w v)) ≤
        ∑ v, (b + (D v).card) := by
      apply Finset.sum_le_sum
      intro v _
      have := hcl v
      omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htot] at compare
    have h : (∑ _ : Fin n, b) = n * b := by simp
    rw [h] at compare
    rw [Finset.sum_const_zero, zero_add]
    omega
  exact FrozenMoves743.main_ind D w b M hM hp _ D (fun _ => 0) rfl hasD
    (fun u v h => Or.inl h) htot
    (fun v => by have := hch0 v; have := hcl v; omega) (fun _ => Nat.zero_le _) hbud

/-!
A frozen set of arcs in prescribed-outdegree repair.
New results by rafajero with Codex. We sharpen the proof of sprajs (PR 84097).
Total positive error is at most n*b/2. At both active endpoints
one unit of error remains, saving two further candidates. The target reduction and inter_changes are from PR 67655.
The residual target is the original demand minus the frozen outdegree.
This file does not assume a packing theorem or construct a tree embedding.
-/
namespace GCL743
open Finset
open scoped Classical
open FrozenBase743
variable {n : ℕ}
abbrev Arcs (n : ℕ) := Fin n → Finset (Fin n)
def paths (D : Arcs n) (x y : Fin n) := univ.filter fun z => z ∈ D x ∧ y ∈ D z
def rest (D F : Arcs n) : Arcs n := fun x => D x \ F x
def incoming (F : Arcs n) (y : Fin n) := univ.filter fun z => y ∈ F z

/-- Only a frozen first or last arc can destroy a witness. -/
theorem pathLoss (D F : Arcs n) (x y : Fin n) :
    (paths D x y).card ≤ (paths (rest D F) x y).card +
      (F x ∪ incoming F y).card := by
  apply le_trans _ (card_union_le (paths (rest D F) x y) (F x ∪ incoming F y))
  apply card_le_card
  intro z hz
  simp only [paths, rest, incoming, mem_union, mem_filter, mem_univ,
    true_and, mem_sdiff] at hz ⊢
  tauto

/-- A single arc cannot be both the first and the second arc of a lost path. -/
def pin (s t : Fin n) : Arcs n := fun v => if v = s then {t} else ∅

theorem singleLoss (D : Arcs n) (s t x y : Fin n)
    (asym : ∀ u v, v ∈ D u → u ∉ D v) :
    (paths D x y).card ≤ (paths (rest D (pin s t)) x y).card + 1 := by
  let E := rest D (pin s t)
  let Z : Finset (Fin n) := {if x = s then t else s}
  suffices h : paths D x y ⊆ paths E x y ∪ Z by
    simpa [Z] using (card_le_card h).trans (card_union_le _ _)
  intro z hz
  obtain ⟨hzx,hyz⟩ := (mem_filter.mp hz).2
  by_cases xs : x = s
  · subst x
    by_cases zt : z = t
    · exact mem_union_right _ (by simp [Z, zt])
    have zs : z ≠ s := by rintro rfl; exact asym _ _ hzx hzx
    exact mem_union_left _ (by simp [paths, E, rest, pin, hzx, hyz, zt, zs])
  · by_cases zs : z = s
    · exact mem_union_right _ (by simp [Z, xs, zs])
    exact mem_union_left _ (by simp [paths, E, rest, pin, hzx, hyz, xs, zs])

/-- Freeze any family of already oriented arcs. Both the degree error
and the total-balance identity survive subtracting equal reservations.
The residual orientation cannot consume a frozen edge in either direction. -/
theorem frozenRepair (D F : Arcs n) (w : Fin n → ℕ) (b M : ℕ)
    (hM : 0 < M) (asym : ∀ u v, v ∈ D u → u ∉ D v)
    (sub : ∀ u, F u ⊆ D u) (cap : ∀ u, (F u).card ≤ w u)
    (total : (∑ u, (D u).card) = ∑ u, w u)
    (err : ∀ u, (D u).card ≤ w u + b ∧ w u ≤ (D u).card + b)
    (room : ∀ x y, x ≠ y → 2*(b+2*M)+n*b/(2*M) < (paths (rest D F) x y).card + 2) :
    ∃ E : Arcs n, (∀ u v, v ∈ E u → u ∉ E v) ∧
      (∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v) ∧
      (∀ u, (E u).card + (F u).card = w u) ∧
      (∀ u v, v ∈ F u → v ∉ E u ∧ u ∉ E v) ∧
      (∀ u, (FrozenMoves743.ch (rest D F) E u).card ≤ b + 2*M) := by
  let R := rest D F
  let a := fun u => w u - (F u).card
  have hd (u) : (R u).card + (F u).card = (D u).card :=
    card_sdiff_add_card_eq_card (sub u)
  have ha (u) : a u + (F u).card = w u := Nat.sub_add_cancel (cap u)
  have bal : (∑ u, (R u).card) = ∑ u, a u := by
    refine Nat.add_right_cancel (show (∑ u, (R u).card) + (∑ u, (F u).card) = (∑ u, a u) + (∑ u, (F u).card) from ?_)
    rw [← sum_add_distrib, ← sum_add_distrib]
    simp_rw [hd, ha]
    exact total
  have small (u) : (R u).card ≤ a u + b ∧ a u ≤ (R u).card + b := by
    have := err u
    have d := hd u
    have e := ha u
    omega
  have hr : ∀ u v, v ∈ R u → u ∉ R v :=
    fun u v h k => asym u v (mem_sdiff.mp h).1 (mem_sdiff.mp k).1
  obtain ⟨E,he,hs,hw,hc⟩ := repairInput n R a b M hM hr bal small room
  refine ⟨E,he,fun u v h => (hs u v h).imp (fun k => (mem_sdiff.mp k).1)
    (fun k => (mem_sdiff.mp k).1),fun u => by rw [hw,ha],?_,hc⟩
  intro u v h
  have h₁ : v ∉ R u := fun e => (mem_sdiff.mp e).2 h
  have h₂ : u ∉ R v := fun e => asym u v (sub u h) (mem_sdiff.mp e).1
  exact ⟨fun k => (hs u v k).elim h₁ h₂,fun k => (hs v u k).elim h₂ h₁⟩

/-- For any list L the test count changes by at most the number of
reorientations plus the number of frozen outgoing arcs in that list. -/
theorem listStability (D F E : Arcs n) (u : Fin n) (L : Finset (Fin n)) (B : ℕ)
    (h : (FrozenMoves743.ch (rest D F) E u).card ≤ B) :
    (E u ∩ L).card ≤ (D u ∩ L).card + B ∧
    (D u ∩ L).card ≤ (E u ∩ L).card + B + (F u ∩ L).card := by
  have lo : (rest D F u ∩ L).card ≤ (D u ∩ L).card :=
    card_le_card (fun _ k => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp k).1).1,(mem_inter.mp k).2⟩)
  have hi : (D u ∩ L).card ≤ (rest D F u ∩ L).card + (F u ∩ L).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro x hx
    simp only [mem_union, mem_inter, rest, mem_sdiff] at hx ⊢
    tauto
  obtain ⟨p,q⟩ := inter_changes (D := rest D F) (E := E) u L
  have up : (E u ∩ L).card ≤ (rest D F u ∩ L).card + (FrozenMoves743.ch (rest D F) E u).card := by
    unfold FrozenMoves743.ch
    exact_mod_cast p
  have dn : (rest D F u ∩ L).card ≤ (E u ∩ L).card + (FrozenMoves743.ch (rest D F) E u).card := by
    unfold FrozenMoves743.ch
    exact_mod_cast q
  omega
end GCL743

namespace GCL743
open Finset
open scoped Classical
variable {n : ℕ}

/-- Enough room under the *original* repair hypothesis, even after losses.
This covers a matching, directed cycles, and other families of arcs. -/
theorem originalRoom (D F : Arcs n) (b M : ℕ)
    (h : ∀ x y, x ≠ y → 2*(b+2*M)+n*b/M < (paths D x y).card)
    (cost : ∀ x y, x ≠ y →
      (F x ∪ incoming F y).card + n*b/(2*M) ≤ n*b/M + 2) :
    ∀ x y, x ≠ y →
      2*(b+2*M)+n*b/(2*M) < (paths (rest D F) x y).card + 2 := by
  intro x y hxy
  have h1 := pathLoss D F x y
  have h2 := h x y hxy
  have h3 := cost x y hxy
  omega

/-- Exact loss for a weighted palette test when the label t of guest k
is consumed at s. The weight at other parents need not be one. -/
theorem paletteLoss {K : Type} [Fintype K] [DecidableEq K]
    (w : Fin n → K → ℕ) (A : K → Finset (Fin n))
    (s t u y : Fin n) (k : K) (hw : 0 < w s k) (ht : t ∈ A k) :
    let W := fun v i => if v = s ∧ i = k then w v i - 1 else w v i
    let L := fun i => if i = k then (A i).erase t else A i
    (∑ i, if y ∈ L i then W u i else 0) +
        (if y = t then w u k else if u = s ∧ y ∈ A k then 1 else 0) =
      ∑ i, if y ∈ A i then w u i else 0 := by
  intro W L
  have eq : (∑ i ∈ univ.erase k, if y ∈ L i then W u i else 0) =
      ∑ i ∈ univ.erase k, if y ∈ A i then w u i else 0 := by
    apply sum_congr rfl
    intro i hi
    have h := (mem_erase.mp hi).1
    simp [L,W,h]
  conv_lhs => lhs; rw [← sum_erase_add _ _ (mem_univ k), eq]
  conv_rhs => rw [← sum_erase_add _ _ (mem_univ k)]
  by_cases yt : y = t
  · subst y
    simp [L, ht]
  by_cases us : u = s
  · subst u
    by_cases hy : y ∈ A k
    · simp [L, W, hy, yt]
      omega
    · simp [L, W, hy, yt]
  · simp [L,W,yt,us]
end GCL743
