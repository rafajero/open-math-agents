/-!
Erdős 743, RM04. Rafael Jerônimo de Lima e Silva and OpenAI Codex.
Counting lemma for the path prefix. The exceptional sites contain the initial
endpoints and the new site. The two balance equations are hypotheses derived
from an edge partition in the accompanying mathematical argument.
-/
namespace ReversePressure

theorem localPressure (m stay oldOut newIn tips : Nat)
    (before : 2 * stay + 2 * oldOut = 2 * m)
    (after : 2 * stay + 2 * newIn + tips + 1 = 2 * m) :
    0 < tips ∧ 0 < oldOut ∧ tips % 2 = 1 := by
  omega

/-- Count all changes of endpoint images to old labels, and all changes
leaving internal occurrences, separately. Repetitions in the two logs are legal. -/
theorem pressure {V : Type} [DecidableEq V] (m : Nat)
    (d exc tips internal : List V) (nd : d.Nodup)
    (bal : ∀ x ∈ d, x ∉ exc → ∃ stay newIn : Nat,
      2 * stay + 2 * internal.count x = 2 * m ∧
      2 * stay + 2 * newIn + tips.count x + 1 = 2 * m) :
    d.length ≤ exc.length + tips.length ∧
    d.length ≤ exc.length + internal.length := by
  have cover : ∀ x ∈ d, x ∉ exc → x ∈ tips ∧ x ∈ internal := by
    intro x hx he
    obtain ⟨s, t, a, b⟩ := bal x hx he
    have pos := localPressure m s _ t _ a b
    exact ⟨List.count_pos_iff.mp pos.1, List.count_pos_iff.mp pos.2.1⟩
  constructor
  · rw [← List.length_append]
    apply nd.length_le_of_subset
    intro x hx
    apply List.mem_append.mpr
    by_cases he : x ∈ exc
    · exact Or.inl he
    · exact Or.inr (cover x hx he).1
  · rw [← List.length_append]
    apply nd.length_le_of_subset
    intro x hx
    apply List.mem_append.mpr
    by_cases he : x ∈ exc
    · exact Or.inl he
    · exact Or.inr (cover x hx he).2

theorem tripod (n d e a b : Nat) (sites : d + 3 = n)
    (support : e ≤ 4) (left : d ≤ e + a) (right : d ≤ e + b) :
    n ≤ a + 7 ∧ 2 * n ≤ a + b + 14 := by
  omega

end ReversePressure
/-!
Erdős 743, RM05. Rafael Jerônimo de Lima e Silva and OpenAI Codex.
Old edges are indexed by their unique preimages in a prefix packing.
New pairs are indexed by the old vertex opposite the new point.
This file does not assert that every prefix admits the required marks.
-/
namespace MarkedExchange

/-- Even after permuting sites, a small set of possible heads bounds the
number of active rows with distinct new edges. -/
theorem bottleneck {V : Type} (heads allowed : List V) (n : Nat)
    (distinct : heads.Nodup) (pool : heads ⊆ allowed)
    (small : allowed.length ≤ 5) (need : n ≤ heads.length + 3) :
    n ≤ 8 := by
  have h := distinct.length_le_of_subset pool
  omega

def route {E V : Type} (move : E → Bool) (head : E → V) (e : E) : Sum E V :=
  if move e then .inr (head e) else .inl e

def missing {E V : Type} (move : E → Bool) (head : E → V) : Sum E V → Prop
  | .inl e => move e = true
  | .inr v => ¬ ∃ e, move e = true ∧ head e = v

/-- Simultaneously moving the marks preserves pairwise disjointness.
Every old mark and exactly the unhit spokes are left for the top tree. -/
theorem partition {E V : Type} (move : E → Bool) (head : E → V)
    (fresh : ∀ a b, move a = true → move b = true → head a = head b → a = b) :
    (∀ a b, route move head a = route move head b → a = b) ∧
    (∀ p, missing move head p ↔ ¬ ∃ a, route move head a = p) := by
  constructor
  · intro a b hab
    cases ha : move a <;> cases hb : move b <;> simp [route, ha, hb] at hab
    · exact hab
    · exact fresh a b ha hb hab
  · intro p
    cases p with
    | inl e =>
      change move e = true ↔ _
      constructor
      · rintro h ⟨a, ha⟩
        cases hm : move a <;> simp [route, hm] at ha
        subst a
        simp [hm] at h
      · intro h
        cases hm : move e
        · exact False.elim (h ⟨e, by simp [route, hm]⟩)
        · rfl
    | inr v =>
      change (¬ ∃ e, move e = true ∧ head e = v) ↔ _
      constructor
      · rintro h ⟨a, ha⟩
        cases hm : move a <;> simp [route, hm] at ha
        exact h ⟨a, hm, ha⟩
      · rintro h ⟨a, hm, ha⟩
        exact h ⟨a, by simp [route, hm, ha]⟩

/-- In the affine construction, the two antipodal arcs have opposite sums.
The lifts here are chosen before reduction modulo twice the half order. -/
theorem pairedSums (r y m : Nat) :
    ((2*r+1)*y + y = 2*((r+1)*y)) ∧
    ((2*r+1)*y + m + (y + m) = 2*((r+1)*y) + 2*m) := by
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_add]
  omega

end MarkedExchange
/-!
Erdős 743, RM06. Rafael Jerônimo de Lima e Silva and OpenAI Codex.
Selection from leaf offers with injective rows and heads at one tail.
These lemmas do not assume that the missing density estimate is automatic.
-/
namespace LeafOffers

/-- The forbidden rows and sites are charged simultaneously. The list of
available pairs is indexed by one fixed old leaf site. -/
theorem fresh {R V : Type} [DecidableEq R] [DecidableEq V]
    (pairs : List (R × V)) (rows : List R) (sites : List V)
    (hr : (pairs.map Prod.fst).Nodup) (hs : (pairs.map Prod.snd).Nodup)
    (size : rows.length + sites.length < pairs.length) :
    ∃ p ∈ pairs, p.1 ∉ rows ∧ p.2 ∉ sites := by
  induction pairs generalizing rows sites with
  | nil => simp at size
  | cons p l ih =>
    simp only [List.map_cons, List.nodup_cons] at hr hs
    simp only [List.length_cons] at size
    by_cases er : p.1 ∈ rows
    · have h := List.length_erase_of_mem er
      have pos : 0 < rows.length := List.length_pos_of_mem er
      obtain ⟨z, hz, zr, zs⟩ := ih (rows.erase p.1) sites hr.2 hs.2 (by omega)
      refine ⟨z, List.mem_cons_of_mem _ hz, ?_, zs⟩
      have e : z.1 ≠ p.1 := fun eq => hr.1 (List.mem_map.mpr ⟨z, hz, eq⟩)
      exact fun u => zr ((List.mem_erase_of_ne e).mpr u)
    · by_cases es : p.2 ∈ sites
      · have h := List.length_erase_of_mem es
        have pos : 0 < sites.length := List.length_pos_of_mem es
        obtain ⟨z, hz, zr, zs⟩ := ih rows (sites.erase p.2) hr.2 hs.2 (by omega)
        refine ⟨z, List.mem_cons_of_mem _ hz, zr, ?_⟩
        have e : z.2 ≠ p.2 := fun eq => hs.1 (List.mem_map.mpr ⟨z, hz, eq⟩)
        exact fun u => zs ((List.mem_erase_of_ne e).mpr u)
      · exact ⟨p, List.mem_cons_self, er, es⟩

theorem coreMargin (t k used : Nat) (roots : 0 < k) (step : used + k < t) :
    used + (used + k - 1) < 2*t - k - 2 := by
  omega

theorem terminalMargin (r k used : Nat) (roots : 0 < k) (step : used < r) :
    used + (used + k - 1) < 2*r + k - 2 := by
  omega

/-- Excess size of a discarded class is paid for by missing pairs. -/
theorem discarded (z b holes : Nat) (count : z*z ≤ z*(2*b+1) + 2*holes) :
    (z-(2*b+1))*(z-(2*b+1)) ≤ 2*holes := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le z (2*b+1)))
  rw [Nat.mul_sub]
  omega

/-- The density test forces at least one arc with both ends rich,
given the counting bound in the case of no such arc. -/
theorem richArc (bad rich d leaves : Nat) (seed : Prop)
    (cut : ¬seed → leaves ≤ bad*(rich+d))
    (density : (bad+rich+d)*(bad+rich+d) < 4*leaves) : seed := by
  have sq : ∀ a b : Nat, 4*(a*b) ≤ (a+b)*(a+b) := by
    intro a b
    have step : ∀ x y : Nat, 4*(x*(x+y)) ≤ (x+(x+y))*(x+(x+y)) := by
      intro x y
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm y x]
      omega
    cases Nat.le_total a b with
    | inl h =>
      obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h
      rw [hy]
      exact step a y
    | inr h =>
      rw [Nat.mul_comm a b, Nat.add_comm a b]
      obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h
      rw [hy]
      exact step b y
  apply Classical.byContradiction
  intro h
  have u := Nat.mul_le_mul_left 4 (cut h)
  have v := sq bad (rich+d)
  rw [Nat.add_assoc bad rich d] at density
  omega

end LeafOffers
