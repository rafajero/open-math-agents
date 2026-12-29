import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Leaf incidences in a packing of trees
Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Related to the tree packing reduction of @kumagi (#371723) and
its sibling proved by @Furanmai (#372263). Continues LeafPivot.lean.
A rich exterior vertex in a decomposition of K_(2t+2) occurs in at least
t+2 trees. Elsewhere d is the shortfall from t+1 occurrences.
Count leaves at rich vertices by their neighbours. The theorem linear
rules out the resulting inequalities for t at least 2v+10. Deriving the
data from trees and constructing embeddings are separate arguments.
-/

namespace LeafFlow
open Finset
variable {V : Type*}

theorem twoParents (n arcs touched : ℕ) (tree : arcs+1 ≤ n)
    (bound : touched ≤ 2) :
    arcs + touched ≤ n + if touched = 2 then 1 else 0 := by
  split <;> omega

theorem gapCost (L k w a b : ℕ) (pre : a ≤ L)
    (size : a+b = k) (cost : L + b*(L+2) ≤ w) :
    L*k + 2*k ≤ w + L*L + L := by
  have h := Nat.mul_le_mul_right (L+2) pre
  have eq : L + a*(L+2)+b*(L+2) = L + L*k + 2*k := by rw [← size]; ring
  have ee : L*(L+2) = L*L+2*L := by ring
  omega

theorem noGap (t v d k w L : ℕ) (ht : 2*v+10 ≤ t)
    (hd : d ≤ v) (small : 3*d ≤ 2*v+6)
    (num : t ≤ k+d+1) (total : w+2 ≤ 2*t)
    (start : 1 ≤ L) (stop : L+v+3 ≤ t)
    (gap : L*k + 2*k ≤ w + L*L + L) : False := by
  have H : L*(k-L-1) ≤ 2*d := by
    have ls : L+1 ≤ k := by omega
    have eq : L*(k-L-1) + L*L + L = L*k := by
      rw [Nat.sub_sub, Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_one]
      have := Nat.mul_le_mul_left L ls
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    omega
  by_cases hl : L+v+3 = t
  · by_cases e : d = v
    · have h := Nat.mul_le_mul_left L (show 1 ≤ k-L-1 by omega)
      omega
    · have h := Nat.mul_le_mul_left L (show 2 ≤ k-L-1 by omega)
      omega
  have h := Nat.mul_le_mul_right (k-L-1) start
  have h₄ := Nat.mul_le_mul_left (L-1) (show 1 ≤ k-L-1 by omega)
  rw [Nat.mul_one, Nat.sub_mul, Nat.one_mul] at h₄
  omega

theorem twos (m b w y : ℕ) (mass : 2*m+3*b+y ≤ w)
    (short : w+3 ≤ 3*(m+b+1)) (large : 3 ≤ y) : 3 ≤ m ∧ y ≤ m := by omega

theorem parity (w : ℕ) (untouched : w % 2 = 0)
    (discount : (w-1) % 2 = 0) (pos : 0 < w) : False := by omega

theorem richCap (r e v : ℕ) (rich : r ≤ e)
    (forest : r*r + 2*e ≤ r + 2*r*(v+4) + 2) :
    r ≤ 2*v+7 ∧ (3*v+3 < r → 1 ≤ v → e ≤ 2*r+1) := by
  have eq : r+2*r*(v+4) = r*(2*v+9) := by ring
  constructor
  · by_contra! h
    have a := Nat.mul_le_mul_left r (show 2*v+8 ≤ r by omega)
    rw [Nat.mul_add r (2*v) 8] at a
    rw [Nat.mul_add r (2*v) 9] at eq
    omega
  · intro h hv
    have a := Nat.mul_le_mul_left r (show 2*v+5 ≤ r by omega)
    rw [Nat.mul_add r (2*v) 5] at a
    rw [Nat.mul_add r (2*v) 9] at eq
    omega

theorem rate (r d v n : ℕ) (hv : 1 ≤ v) (cap : r ≤ 2*v+7)
    (simple : n ≤ r) (near : d ≤ v → 3*d < r → n ≤ 3*d) :
    n ≤ (if r ≤ 3*v+3 then 3 else 5)*d := by
  by_cases h : d ≤ v ∧ 3*d < r
  · have := near h.1 h.2
    split <;> omega
  split <;> omega

theorem receivers (s : Finset V) (d n : V → ℕ) (r v : ℕ)
    (hv : 1 ≤ v) (cap : r ≤ 2*v+7)
    (simple : ∀ i ∈ s, n i ≤ r)
    (near : ∀ i ∈ s, d i ≤ v → 3*d i < r → n i ≤ 3*d i) :
    ∑ i ∈ s, n i ≤ (if r ≤ 3*v+3 then 3 else 5)*(∑ i ∈ s, d i) := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => rate r (d i) v (n i) hv cap (simple i hi) (near i hi)

/-- r counts rich sites, e is their total surplus, D counts exterior
shortfall and N counts emitted leaves after excluding both parents. -/
theorem linear (r e D N t v : ℕ) (hv : 1 ≤ v) (ht : 2*v+10 ≤ t)
    (rich : r ≤ e) (high : e ≤ r*(v+2))
    (forest : r*r + 2*e ≤ r + 2*r*(v+4) + 2)
    (balance : t+D ≤ e+2*(v+2))
    (emit : r*t+2*e ≤ N+r*(v+4)+2)
    (receive : N ≤ (if r ≤ 3*v+3 then 3 else 5)*D) : False := by
  have cap := richCap r e v rich forest
  have product := Nat.mul_le_mul_left r ht
  have eq : r*(2*v+10) = r*(v+4)+r*(v+2)+4*r := by ring
  have lo : 2*r ≤ r*(v+2) := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  split at receive
  · omega
  next h =>
    have := cap.2 (by omega) hv
    omega

/-- A large odd weight need not fill small odd gaps. For m twos
and one odd z the central band starts at z-1. -/
theorem oddBand (m z a : ℕ) (odd : z % 2 = 1)
    (lo : z ≤ a+1) (hi : a ≤ 2*m+1) :
    ∃ b ≤ m, a = 2*b ∨ a = 2*b+z := by
  by_cases h : a % 2 = 0
  · exact ⟨a/2, by omega, .inl (by omega)⟩
  exact ⟨(a-z)/2, by omega, .inr (by omega)⟩

theorem growBand (P : ℕ → Prop) (l h y : ℕ) (width : y+l ≤ h+1)
    (paid : ∀ a, l ≤ a → a ≤ h → P a) :
    ∀ a, l ≤ a → a ≤ h+y → P a ∨ (y ≤ a ∧ P (a-y)) := by
  intro a ha hb
  by_cases e : a ≤ h
  · exact .inl (paid a ha e)
  exact .inr ⟨by omega, paid _ (by omega) (by omega)⟩

/-- If two donors are possible, using either must fail. On a line
left free by one parent, either its ordinary or discounted degree is odd. -/
theorem alternative (c w : ℕ) (pos : 2 ≤ w) (odd : c % 2 = 1)
    (first : w % 2 = 1 → c < w)
    (second : (w-1) % 2 = 1 → c < w-1) : c+2 ≤ w := by
  by_cases h : w % 2 = 1
  · have := first h
    omega
  have := second (by omega)
  omega

theorem uniqueLarge (w z d c : ℕ) (hc : d < c)
    (budget : w+z ≤ 2*d+4) (a : c+2 ≤ w) (b : c+2 ≤ z) : False := by omega

theorem localRate (d w c n : ℕ) (hc : d+8 ≤ c)
    (bound : n ≤ 2*d+w) (extra : w ≤ 2)
    (zero : d = 0 → n = 0) (large : w = 2 → c ≤ 2*d) :
    n ≤ 3*d := by
  by_cases h : d = 0
  · have := zero h
    omega
  by_cases e : w = 2
  · have := large e
    omega
  omega

/-- One leaf bundle per row. Each admissible edge gives an endpoint
outside the retained row. Equal endpoints at the same parent use
the same physical edge, hence Hall gives local injectivity too. -/
theorem bundles {I E X : Type} [DecidableEq E] [Finite I]
    (row : I → ℕ) (site : I → E → X) (L : I → Finset E)
    (kept : ℕ → Set X)
    (fresh : ∀ i e, e ∈ L i → site i e ∉ kept (row i))
    (same : ∀ i j, row i = row j → ∀ e ∈ L i, ∀ f ∈ L j,
      site i e = site j f → e = f) :
    (∀ S : Finset I, S.card ≤ (S.biUnion L).card) ↔
      ∃ a : I → E, Function.Injective a ∧ (∀ i, a i ∈ L i) ∧
      (∀ i, site i (a i) ∉ kept (row i)) ∧
      ∀ i j, row i = row j → site i (a i) = site j (a j) → i = j := by
  rw [all_card_le_biUnion_card_iff_existsInjective' L]
  constructor
  · rintro ⟨a,h,m⟩
    exact ⟨a,h,m,fun i => fresh i _ (m i),
      fun i j r e => h (same i j r _ (m i) _ (m j) e)⟩
  rintro ⟨a,h,m,_⟩
  exact ⟨a,h,m⟩

/-- The standard quotient identifies exactly the two removed centres.
Any bundle leaving at most one of them in the retained sites suffices
for vertex injectivity there. -/
theorem quotient {X : Type*} (q : V → X) (a b : V)
    (fib : ∀ x y, q x = q y → x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (s : Set V) (keep : a ∉ s ∨ b ∉ s) : Set.InjOn q s := by
  intro x hx y hy h
  rcases fib x y h with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact e
  · exact (keep.elim (fun z => z hx) (fun z => z hy)).elim
  · exact (keep.elim (fun z => z hy) (fun z => z hx)).elim

theorem savings (s : Finset V) (n arcs touched : V → ℕ)
    (tree : ∀ i ∈ s, arcs i + 1 ≤ n i) (ports : ∀ i ∈ s, touched i ≤ 2) :
    (∑ i ∈ s, arcs i) + (∑ i ∈ s, touched i) ≤
      (∑ i ∈ s, n i) + (s.filter fun i => touched i = 2).card := by
  have h := sum_le_sum (s := s) (fun i hi => twoParents (n i) (arcs i) (touched i)
    (tree i hi) (ports i hi))
  simpa only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using h

end LeafFlow
