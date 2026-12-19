import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Numerical part of a low-first depth-first search, Erdős 580.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The construction of the ordered forest from the graph is a separate step. -/
namespace E580.Count
/-- Each root has i high descendants through high children and j through
low children. The last component is the rest of the forest. The neighbor
budget excludes the low vertices underneath high children. -/
inductive Profile : Nat → Nat → Nat → Nat → Prop where
  | empty (d t : Nat) : Profile d t 0 0
  | root {d t i j k a b c e : Nat}
    (direct : Profile (d-1) t i a)
    (viaLow : Profile (d-2) (t-1) j b)
    (rest : Profile d (t+1) k c)
    (bridges : j > 0 → e > 0)
    (neighbors : d ≤ i+j+b+e) :
    Profile d (t+1) (i+j+1+k) (a+b+e+c)

/-- A lower bound table indexed by degree, allowed high depth and high count.
Every positive high count is decomposed into three smaller counts. -/
structure Table where
  f : Nat → Nat → Nat → Nat
  empty : ∀ d t, f d t 0 = 0
  split : ∀ d t i j k,
    f d (t+1) (i+j+1+k) ≤ f (d-1) t i +
      max (d-(i+j)) (f (d-2) (t-1) j + (if j = 0 then 0 else 1)) +
      f d (t+1) k

theorem lower (B : Table) {d t w l : Nat} (P : Profile d t w l) :
    B.f d t w ≤ l := by
  induction P with
  | empty d t => exact le_of_eq (B.empty d t)
  | @root d t i j k a b c e _ _ _ bridges neighbors hi hj hk =>
    apply (B.split d t i j k).trans
    have bridge : (if j = 0 then 0 else 1) ≤ e := by
      split
      · omega
      · exact bridges (by omega)
    omega

theorem force (B : Table) {d t w l r h m : Nat}
    (fits : r ≤ w ∧ w ≤ h ∧ l ≤ m)
    (test : ∀ x, r ≤ x → x ≤ h → m < B.f d t x) :
    ¬ Profile d t w l := by
  intro P
  exact (test w fits.1 fits.2.1).not_ge ((lower B P).trans fits.2.2)
end E580.Count
namespace E580.Count
def scan : (n : Nat) → ((i : Nat) → i ≤ n → Nat) → Nat
  | 0, f => f 0 (by omega)
  | n+1, f => min (f (n+1) (by omega)) (scan n (fun i h => f i (by omega)))

theorem scanBound (n : Nat) (f : (i : Nat) → i ≤ n → Nat) (i : Nat)
    (hi : i ≤ n) : scan n f ≤ f i hi := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ n ih =>
    rw [scan]
    by_cases h : i = n+1
    · subst i
      exact Nat.min_le_left _ _
    exact Nat.le_trans (Nat.min_le_right _ _) (ih (fun j a => f j (by omega)) (by omega))

def bound (cap d t w : Nat) : Nat :=
  match w, t with
  | 0, _ => 0
  | _+1, 0 => cap
  | n+1, r+1 => min cap (scan n fun i _hi => scan (n-i) fun j _hj =>
      bound cap (d-1) r i +
      max (d-(i+j)) (bound cap (d-2) (r-1) j + (if j = 0 then 0 else 1)) +
      bound cap d (r+1) (n-i-j))
termination_by w
decreasing_by all_goals omega

theorem splitBound (cap d t i j k : Nat) :
    bound cap d (t+1) (i+j+1+k) ≤ bound cap (d-1) t i +
      max (d-(i+j)) (bound cap (d-2) (t-1) j + (if j = 0 then 0 else 1)) +
      bound cap d (t+1) k := by
  rw [show i+j+1+k = i+j+k+1 by omega, bound]
  apply Nat.le_trans (Nat.min_le_right _ _)
  apply Nat.le_trans (scanBound _ _ i (by omega))
  apply Nat.le_trans (scanBound _ _ j (by omega))
  rw [show i+j+k-i-j = k by omega]

def concrete (cap : Nat) : Table where
  f := bound cap
  empty := by intro d t; rw [bound]
  split := splitBound cap

variable {V : Type}
/-- Ordered DFS certificate. Each high root lists all its neighbors remaining
in the current forest, in block order. The direct block contributes only highs.
Low children (B) separate their high grandchildren from the root. -/
inductive Trace (N : V → List V) : Nat → Nat → List V → List V → Prop where
  | nil (s t : Nat) : Trace N s t [] []
  | step {s t : Nat} {x : V} {I J K A B C R : List V}
      (left : Trace N (s+1) t I A)
      (via : Trace N (s+2) (t-1) J B)
      (rest : Trace N s (t+1) K C)
      (gateway : J ≠ [] → R ≠ [])
      (order : ∃ remaining : List V, remaining.Sublist (I ++ J ++ B ++ R) ∧
        (N x).length ≤ remaining.length + s) :
      Trace N s (t+1) (x :: (I ++ J ++ K)) (A ++ B ++ R ++ C)

theorem extract {N : V → List V} {s t d : Nat} {H L : List V}
    (tr : Trace N s t H L) (deg : ∀ x ∈ H, d ≤ (N x).length) :
    Profile (d-s) t H.length L.length := by
  induction tr with
  | nil => exact Profile.empty _ _
  | @step s t x I J K A B C R _ _ _ gate ord hi hj hk =>
    have p := hi (fun y hy => deg y (by simp [hy]))
    have q := hj (fun y hy => deg y (by simp [hy]))
    have r := hk (fun y hy => deg y (by simp [hy]))
    rw [show d-(s+1) = d-s-1 by omega] at p
    rw [show d-(s+2) = d-s-2 by omega] at q
    simp only [List.length_cons,List.length_append]
    rw [show I.length + J.length + K.length + 1 = I.length+J.length+1+K.length by omega]
    apply Profile.root p q r
    · intro h
      exact List.length_pos_iff.mpr (gate (List.length_pos_iff.mp h))
    obtain ⟨M,sub,loss⟩ := ord
    have size := sub.length_le
    simp only [List.length_append] at size
    have e := deg x (by simp)
    omega
end E580.Count
/- Erdős 580, P03-A. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Auxiliary results only. No proof of R1.H2. Uses Mathlib finite sets and Hall. -/
open Finset SimpleGraph
namespace E580.Dry
variable {V : Type} [DecidableEq V]

def blocked (E : V → V → Prop) (U Z : Finset V) : Prop :=
  ∀ z ∈ Z, ∀ y, E z y → y ∈ U

omit [DecidableEq V] in
theorem fork (E : V → V → Prop) (U H Z : Finset V)
    (sides : ∀ z ∈ Z, ∀ y, E z y → y ∈ H) :
    (∃ z ∈ Z, ∃ y ∈ H, y ∉ U ∧ E z y) ∨ blocked E U Z := by
  classical
  by_cases h : blocked E U Z
  · exact Or.inr h
  unfold blocked at h
  push Not at h
  obtain ⟨z,hz,y,hy,hu⟩ := h
  exact Or.inl ⟨z,hz,y,sides z hz y hy,hu,hy⟩

omit [DecidableEq V] in
theorem persist {E : V → V → Prop} {U W Z : Finset V}
    (p : blocked E U Z) (sub : U ⊆ W) : blocked E W Z :=
  fun z hz y hy => sub (p z hz y hy)

theorem ceiling {E : V → V → Prop} {U Z L B R : Finset V}
    (p : blocked E U Z) (z : Z ⊆ L \ B) (r : R ⊆ L \ B)
    (inside : B ⊆ L) (hit : ∀ x ∈ R, ∃ y ∉ U, E x y) :
    R.card + Z.card + B.card ≤ L.card := by
  have dis : Disjoint R Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hz
    obtain ⟨y,hy,e⟩ := hit x hx
    exact hy (p x hz y e)
  have h := card_le_card (union_subset r z)
  rw [card_union_of_disjoint dis, card_sdiff_of_subset inside] at h
  have := card_le_card inside
  omega

omit [DecidableEq V] in
theorem gate {U Z : Finset V} {K v D R : Nat}
    (offer : K ≤ R + v + Z.card) (mx : R ≤ D)
    (cut : Z.Nonempty → Z.card < 2 * U.card) (used : U.Nonempty) :
    K + 1 ≤ R + v + 2 * U.card ∧ K ≤ D + v + Z.card := by
  have := card_pos.mpr used
  by_cases hz : Z.Nonempty
  · have := cut hz
    omega
  · have : Z.card = 0 := by simpa using hz
    omega

theorem forceDry {E : V → V → Prop} {U Z L B R : Finset V}
    (p : blocked E U Z) (z : Z ⊆ L \ B) (r : R ⊆ L \ B)
    (inside : B ⊆ L) (hit : ∀ x ∈ R, ∃ y ∉ U, E x y)
    {d t cap : Nat} {N : V → List V} {A C : List V}
    (tr : Count.Trace N 0 t A C) (deg : ∀ x ∈ A, d ≤ (N x).length)
    (size : C.length = R.card)
    (test : L.card < Count.bound cap d t A.length + Z.card + B.card) : False := by
  have m := ceiling p z r inside hit
  have n := Count.lower (Count.concrete cap) (Count.extract tr deg)
  change Count.bound cap (d-0) t A.length ≤ C.length at n
  rw [Nat.sub_zero] at n
  omega

theorem universal {A W : Finset V} {y : V}
    (s : W ⊆ A.erase y) (mem : y ∈ A) (large : A.card ≤ W.card + 1) :
    W = A.erase y := by
  apply eq_of_subset_of_card_le s
  rw [card_erase_of_mem mem]
  omega

theorem exchange {A W : Finset V} {y : V} (E : V → V → Prop)
    (s : W ⊆ A.erase y) (mem : y ∈ A) (large : A.card ≤ W.card + 1)
    (B : Finset V) (miss : ∀ b ∈ B, ¬ E y b)
    (later : ∃ z ∈ A, ∃ b ∈ B, E z b) :
    ∃ z ∈ W, ∃ b ∈ B, E z b := by
  rw [universal s mem large]
  obtain ⟨z,hz,b,hb,e⟩ := later
  exact ⟨z,mem_erase.mpr ⟨by rintro rfl; exact miss b hb e,hz⟩,b,hb,e⟩
end E580.Dry
/- Erdős 580, P03-A. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Auxiliary results only. No proof of R1.H2. Uses Mathlib finite sets and Hall. -/
open Finset
namespace E580.Dry
variable {V I : Type} [DecidableEq V]

theorem chainBudget (J : Finset I) (S : I → Finset V)
    {L P : Finset V} {m : Nat} (inside : P ⊆ L)
    (room : ∀ i ∈ J, S i ⊆ L \ P) (degree : ∀ i ∈ J, m ≤ (S i).card)
    (dis : Set.PairwiseDisjoint (J : Set I) S) :
    J.card * m + P.card ≤ L.card := by
  have h : J.biUnion S ⊆ L \ P := by
    intro x hx
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hx
    exact room i hi hm
  have u := card_le_card h
  rw [card_biUnion dis,card_sdiff_of_subset inside] at u
  have l : (∑ _i ∈ J, m) ≤ ∑ i ∈ J, (S i).card := sum_le_sum degree
  rw [sum_const] at l
  change J.card * m ≤ ∑ i ∈ J, (S i).card at l
  have := card_le_card inside
  omega

theorem lossClasses {V : Type} [DecidableEq V] (A W : Finset V)
    (x y : V) (sub : W ⊆ A ∪ {x,y}) :
    W.card ≤ (W ∩ A).card + (if x ∈ W then 1 else 0) + (if y ∈ W then 1 else 0) := by
  have h : W ⊆ ((W ∩ A) ∪ (W ∩ {x})) ∪ (W ∩ {y}) := by
    intro a ha
    have h := sub ha
    simp only [mem_union,mem_insert,mem_singleton,mem_inter] at *
    grind
  have r := (card_le_card h).trans (card_union_le _ _)
  have t := card_union_le (W ∩ A) (W ∩ {x})
  have one (b : V) : (W ∩ {b}).card = if b ∈ W then 1 else 0 := by
    by_cases q : b ∈ W
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr q),card_singleton,if_pos q]
    · have j : W ∩ {b} = ∅ := by ext a; simp; grind
      rw [j,card_empty,if_neg q]
  rw [one] at r
  rw [one] at t
  omega
end E580.Dry
