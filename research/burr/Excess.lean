import PoolPlan
namespace BurrP1.Twin.Ten
open Finset SimpleGraph JointEdge Half
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
open BurrP1.Twin.One
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)
variable {m r s t k : ℕ}

variable {i j : ℕ}

omit [DecidableEq V] in
theorem budgetBound (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d)
    (e : Fin k ≃ One.Tree r s t i j)
    (shape : ∀ u v, T.Adj u v → Edge d (e u) (e v))
    (hr : 0 < r) (hs : 0 < s)
    (w : ℕ) (hb : w ≤ (univ.filter fun z => (d z).isRight).card)
    (ha : w ≤ (univ.filter fun z => (d z).isLeft).card)
    (br : Budget w r s) (bs : Budget w s r)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  classical
  have sz : k = 2+(r+s)+t+(i+j) := by simpa [One.Tree,Shape,Base] using Fintype.card_congr e
  have room : r+s ≤ t := by simpa using Fintype.card_le_of_surjective d onto
  let M := t+r+s+i+j
  obtain ⟨E,o,sub,eq⟩ := orientHost D
  have ch : ((2*M+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*M+2 = 2*k-2 by unfold M;omega];exact chi
  obtain ⟨Z,g⟩ := Ten.jointEdge E.Adj o w br bs hr hs (i:=i) (j:=j) (by unfold M;omega) ch
  have ok : Ready E.Adj M r s i j (univ.filter fun z => (d z).isLeft).card
      (univ.filter fun z => (d z).isRight).card := by
    rcases Ten.plans E.Adj o hr hb ha (by unfold M;omega) g with p|p
    · exact Ten.reserve E.Adj o hs ha (by unfold M;omega) p
    exact swapReady E.Adj (Ten.reserve (fun u v => E.Adj v u) (fun u v => o v u) hr hb (by unfold M;omega) p)
  obtain ⟨f,fi,fe⟩ := fillOne E.Adj o d onto rfl rfl ok
  exact ⟨f ∘ e,fi.comp e.injective,fun u v h => sub _ _ (fe _ _ (shape u v h))⟩



def Fits (b c s : ℕ) := (2*b+2^c-1)*c ≤ (b+1)*(2*b+c+s)

theorem longSide {b c : ℕ} (pos : 0 < c) (e : r = 2*b+c) (cost : Fits b c s) : Budget b r s := by
  have eq : tax b r = c := by unfold tax;omega
  unfold Budget cap
  rw [eq,e];exact cost

theorem shortSide {b : ℕ} (hr : 0 < r) (hs : 0 < s) (sb : s ≤ b) : Budget b s r := by
  have eq : tax b s = 1 := by unfold tax;omega
  unfold Budget cap
  rw [eq,pow_one,mul_one]
  have := Nat.mul_le_mul_left (b+1) (show 2 ≤ s+r by omega)
  omega

theorem twice_le_pow (c : ℕ) : 2*c ≤ 2^c := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [pow_succ]
    by_cases h : c=0
    · subst c;decide
    omega

theorem largeFits {b c : ℕ} (large : 2^c ≤ b) : Fits b c s := by
  have := twice_le_pow c
  have p := Nat.mul_le_mul_right c (show 2*b+2^c-1 ≤ (b+1)*3 by omega)
  rw [Nat.mul_assoc] at p
  exact p.trans (Nat.mul_le_mul_left _ (by omega))

theorem fiveFits {b : ℕ} (large : 10 ≤ b) (hs : 0 < s) : Fits b 5 s := by
  unfold Fits
  have v := Nat.mul_le_mul_left (b+1) (show 26 ≤ 2*b+5+s by omega)
  rw [show (2:ℕ)^5 = 32 by decide]
  omega

omit [DecidableEq V] in
theorem through (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d)
    (e : Fin k ≃ One.Tree r s t i j)
    (shape : ∀ u v, T.Adj u v → Edge d (e u) (e v))
    (hr : 0 < r) (hs : 0 < s)
    (c : ℕ) (pos : 0 < c)
    (edge : (r = 2*(univ.filter fun z => (d z).isRight).card+c ∧ Fits (univ.filter fun z => (d z).isRight).card c s) ∨
      (s = 2*(univ.filter fun z => (d z).isLeft).card+c ∧ Fits (univ.filter fun z => (d z).isLeft).card c r))
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  obtain ⟨ar,sb⟩ := Seven.counts d onto
  rcases edge with ⟨eq,h⟩ | ⟨eq,h⟩
  · exact budgetBound D T d onto e shape hr hs _ le_rfl (by omega)
      (longSide pos eq h) (shortSide hr hs sb) chi
  exact budgetBound D T d onto e shape hr hs _ (by omega) le_rfl
    (shortSide hs hr ar) (longSide pos eq h) chi

omit [DecidableEq V] in
theorem anyExcess (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d)
    (e : Fin k ≃ One.Tree r s t i j)
    (shape : ∀ u v, T.Adj u v → Edge d (e u) (e v))
    (hr : 0 < r) (hs : 0 < s)
    (c : ℕ) (pos : 0 < c)
    (edge : (r = 2*(univ.filter fun z => (d z).isRight).card+c ∧ 2^c ≤ (univ.filter fun z => (d z).isRight).card) ∨
      (s = 2*(univ.filter fun z => (d z).isLeft).card+c ∧ 2^c ≤ (univ.filter fun z => (d z).isLeft).card))
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  apply through D T d onto e shape hr hs c pos _ chi
  rcases edge with ⟨eq,h⟩ | ⟨eq,h⟩
  · exact .inl ⟨eq,largeFits h⟩
  exact .inr ⟨eq,largeFits h⟩

omit [DecidableEq V] in
theorem five (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d)
    (e : Fin k ≃ One.Tree r s t i j)
    (shape : ∀ u v, T.Adj u v → Edge d (e u) (e v))
    (hr : 0 < r) (hs : 0 < s)
    (edge : (r = 2*(univ.filter fun z => (d z).isRight).card+5 ∧ 10 ≤ (univ.filter fun z => (d z).isRight).card) ∨
      (s = 2*(univ.filter fun z => (d z).isLeft).card+5 ∧ 10 ≤ (univ.filter fun z => (d z).isLeft).card))
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  apply through D T d onto e shape hr hs 5 (by omega) _ chi
  rcases edge with ⟨eq,h⟩ | ⟨eq,h⟩
  · exact .inl ⟨eq,fiveFits h hs⟩
  exact .inr ⟨eq,fiveFits h hr⟩

theorem squareFits {b c : ℕ} (h : c*2^c ≤ b^2) : Fits b c s := by
  have cb : c ≤ b := by
    by_contra! e
    have le := Nat.mul_le_mul_left c (show c ≤ 2^c by have := twice_le_pow c;omega)
    rw [pow_two] at h
    exact (Nat.not_lt.mpr (le.trans h)) (Nat.mul_self_lt_mul_self e)
  unfold Fits
  have first := Nat.mul_le_mul_right c (Nat.sub_le (2*b+2^c) 1)
  rw [Nat.add_mul,Nat.mul_comm (2^c),Nat.mul_assoc] at first
  have cmp := Nat.mul_le_mul_left b cb
  rw [pow_two] at h
  have rhs := Nat.mul_le_mul_right (2*b+c+s) (show b ≤ b+1 by omega)
  rw [Nat.mul_add b (2*b+c) s,Nat.mul_add b (2*b) c,Nat.mul_left_comm b 2 b] at rhs
  omega

theorem fiveExact {b : ℕ} (hs : 0 < s) (sb : s ≤ b) :
    Fits b 5 s ↔ 10 ≤ b ∨ (b=9 ∧ 2 ≤ s) ∨ (b=8 ∧ 6 ≤ s) := by
  by_cases a : 10 ≤ b
  · exact iff_of_true (fiveFits a hs) (.inl a)
  have l : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 := by omega
  unfold Fits
  rw [show (2:ℕ)^5 = 32 by decide]
  rcases l with h|h|h|h|h|h|h|h|h <;> subst b <;> omega

omit [DecidableEq V] in
theorem squareBound (D : Digraph V) (T : Digraph (Fin k))
    (d : Fin t → Fin r ⊕ Fin s) (onto : Function.Surjective d)
    (e : Fin k ≃ One.Tree r s t i j)
    (shape : ∀ u v, T.Adj u v → Edge d (e u) (e v))
    (hr : 0 < r) (hs : 0 < s)
    (c : ℕ) (pos : 0 < c)
    (edge : (r = 2*(univ.filter fun z => (d z).isRight).card+c ∧ c*2^c ≤ (univ.filter fun z => (d z).isRight).card^2) ∨
      (s = 2*(univ.filter fun z => (d z).isLeft).card+c ∧ c*2^c ≤ (univ.filter fun z => (d z).isLeft).card^2))
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  apply through D T d onto e shape hr hs c pos _ chi
  rcases edge with ⟨eq,h⟩ | ⟨eq,h⟩
  · exact .inl ⟨eq,squareFits h⟩
  exact .inr ⟨eq,squareFits h⟩

#print axioms squareFits
#print axioms squareBound
#print axioms fiveExact
#print axioms budgetBound
#print axioms longSide
#print axioms shortSide
#print axioms twice_le_pow
#print axioms largeFits
#print axioms fiveFits
#print axioms through
#print axioms anyExcess
#print axioms five
end BurrP1.Twin.Ten
