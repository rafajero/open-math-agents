import Contract
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Residual rank and a common obstruction test for varying donors
Erdős 743 P4, Rafael Jerônimo de Lima e Silva with Codex.
Auxiliary results for arbitrary finite lists. Imports the P2 and P3
files in research/erdos743. No geometric realization is assumed.
-/
namespace E743.Cut
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable (L : I → Finset V) {R S T D A U M Q : Finset I} {X Y : Finset V}

def price (S : Finset I) (X : Finset V) : ℤ :=
  (S.card : ℤ) - (X ∪ S.biUnion L).card

omit [DecidableEq I] in
theorem bestPrice (R : Finset I) (X : Finset V) :
    ∃ S, S ⊆ R ∧ ∀ T ⊆ R, price L T X ≤ price L S X := by
  obtain ⟨B,b,h⟩ := exists_max_image R.powerset (fun C => price L C X)
    ⟨R,mem_powerset.mpr (by rfl)⟩
  exact ⟨B,mem_powerset.mp b,fun C c => h C (mem_powerset.mpr c)⟩

noncomputable def cap (R : Finset I) (X : Finset V) :=
  price L (bestPrice L R X).choose X
noncomputable def rk (R : Finset I) (X : Finset V) := cap L R ∅ - cap L R X

omit [DecidableEq I] in
theorem witness (R : Finset I) (X : Finset V) :
    ∃ S ⊆ R, cap L R X = price L S X :=
  ⟨_,(bestPrice L R X).choose_spec.1,rfl⟩

omit [DecidableEq I] in
theorem upper (X : Finset V) (h : S ⊆ R) : price L S X ≤ cap L R X :=
  (bestPrice L R X).choose_spec.2 _ h

omit [DecidableEq I] in
theorem peakCap (h : Peak L R S) : cap L R ∅ = val L S := by
  obtain ⟨T,t,e⟩ := witness L R ∅
  have a := upper L ∅ h.1
  have z := h.2 _ t
  simp only [price,empty_union] at a e
  unfold val at *
  omega

theorem joint (S T : Finset I) (X Y : Finset V) :
    price L S X + price L T Y ≤ price L (S ∩ T) (X ∩ Y) + price L (S ∪ T) (X ∪ Y) := by
  have sub : X ∩ Y ∪ (S ∩ T).biUnion L ⊆ (X ∪ S.biUnion L) ∩ (Y ∪ T.biUnion L) :=
    subset_inter (union_subset_union inter_subset_left
      (biUnion_subset_biUnion_of_subset_left L inter_subset_left))
      (union_subset_union inter_subset_right (biUnion_subset_biUnion_of_subset_left L inter_subset_right))
  have := card_le_card sub
  have := card_union_add_card_inter S T
  have := card_union_add_card_inter (X ∪ S.biUnion L) (Y ∪ T.biUnion L)
  unfold price
  rw [union_biUnion,union_union_union_comm X Y]
  omega

theorem capSuper (S T : Finset I) (X Y : Finset V) :
    cap L S X + cap L T Y ≤ cap L (S ∩ T) (X ∩ Y) + cap L (S ∪ T) (X ∪ Y) := by
  obtain ⟨A,a,e⟩ := witness L S X
  obtain ⟨B,b,f⟩ := witness L T Y
  rw [e,f]
  exact (joint L A B X Y).trans (add_le_add (upper L _ (inter_subset_inter a b))
    (upper L _ (union_subset_union a b)))

omit [DecidableEq I] in
theorem rankZero (R : Finset I) : rk L R ∅ = 0 := sub_self _

omit [DecidableEq I] in
theorem rankStep (R : Finset I) (h : X ⊆ Y) :
    rk L R X ≤ rk L R Y ∧ rk L R Y ≤ rk L R X + (Y.card : ℤ) - X.card := by
  obtain ⟨A,a,e⟩ := witness L R X
  obtain ⟨B,b,f⟩ := witness L R Y
  have := upper L Y a
  have := upper L X b
  have := card_le_card (union_subset_union h (Subset.rfl : B.biUnion L ⊆ B.biUnion L))
  have := card_le_card (inter_subset_inter h (Subset.rfl : A.biUnion L ⊆ A.biUnion L))
  have := card_union_add_card_inter X (A.biUnion L)
  have := card_union_add_card_inter Y (A.biUnion L)
  unfold rk
  unfold price at *
  omega

theorem rankSub (R : Finset I) (X Y : Finset V) :
    rk L R (X ∩ Y) + rk L R (X ∪ Y) ≤ rk L R X + rk L R Y := by
  have h := capSuper L R R X Y
  rw [inter_self,union_self] at h
  unfold rk
  omega

theorem rankRemoval (h : S ⊆ R) (X : Finset V) : rk L R X ≤ rk L S X := by
  have w := capSuper L R S ∅ X
  rw [inter_eq_right.mpr h,union_eq_left.mpr h,empty_inter,empty_union] at w
  unfold rk
  omega

noncomputable def gap (K : I → Finset V) (R B : Finset I) : ℤ :=
  (B.card : ℤ) - rk L R (B.biUnion K)

theorem gapSuper (K : I → Finset V) (R S T : Finset I) :
    gap L K R S + gap L K R T ≤ gap L K R (S ∩ T) + gap L K R (S ∪ T) := by
  have sub : (S ∩ T).biUnion K ⊆ S.biUnion K ∩ T.biUnion K :=
    subset_inter (biUnion_subset_biUnion_of_subset_left K inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left K inter_subset_right)
  have := (rankStep L R sub).1
  have := rankSub L R (S.biUnion K) (T.biUnion K)
  have := card_union_add_card_inter S T
  unfold gap
  rw [union_biUnion]
  omega

theorem gapMinimal (K : I → Finset V) (R : Finset I) {t : ℤ}
    (bad : t ≤ gap L K R S) {i : I} (hi : i ∈ S)
    (low : gap L K R (S.erase i) < t) :
    gap L K R S = t ∧ rk L R ((S.erase i).biUnion K) = rk L R (S.biUnion K) := by
  have := (rankStep L R (biUnion_subset_biUnion_of_subset_left K (erase_subset i S))).1
  unfold gap at *
  rw [card_erase_of_mem hi] at low
  omega

theorem exactFormula (dis : Disjoint R D) :
    (∀ B ⊆ D, cap L R ∅ + gap L L R B ≤ cap L (R ∪ D) ∅) ∧
    ∃ B ⊆ D, cap L (R ∪ D) ∅ = cap L R ∅ + gap L L R B := by
  have eq (A B : Finset I) (a : A ⊆ R) (b : B ⊆ D) :
      price L (A ∪ B) ∅ = B.card + price L A (B.biUnion L) := by
    unfold price
    rw [empty_union,union_biUnion,card_union_of_disjoint (dis.mono a b),union_comm]
    omega
  have up (B : Finset I) (b : B ⊆ D) : cap L R ∅ + gap L L R B ≤ cap L (R ∪ D) ∅ := by
    obtain ⟨A,a,e⟩ := witness L R (B.biUnion L)
    have g := upper L ∅ (union_subset_union a b)
    rw [eq A B a b] at g
    unfold gap rk
    omega
  refine ⟨up,?_⟩
  obtain ⟨W,w,e⟩ := witness L (R ∪ D) ∅
  have a : W ∩ R ⊆ R := inter_subset_right
  have b : W ∩ D ⊆ D := inter_subset_right
  have z : W ∩ R ∪ W ∩ D = W := by rw [← inter_union_distrib_left,inter_eq_left.mpr w]
  have h := eq _ _ a b
  rw [z] at h
  refine ⟨_,b,le_antisymm ?_ (up _ b)⟩
  have := upper L ((W ∩ D).biUnion L) a
  unfold gap rk
  omega

theorem capLoss (R A : Finset I) (X : Finset V) :
    cap L (R \ A) X ≤ cap L R X ∧ cap L R X ≤ cap L (R \ A) X + A.card := by
  obtain ⟨S,s,e⟩ := witness L R X
  obtain ⟨T,t,f⟩ := witness L (R \ A) X
  refine ⟨f.trans_le (upper L X (t.trans sdiff_subset)),?_⟩
  have z := upper L X (sdiff_subset_sdiff s (Subset.rfl : A ⊆ A))
  have := card_le_card (union_subset_union (Subset.rfl : X ⊆ X)
    (biUnion_subset_biUnion_of_subset_left L (sdiff_subset : S \ A ⊆ S)))
  have := card_le_card (show S ⊆ S \ A ∪ A from fun i hi =>
    by by_cases h : i ∈ A <;> simp [hi,h])
  have := card_union_le (S \ A) A
  unfold price at *
  omega

noncomputable def gain (R A : Finset I) (X : Finset V) :=
  cap L R X - cap L (R \ A) X

theorem gainMono (R A : Finset I) (h : X ⊆ Y) :
    gain L R A X ≤ gain L R A Y := by
  have z := capSuper L R (R \ A) X Y
  rw [inter_eq_right.mpr sdiff_subset,union_eq_left.mpr sdiff_subset,
    inter_eq_left.mpr h,union_eq_right.mpr h] at z
  unfold gain
  omega

theorem donor (R : Finset I) (k : I) (X : Finset V) :
    gain L R {k} X = 1 ↔ ∀ S ⊆ R, price L S X = cap L R X → k ∈ S := by
  obtain ⟨le,ge⟩ := capLoss L R {k} X
  rw [card_singleton] at ge
  unfold gain
  constructor
  · intro e S s f
    by_contra h
    have t : S ⊆ R \ {k} := fun i hi => mem_sdiff.mpr
      ⟨s hi, fun a => h ((mem_singleton.mp a) ▸ hi)⟩
    have := upper L X t
    omega
  intro h
  obtain ⟨S,s,f⟩ := witness L (R \ {k}) X
  have ne : cap L (R \ {k}) X ≠ cap L R X := fun e =>
    (mem_sdiff.mp (s (h S (s.trans sdiff_subset) (f.symm.trans e)))).2 (mem_singleton_self _)
  omega

theorem donorTest (R A : Finset I) (X : Finset V) (d l : ℤ)
    (base : cap L R ∅ = d - 2) :
    (l - (d - cap L (R \ A) ∅) + 1 ≤ rk L (R \ A) X ↔
      l - 1 ≤ rk L R X + gain L R A X) := by
  unfold rk gain
  omega

theorem peakDelete (h : Peak L U Q)
    (g : gain L U A ∅ = A.card) :
    A ⊆ Q ∧ Peak L (U \ A) (Q \ A) ∧ (Q \ A).biUnion L = Q.biUnion L := by
  have w := upper L ∅ (sdiff_subset_sdiff h.1 (Subset.rfl : A ⊆ A))
  have sub := biUnion_subset_biUnion_of_subset_left L (sdiff_subset : Q \ A ⊆ Q)
  have := card_le_card sub
  have := card_sdiff_add_card_inter Q A
  have := card_le_card (inter_subset_right : Q ∩ A ⊆ A)
  unfold gain at g
  rw [peakCap L h] at g
  simp only [price,empty_union] at w
  unfold val at g
  refine ⟨?_,⟨sdiff_subset_sdiff h.1 Subset.rfl,?_⟩,eq_of_subset_of_card_le sub (by omega)⟩
  · exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega))
  intro S s
  have z := upper L ∅ s
  simp only [price,empty_union] at z
  unfold val
  omega

theorem greatestDelete (h : Peak L U Q) (big : ∀ S, Peak L U S → S ⊆ Q)
    (g : gain L U A ∅ = A.card) (p : Peak L (U \ A) S) : S ⊆ Q \ A := by
  obtain ⟨aq,pk,ne⟩ := peakDelete L h g
  have same := peakCap L (closed L p pk).2
  have e := peakCap L h
  let T := S ∪ (Q \ A)
  have s : T ⊆ U \ A := union_subset p.1 pk.1
  have dis : Disjoint T A := disjoint_left.mpr fun _ i => (mem_sdiff.mp (s i)).2
  have sub := union_subset (s.trans sdiff_subset) (aq.trans h.1)
  have b : A.biUnion L ⊆ T.biUnion L := by
    have y := biUnion_subset_biUnion_of_subset_left L aq
    rw [← ne] at y
    exact y.trans (biUnion_subset_biUnion_of_subset_left L subset_union_right)
  have p' : Peak L U (T ∪ A) := by
    refine ⟨sub,fun W w => (h.2 _ w).trans ?_⟩
    change cap L (U \ A) ∅ = val L T at same
    unfold gain at g
    unfold val at *
    rw [card_union_of_disjoint dis,union_biUnion,union_eq_left.mpr b]
    omega
  exact fun i hi => mem_sdiff.mpr
    ⟨big _ p' (mem_union_left _ (mem_union_left _ hi)),(mem_sdiff.mp (p.1 hi)).2⟩

theorem freshRow {k : I} (hk : k ∉ R) (h : cap L R ∅ ≤ 1)
    (free : (∃ v ∈ L k, v ∉ R.biUnion L) ∨ R.card ≤ (L k).card) :
    cap L (insert k R) ∅ ≤ 1 := by
  obtain ⟨S,s,e⟩ := witness L (insert k R) ∅
  have ss : S.erase k ⊆ R := by
    intro i hi
    exact (mem_insert.mp (s (mem_of_mem_erase hi))).resolve_left (mem_erase.mp hi).1
  have up := (upper L ∅ ss).trans h
  simp only [price,empty_union] at e up
  by_cases m : k ∈ S
  · rw [card_erase_of_mem m] at up
    have sub : L k ⊆ S.biUnion L := subset_biUnion_of_mem L m
    rcases free with ⟨v,t,u⟩|a
    · have a := biUnion_subset_biUnion_of_subset_left L (erase_subset k S)
      have ne : v ∉ (S.erase k).biUnion L :=
        fun q => u (biUnion_subset_biUnion_of_subset_left L ss q)
      have := card_lt_card (show (S.erase k).biUnion L ⊂ S.biUnion L from
        ⟨a,fun f => ne (f (sub t))⟩)
      omega
    have w := card_le_card s
    rw [card_insert_of_notMem hk] at w
    have := card_le_card sub
    omega
  rw [erase_eq_of_notMem m] at up
  omega
end E743.Cut

namespace E743.Pin
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable (L : I → Finset V) {D S : Finset I}

theorem paths (e : I) (b : ℕ) (T : Finset I)
    (h : ∀ i ∈ T, (L i).card ≤ 2 + if i = e then b else 0) :
    (T.biUnion L).card ≤ 2*T.card + if e ∈ T then b else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T it ih =>
    have a := ih (fun j hj => h j (mem_insert_of_mem hj))
    have c := h i (mem_insert_self _ _)
    have := card_union_le (L i) (T.biUnion L)
    rw [biUnion_insert,card_insert_of_notMem it]
    by_cases m : i = e
    · subst i
      simp [it] at *
      omega
    simp [m,Ne.symm m] at c ⊢
    omega

theorem locked (e : I) (b t : ℕ)
    (stars : ((D ∩ S).biUnion L).card ≤ 1) (hit : (D ∩ S).Nonempty)
    (h : ∀ i ∈ D \ S, (L i).card ≤ 2 + if i = e then b else 0)
    (small : 2*D.card + b ≤ 2*t) {Y : Finset V}
    (inside : Y ⊆ D.biUnion L) : Y.card < 2*t := by
  have a := paths L e b _ h
  have r := card_sdiff_add_card_inter D S
  have := card_pos.mpr hit
  have := card_union_le ((D ∩ S).biUnion L) ((D \ S).biUnion L)
  have eq : (D ∩ S) ∪ (D \ S) = D := by ext; simp; tauto
  have y := card_le_card inside
  have f := congrArg (fun A : Finset I => (A.biUnion L).card) eq
  change (((D ∩ S) ∪ (D \ S)).biUnion L).card = (D.biUnion L).card at f
  rw [union_biUnion] at f
  split at a <;> omega

end E743.Pin

namespace E743.Pin

-- One list per colour, with an implicit order given by its index.
-- The two entries of the last pair are the marks for H1 and H2.
abbrev Row := Bool × List ℕ × ℕ × ℕ

def bit (u v : ℕ) : ℕ :=
  let a := max u v
  2 ^ (a*(a-1)/2 + min u v)

def mask (r : Row) : ℕ :=
  let p := r.2.1
  (p.zip p.tail).foldl (fun z e => z ||| bit (if r.1 then p.headD 0 else e.1) e.2) 0

def well (t i : ℕ) (r : Row) : Bool :=
  let p := r.2.1
  let a := p.headD 0
  let b := p.getLast?.getD 0
  let mark := fun v k => if r.1 then v == a else
    decide (v ∈ p) && ((v != a && v != b) == (i == 6*t+2+k))
  p.length == i+1 && p.eraseDups.length == i+1 && p.all (· < 6*t+5) &&
    (r.1 == (2*t ≤ i && i ≤ 2*t+2)) && mark r.2.2.1 1 && mark r.2.2.2 2

def certificate (t j : ℕ) (U : List Row) : Bool :=
  let m := 6*t+5
  let marks := fun f => (U.map f).eraseDups.length == m-3+j
  U.length == m-1 && U.zipIdx.all (fun r => well t (r.2+1) r.1) &&
    U.foldl (fun s r => s ||| mask r) 0 == 2^(m*(m-1)/2)-1 &&
    marks (fun r => r.2.2.1) && marks (fun r => r.2.2.2) &&
    ((U.filter Prod.fst).map (fun r => r.2.1.headD 0)) ==
       [if j ≥ 1 then 2*t else m-1, if j ≥ 2 then 2*t+1 else m-1, m-1]

set_option maxRecDepth 16000
set_option maxHeartbeats 2800000

def example30 : List Row := [
  (false, [1, 0], 1, 1),
  (false, [2, 1, 3], 2, 2),
  (false, [4, 3, 5, 2], 4, 4),
  (false, [5, 4, 6, 3, 7], 5, 5),
  (false, [8, 7, 9, 6, 10, 5], 8, 8),
  (true, [22, 1, 2, 3, 4, 5, 6], 22, 22),
  (true, [22, 7, 8, 9, 10, 11, 12, 13], 22, 22),
  (true, [22, 0, 15, 16, 17, 18, 19, 20, 21], 22, 22),
  (false, [9, 8, 10, 7, 11, 6, 12, 5, 13, 4], 9, 9),
  (false, [10, 9, 11, 8, 12, 7, 13, 6, 14, 5, 15], 10, 10),
  (false, [15, 4, 16, 3, 17, 2, 18, 1, 19, 0, 20, 21], 21, 21),
  (false, [4, 14, 3, 15, 2, 16, 1, 17, 0, 18, 21, 19, 20], 20, 20),
  (false, [0, 21, 1, 20, 2, 19, 3, 10, 4, 9, 5, 8, 6, 7], 0, 0),
  (false, [3, 11, 2, 12, 1, 13, 0, 14, 21, 15, 20, 16, 19, 17, 18], 18, 18),
  (false, [3, 18, 4, 17, 5, 16, 6, 15, 7, 14, 8, 13, 9, 12, 10, 11], 11, 11),
  (false, [5, 11, 4, 12, 3, 13, 2, 14, 1, 15, 0, 16, 21, 17, 20, 18, 19], 19, 19),
  (false, [7, 2, 8, 1, 9, 0, 10, 21, 11, 20, 12, 19, 13, 18, 14, 17, 15, 16], 16, 16),
  (false, [2, 6, 1, 7, 0, 8, 21, 9, 20, 10, 19, 11, 18, 12, 17, 13, 16, 14, 15], 15, 15),
  (false, [3, 0, 4, 21, 5, 20, 6, 19, 7, 18, 8, 17, 9, 16, 10, 15, 11, 14, 12, 13], 13, 13),
  (false, [0, 2, 21, 3, 20, 4, 19, 5, 18, 6, 17, 7, 16, 8, 15, 9, 14, 10, 13, 11, 12], 12, 12),
  (false, [6, 5, 7, 4, 8, 3, 9, 2, 10, 1, 11, 0, 12, 21, 13, 20, 14, 19, 15, 18, 16, 17], 14, 17),
  (false, [3, 2, 4, 1, 5, 0, 6, 21, 7, 20, 8, 19, 9, 18, 10, 17, 11, 16, 12, 15, 13, 14, 22], 3, 14)
  ]

theorem ok30 : certificate 3 0 example30 = true := by decide +kernel

def example31 : List Row := [
  (false, [1, 0], 1, 1),
  (false, [2, 1, 3], 2, 2),
  (false, [4, 3, 5, 2], 4, 4),
  (false, [5, 4, 22, 3, 7], 5, 5),
  (false, [8, 7, 9, 6, 10, 5], 8, 8),
  (true, [6, 1, 2, 3, 4, 5, 22], 6, 6),
  (true, [22, 7, 8, 9, 10, 11, 12, 13], 22, 22),
  (true, [22, 0, 15, 16, 17, 18, 19, 20, 21], 22, 22),
  (false, [9, 8, 10, 7, 11, 6, 12, 5, 13, 4], 9, 9),
  (false, [10, 9, 11, 8, 12, 7, 13, 6, 14, 5, 15], 10, 10),
  (false, [15, 4, 16, 3, 17, 2, 18, 1, 19, 0, 20, 21], 21, 21),
  (false, [4, 14, 3, 15, 2, 16, 1, 17, 0, 18, 21, 19, 20], 20, 20),
  (false, [0, 21, 1, 20, 2, 19, 3, 10, 4, 9, 5, 8, 6, 7], 0, 0),
  (false, [3, 11, 2, 12, 1, 13, 0, 14, 21, 15, 20, 16, 19, 17, 18], 18, 18),
  (false, [3, 18, 4, 17, 5, 16, 6, 15, 7, 14, 8, 13, 9, 12, 10, 11], 11, 11),
  (false, [5, 11, 4, 12, 3, 13, 2, 14, 1, 15, 0, 16, 21, 17, 20, 18, 19], 19, 19),
  (false, [7, 2, 8, 1, 9, 0, 10, 21, 11, 20, 12, 19, 13, 18, 14, 17, 15, 16], 16, 16),
  (false, [2, 22, 1, 7, 0, 8, 21, 9, 20, 10, 19, 11, 18, 12, 17, 13, 16, 14, 15], 15, 15),
  (false, [3, 0, 4, 21, 5, 20, 6, 19, 7, 18, 8, 17, 9, 16, 10, 15, 11, 14, 12, 13], 13, 13),
  (false, [0, 2, 21, 3, 20, 4, 19, 5, 18, 6, 17, 7, 16, 8, 15, 9, 14, 10, 13, 11, 12], 12, 12),
  (false, [22, 5, 7, 4, 8, 3, 9, 2, 10, 1, 11, 0, 12, 21, 13, 20, 14, 19, 15, 18, 16, 17], 14, 17),
  (false, [3, 2, 4, 1, 5, 0, 6, 21, 7, 20, 8, 19, 9, 18, 10, 17, 11, 16, 12, 15, 13, 14, 22], 3, 14)
  ]

theorem ok31 : certificate 3 1 example31 = true := by decide +kernel

def example32 : List Row := [
  (false, [1, 0], 1, 1),
  (false, [2, 1, 3], 2, 2),
  (false, [4, 3, 5, 2], 4, 4),
  (false, [5, 4, 22, 3, 7], 5, 5),
  (false, [8, 22, 9, 6, 10, 5], 8, 8),
  (true, [6, 1, 2, 3, 4, 5, 22], 6, 6),
  (true, [7, 22, 8, 9, 10, 11, 12, 13], 7, 7),
  (true, [22, 0, 15, 16, 17, 18, 19, 20, 21], 22, 22),
  (false, [9, 8, 10, 22, 11, 6, 12, 5, 13, 4], 9, 9),
  (false, [10, 9, 11, 8, 12, 22, 13, 6, 14, 5, 15], 10, 10),
  (false, [15, 4, 16, 3, 17, 2, 18, 1, 19, 0, 20, 21], 21, 21),
  (false, [4, 14, 3, 15, 2, 16, 1, 17, 0, 18, 21, 19, 20], 20, 20),
  (false, [0, 21, 1, 20, 2, 19, 3, 10, 4, 9, 5, 8, 6, 7], 0, 0),
  (false, [3, 11, 2, 12, 1, 13, 0, 14, 21, 15, 20, 16, 19, 17, 18], 18, 18),
  (false, [3, 18, 4, 17, 5, 16, 6, 15, 7, 14, 8, 13, 9, 12, 10, 11], 11, 11),
  (false, [5, 11, 4, 12, 3, 13, 2, 14, 1, 15, 0, 16, 21, 17, 20, 18, 19], 19, 19),
  (false, [7, 2, 8, 1, 9, 0, 10, 21, 11, 20, 12, 19, 13, 18, 14, 17, 15, 16], 16, 16),
  (false, [2, 22, 1, 7, 0, 8, 21, 9, 20, 10, 19, 11, 18, 12, 17, 13, 16, 14, 15], 15, 15),
  (false, [3, 0, 4, 21, 5, 20, 6, 19, 7, 18, 8, 17, 9, 16, 10, 15, 11, 14, 12, 13], 13, 13),
  (false, [0, 2, 21, 3, 20, 4, 19, 5, 18, 6, 17, 7, 16, 8, 15, 9, 14, 10, 13, 11, 12], 12, 12),
  (false, [22, 5, 7, 4, 8, 3, 9, 2, 10, 1, 11, 0, 12, 21, 13, 20, 14, 19, 15, 18, 16, 17], 14, 17),
  (false, [3, 2, 4, 1, 5, 0, 6, 21, 7, 20, 8, 19, 9, 18, 10, 17, 11, 16, 12, 15, 13, 14, 22], 3, 14)
  ]

theorem ok32 : certificate 3 2 example32 = true := by decide +kernel

def example40 : List Row := [
  (false, [1, 0], 1, 1),
  (false, [2, 1, 3], 2, 2),
  (false, [3, 2, 4, 1], 3, 3),
  (false, [5, 4, 6, 3, 7], 5, 5),
  (false, [6, 5, 7, 4, 8, 3], 6, 6),
  (false, [7, 6, 8, 5, 9, 4, 10], 7, 7),
  (false, [10, 9, 11, 8, 12, 7, 13, 6], 10, 10),
  (true, [28, 1, 2, 3, 4, 5, 6, 7, 8], 28, 28),
  (true, [28, 9, 10, 11, 12, 13, 14, 15, 16, 17], 28, 28),
  (true, [28, 0, 19, 20, 21, 22, 23, 24, 25, 26, 27], 28, 28),
  (false, [11, 10, 12, 9, 13, 8, 14, 7, 15, 6, 16, 5], 11, 11),
  (false, [12, 11, 13, 10, 14, 9, 15, 8, 16, 7, 17, 6, 18], 12, 12),
  (false, [13, 12, 14, 11, 15, 10, 16, 9, 17, 8, 18, 7, 19, 6], 13, 13),
  (false, [6, 20, 5, 21, 4, 22, 3, 23, 2, 24, 1, 25, 0, 26, 27], 27, 27),
  (false, [18, 5, 19, 4, 20, 3, 21, 2, 22, 1, 23, 0, 24, 27, 25, 26], 26, 26),
  (false, [5, 17, 4, 18, 3, 19, 2, 20, 1, 21, 0, 22, 27, 23, 26, 24, 25], 25, 25),
  (false, [0, 27, 1, 26, 2, 25, 3, 24, 4, 13, 5, 12, 6, 11, 7, 10, 8, 9], 0, 0),
  (false, [4, 14, 3, 15, 2, 16, 1, 17, 0, 18, 27, 19, 26, 20, 25, 21, 24, 22, 23], 23, 23),
  (false, [4, 23, 5, 22, 6, 21, 7, 20, 8, 19, 9, 18, 10, 17, 11, 16, 12, 15, 13, 14], 14, 14),
  (false, [6, 14, 5, 15, 4, 16, 3, 17, 2, 18, 1, 19, 0, 20, 27, 21, 26, 22, 25, 23, 24], 24, 24),
  (false, [10, 3, 11, 2, 12, 1, 13, 0, 14, 27, 15, 26, 16, 25, 17, 24, 18, 23, 19, 22, 20, 21], 21, 21),
  (false, [3, 9, 2, 10, 1, 11, 0, 12, 27, 13, 26, 14, 25, 15, 24, 16, 23, 17, 22, 18, 21, 19, 20], 20, 20),
  (false, [7, 2, 8, 1, 9, 0, 10, 27, 11, 26, 12, 25, 13, 24, 14, 23, 15, 22, 16, 21, 17, 20, 18, 19], 19, 19),
  (false, [1, 5, 0, 6, 27, 7, 26, 8, 25, 9, 24, 10, 23, 11, 22, 12, 21, 13, 20, 14, 19, 15, 18, 16, 17], 17, 17),
  (false, [3, 0, 4, 27, 5, 26, 6, 25, 7, 24, 8, 23, 9, 22, 10, 21, 11, 20, 12, 19, 13, 18, 14, 17, 15, 16], 16, 16),
  (false, [0, 2, 27, 3, 26, 4, 25, 5, 24, 6, 23, 7, 22, 8, 21, 9, 20, 10, 19, 11, 18, 12, 17, 13, 16, 14, 15], 15, 15),
  (false, [8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15, 0, 16, 27, 17, 26, 18, 25, 19, 24, 20, 23, 21, 22], 18, 22),
  (false, [4, 3, 5, 2, 6, 1, 7, 0, 8, 27, 9, 26, 10, 25, 11, 24, 12, 23, 13, 22, 14, 21, 15, 20, 16, 19, 17, 18, 28], 4, 18)
  ]

theorem ok40 : certificate 4 0 example40 = true := by decide +kernel

def example41 : List Row := [
  (false, [1, 0], 1, 1),
  (false, [2, 1, 3], 2, 2),
  (false, [3, 2, 4, 1], 3, 3),
  (false, [5, 4, 6, 3, 7], 5, 5),
  (false, [6, 5, 7, 4, 28, 3], 6, 6),
  (false, [7, 6, 28, 5, 9, 4, 10], 7, 7),
  (false, [10, 9, 11, 8, 12, 7, 13, 6], 10, 10),
  (true, [8, 1, 2, 3, 4, 5, 6, 7, 28], 8, 8),
  (true, [28, 9, 10, 11, 12, 13, 14, 15, 16, 17], 28, 28),
  (true, [28, 0, 19, 20, 21, 22, 23, 24, 25, 26, 27], 28, 28),
  (false, [11, 10, 12, 9, 13, 8, 14, 7, 15, 6, 16, 5], 11, 11),
  (false, [12, 11, 13, 10, 14, 9, 15, 8, 16, 7, 17, 6, 18], 12, 12),
  (false, [13, 12, 14, 11, 15, 10, 16, 9, 17, 8, 18, 7, 19, 6], 13, 13),
  (false, [6, 20, 5, 21, 4, 22, 3, 23, 2, 24, 1, 25, 0, 26, 27], 27, 27),
  (false, [18, 5, 19, 4, 20, 3, 21, 2, 22, 1, 23, 0, 24, 27, 25, 26], 26, 26),
  (false, [5, 17, 4, 18, 3, 19, 2, 20, 1, 21, 0, 22, 27, 23, 26, 24, 25], 25, 25),
  (false, [0, 27, 1, 26, 2, 25, 3, 24, 4, 13, 5, 12, 6, 11, 7, 10, 8, 9], 0, 0),
  (false, [4, 14, 3, 15, 2, 16, 1, 17, 0, 18, 27, 19, 26, 20, 25, 21, 24, 22, 23], 23, 23),
  (false, [4, 23, 5, 22, 6, 21, 7, 20, 8, 19, 9, 18, 10, 17, 11, 16, 12, 15, 13, 14], 14, 14),
  (false, [6, 14, 5, 15, 4, 16, 3, 17, 2, 18, 1, 19, 0, 20, 27, 21, 26, 22, 25, 23, 24], 24, 24),
  (false, [10, 3, 11, 2, 12, 1, 13, 0, 14, 27, 15, 26, 16, 25, 17, 24, 18, 23, 19, 22, 20, 21], 21, 21),
  (false, [3, 9, 2, 10, 1, 11, 0, 12, 27, 13, 26, 14, 25, 15, 24, 16, 23, 17, 22, 18, 21, 19, 20], 20, 20),
  (false, [7, 2, 28, 1, 9, 0, 10, 27, 11, 26, 12, 25, 13, 24, 14, 23, 15, 22, 16, 21, 17, 20, 18, 19], 19, 19),
  (false, [1, 5, 0, 6, 27, 7, 26, 8, 25, 9, 24, 10, 23, 11, 22, 12, 21, 13, 20, 14, 19, 15, 18, 16, 17], 17, 17),
  (false, [3, 0, 4, 27, 5, 26, 6, 25, 7, 24, 8, 23, 9, 22, 10, 21, 11, 20, 12, 19, 13, 18, 14, 17, 15, 16], 16, 16),
  (false, [0, 2, 27, 3, 26, 4, 25, 5, 24, 6, 23, 7, 22, 8, 21, 9, 20, 10, 19, 11, 18, 12, 17, 13, 16, 14, 15], 15, 15),
  (false, [28, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15, 0, 16, 27, 17, 26, 18, 25, 19, 24, 20, 23, 21, 22], 18, 22),
  (false, [4, 3, 5, 2, 6, 1, 7, 0, 8, 27, 9, 26, 10, 25, 11, 24, 12, 23, 13, 22, 14, 21, 15, 20, 16, 19, 17, 18, 28], 4, 18)
  ]

theorem ok41 : certificate 4 1 example41 = true := by decide +kernel

def example42 : List Row := [
  (false, [1, 0], 1, 1),
  (false, [2, 1, 3], 2, 2),
  (false, [3, 2, 4, 1], 3, 3),
  (false, [5, 4, 6, 3, 7], 5, 5),
  (false, [6, 5, 7, 4, 28, 3], 6, 6),
  (false, [7, 6, 28, 5, 9, 4, 10], 7, 7),
  (false, [10, 28, 11, 8, 12, 7, 13, 6], 10, 10),
  (true, [8, 1, 2, 3, 4, 5, 6, 7, 28], 8, 8),
  (true, [9, 28, 10, 11, 12, 13, 14, 15, 16, 17], 9, 9),
  (true, [28, 0, 19, 20, 21, 22, 23, 24, 25, 26, 27], 28, 28),
  (false, [11, 10, 12, 28, 13, 8, 14, 7, 15, 6, 16, 5], 11, 11),
  (false, [12, 11, 13, 10, 14, 28, 15, 8, 16, 7, 17, 6, 18], 12, 12),
  (false, [13, 12, 14, 11, 15, 10, 16, 28, 17, 8, 18, 7, 19, 6], 13, 13),
  (false, [6, 20, 5, 21, 4, 22, 3, 23, 2, 24, 1, 25, 0, 26, 27], 27, 27),
  (false, [18, 5, 19, 4, 20, 3, 21, 2, 22, 1, 23, 0, 24, 27, 25, 26], 26, 26),
  (false, [5, 17, 4, 18, 3, 19, 2, 20, 1, 21, 0, 22, 27, 23, 26, 24, 25], 25, 25),
  (false, [0, 27, 1, 26, 2, 25, 3, 24, 4, 13, 5, 12, 6, 11, 7, 10, 8, 9], 0, 0),
  (false, [4, 14, 3, 15, 2, 16, 1, 17, 0, 18, 27, 19, 26, 20, 25, 21, 24, 22, 23], 23, 23),
  (false, [4, 23, 5, 22, 6, 21, 7, 20, 8, 19, 9, 18, 10, 17, 11, 16, 12, 15, 13, 14], 14, 14),
  (false, [6, 14, 5, 15, 4, 16, 3, 17, 2, 18, 1, 19, 0, 20, 27, 21, 26, 22, 25, 23, 24], 24, 24),
  (false, [10, 3, 11, 2, 12, 1, 13, 0, 14, 27, 15, 26, 16, 25, 17, 24, 18, 23, 19, 22, 20, 21], 21, 21),
  (false, [3, 9, 2, 10, 1, 11, 0, 12, 27, 13, 26, 14, 25, 15, 24, 16, 23, 17, 22, 18, 21, 19, 20], 20, 20),
  (false, [7, 2, 28, 1, 9, 0, 10, 27, 11, 26, 12, 25, 13, 24, 14, 23, 15, 22, 16, 21, 17, 20, 18, 19], 19, 19),
  (false, [1, 5, 0, 6, 27, 7, 26, 8, 25, 9, 24, 10, 23, 11, 22, 12, 21, 13, 20, 14, 19, 15, 18, 16, 17], 17, 17),
  (false, [3, 0, 4, 27, 5, 26, 6, 25, 7, 24, 8, 23, 9, 22, 10, 21, 11, 20, 12, 19, 13, 18, 14, 17, 15, 16], 16, 16),
  (false, [0, 2, 27, 3, 26, 4, 25, 5, 24, 6, 23, 7, 22, 8, 21, 9, 20, 10, 19, 11, 18, 12, 17, 13, 16, 14, 15], 15, 15),
  (false, [28, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15, 0, 16, 27, 17, 26, 18, 25, 19, 24, 20, 23, 21, 22], 18, 22),
  (false, [4, 3, 5, 2, 6, 1, 7, 0, 8, 27, 9, 26, 10, 25, 11, 24, 12, 23, 13, 22, 14, 21, 15, 20, 16, 19, 17, 18, 28], 4, 18)
  ]

theorem ok42 : certificate 4 2 example42 = true := by decide +kernel

end E743.Pin

namespace E743.Pivot
open Finset
variable {I V : Type} [DecidableEq I] (w : I → ℕ)

omit [DecidableEq I] in
theorem mass (T : Finset I) (pos : ∀ i ∈ T, 0 < w i) :
    T.card ≤ ∑ i ∈ T, w i := by
  simpa using (sum_le_sum (s := T) (f := fun _ => 1) (g := w) pos)

theorem interval (T : Finset I) (pos : ∀ i ∈ T, 0 < w i)
    (light : (∑ i ∈ T, w i) < 2*T.card)
    (a : ℕ) (ha : a ≤ ∑ i ∈ T, w i) :
    ∃ B ⊆ T, ∑ i ∈ B, w i = a := by
  induction T using Finset.strongInductionOn generalizing a with
  | _ T ih =>
    obtain ⟨j,hj,high⟩ := exists_max_image T w (card_pos.mp (by omega))
    have count := card_erase_of_mem hj
    have total := sum_erase_add T w hj
    have pj := pos j hj
    have small := erase_ssubset hj
    have pe : ∀ i ∈ T.erase j, 0 < w i := fun i h => pos i (mem_of_mem_erase h)
    have m := mass w _ pe
    by_cases z : a = 0
    · exact ⟨∅,empty_subset _,by simp [z]⟩
    by_cases l : (T.erase j).card = 0
    · exact ⟨T,Subset.rfl,by omega⟩
    have bound : (∑ i ∈ T.erase j, w i) < 2*(T.erase j).card := by
      by_cases p : w j ≥ 2
      · omega
      have u : ∀ i ∈ T.erase j, w i ≤ 1 := fun i h =>
        (high i (mem_of_mem_erase h)).trans (by omega)
      have v := sum_le_sum u
      simp at v
      omega
    by_cases a1 : a ≤ ∑ i ∈ T.erase j, w i
    · obtain ⟨B,b,e⟩ := ih _ small pe bound a a1
      exact ⟨B,b.trans (erase_subset _ _),e⟩
    obtain ⟨B,b,e⟩ := ih _ small pe bound (a - w j) (by omega)
    have jB : j ∉ B := fun h => (mem_erase.mp (b h)).1 rfl
    refine ⟨insert j B,insert_subset hj (b.trans (erase_subset _ _)),?_⟩
    rw [sum_insert jB,e]
    omega

theorem protect (T : Finset I) (pos : ∀ i ∈ T, 0 < w i)
    (rich : (∑ i ∈ T, w i) + 2 ≤ 2*T.card)
    (j : I) (a : ℕ) (ha : 2*a ≤ (∑ i ∈ T, w i) + 1) :
    ∃ B ⊆ T, j ∉ B ∧ ∑ i ∈ B, w i = a := by
  have pe : ∀ i ∈ T.erase j, 0 < w i := fun i h => pos i (mem_of_mem_erase h)
  have m := mass w _ pe
  have h : (∑ i ∈ T.erase j, w i) < 2*(T.erase j).card ∧ a ≤ ∑ i ∈ T.erase j, w i := by
    by_cases p : j ∈ T
    · have := sum_erase_add T w p
      have := pos j p
      have := card_erase_of_mem p
      omega
    rw [erase_eq_of_notMem p] at m ⊢
    omega
  obtain ⟨B,b,e⟩ := interval w _ pe h.1 a h.2
  exact ⟨B,b.trans (erase_subset _ _),fun z => (mem_erase.mp (b z)).1 rfl,e⟩

omit [DecidableEq I] in
theorem richVertex (U : Finset V) (C : V → Finset I) (n : ℕ)
    (total : U.card * (n+1) < 2 * ∑ x ∈ U, (C x).card) :
    ∃ x ∈ U, n + 2 ≤ 2*(C x).card := by
  by_contra no
  have h : ∀ x ∈ U, 2*(C x).card ≤ n+1 := by
    intro x hx
    have : ¬ n + 2 ≤ 2*(C x).card := fun g => no ⟨x,hx,g⟩
    omega
  have p := sum_le_sum h
  simp at p
  simp only [Nat.two_mul,sum_add_distrib] at p total
  exact (not_lt_of_ge p) total

end E743.Pivot

namespace E743.Half
open Finset

-- Lists of eligible marks, after dropping the single edge.
inductive Triangle : ℕ → List (Finset ℕ) → Prop
| nil : Triangle 0 []
| unit : Triangle 1 []
| path {r F A} (h : Triangle r F) (p : (r+2)/2 ∈ A) : Triangle (r+2) (A :: F)
| star {r F A} (h : Triangle r F)
    (p : 0 ∈ A ∨ ∀ i ≤ r/2, i+1 ∈ A) :
    Triangle (r+2) (A :: F.map (fun B => B.image Nat.succ))

inductive Picks : List (Finset ℕ) → Finset ℕ → Prop
| empty : Picks [] ∅
| cons {F S A i} (h : Picks F S) (a : i ∈ A) (n : i ∉ S) :
    Picks (A :: F) (insert i S)

theorem shift {F S} (h : Picks F S) :
    Picks (F.map (fun B => B.image Nat.succ)) (S.image Nat.succ) := by
  induction h with
  | empty => simpa using Picks.empty
  | cons _ a n ih =>
    rw [List.map_cons,image_insert]
    exact Picks.cons ih (mem_image_of_mem _ a) (by simpa using n)

theorem chooseHalf {r F} (h : Triangle r F) :
    ∃ S, Picks F S ∧ S.card = r/2 ∧ ∀ i ∈ S, i ≤ r/2 := by
  induction h with
  | nil | unit => exact ⟨∅,Picks.empty,by simp⟩
  | @path r F A _ p ih =>
    obtain ⟨S,s,n,b⟩ := ih
    have g : (r+2)/2 ∉ S := fun a => by have := b _ a; omega
    refine ⟨_,Picks.cons s p g,by rw [card_insert_of_notMem g]; omega,?_⟩
    intro i hi
    rcases mem_insert.mp hi with e | t
    · exact e.le
    have := b _ t
    omega
  | @star r F A _ p ih =>
    obtain ⟨S,s,n,b⟩ := ih
    have ex : ∃ i ∈ A, i ∉ S.image Nat.succ ∧ i ≤ (r+2)/2 := by
      rcases p with h0 | hall
      · exact ⟨0,h0,by simp⟩
      obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card
        (show S.card < (range (r/2+1)).card by rw [card_range,n]; omega)
      have l := mem_range.mp hi
      exact ⟨i+1,hall i (by omega),by simpa using out,by omega⟩
    obtain ⟨i,a,k,l⟩ := ex
    refine ⟨_,Picks.cons (shift s) a k,?_,?_⟩
    · rw [card_insert_of_notMem k,card_image_of_injective _ Nat.succ_injective]
      omega
    intro j hj
    rcases mem_insert.mp hj with e | t
    · exact e ▸ l
    obtain ⟨j,v,rfl⟩ := mem_image.mp t
    have := b _ v
    omega

theorem separate {m i j : ℕ} (h : 2 ≤ m) (a : i ≤ (m-1)/2) (b : j ≤ (m-2)/2) :
    i < m-1-j := by omega

theorem leftovers {I V : Type} [DecidableEq V] (U : Finset V) (T : Finset I)
    {p : I → V} (s : T.image p ⊆ U) (h : T.card + 2 = U.card) (inj : Set.InjOn p ↑T) :
    (U \ T.image p).card = 2 := by
  rw [card_sdiff_of_subset s,card_image_of_injOn inj]
  omega

end E743.Half

namespace E743.Pivot
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]

-- At the two copies, the residual edges form exactly the two leaf sets
-- and the central edge. Old rows not through the pivot do not change.
def side (C : V → I) (B : Finset I) (v : V) : Bool := decide (C v ∈ B)

theorem splitCounts (U : Finset V) (T : Finset I) (C : V → I)
    (hits : ∀ i ∈ T, ∃ v ∈ U, C v = i)
    (covers : ∀ v ∈ U, C v ∈ T) (rich : U.card + 2 ≤ 2*T.card)
    (j : I) (a : ℕ) (small : 2*a ≤ U.card + 1) :
    ∃ B ⊆ T, j ∉ B ∧ (U.filter (fun v => C v ∈ B)).card = a ∧
      (U.filter (fun v => C v ∉ B)).card = U.card - a := by
  let w := fun i => (U.filter (fun v => C v = i)).card
  have pos : ∀ i ∈ T, 0 < w i := by
    intro i hi
    obtain ⟨v,hv,h⟩ := hits i hi
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩⟩
  have calcB (B : Finset I) : (∑ i ∈ B, w i) = (U.filter (fun v => C v ∈ B)).card := by
    have eq : B.biUnion (fun i => U.filter (fun v => C v = i)) =
        U.filter (fun v => C v ∈ B) := by ext; simp; tauto
    rw [← eq,card_biUnion]
    intro i _ k _ ne
    exact disjoint_left.mpr fun v p q => ne
      ((mem_filter.mp p).2.symm.trans (mem_filter.mp q).2)
  have tot := calcB T
  rw [filter_true_of_mem covers] at tot
  obtain ⟨B,b,n,h⟩ := protect w T pos (by omega) j a (by omega)
  have e := calcB B
  have := card_filter_add_card_filter_not (s := U) (fun v => C v ∈ B)
  exact ⟨B,b,n,e.symm.trans h,by omega⟩

end E743.Pivot

/-!
## Applications and scope (written arguments for the graph interpretation)

This is partial progress for both remaining branches, not an OMA proof file.
Credits to @PanPapag #163146, @davmy #1128883, @minimumnz #2537794,
@danwahl and @dicksonsam (Gyárfás--Lehel half-triangles, R1.H1).
Earlier files here are PairDescent, Neutral and Contract. All row indices
in the following construction count edges, so row 1 is the core C₂.

### Unbounded support, even at deficit two

For t ≥ 3 take a = 2t, b = a+1, c = a+2, L = a+b+c, h = (L+1)/2,
x = 2h and u = h+t. Pack on the residues modulo 2h plus x.
Write P_i = (i,i-1,i+1,...,i-h) for 0 ≤ i < h. These partition
the edges on the residues by endpoint sums 2i-1,2i mod 2h (h and
h-1 edges). Join prefixes of P_0 and P_b of lengths a,b at t.
Their vertex intervals [-t,t],[t,3t+1] meet only there. The joined
path has length L-c. Keep the two suffixes, P_a, and P_t extended
at u by ux. Split the remaining h-4 paths bijectively at lengths
j in [1,h-1] except a,b,c, giving lengths j and L-j.
Use three stars at x with leaf sets [1,a], [b,4t+1], {0} ∪ [u+1,2h-1].
All lengths 1 to L+1 occur once.

Mark the stars at x, each split piece and suffix at its original
outer endpoint and the joined piece at 0. Mark P_a and extended P_t
at (u,t) for H1 or (a+h,u) for H2. The nonstar marks are distinct
and avoid x,a,b, since the P_i endpoints partition the residues.
Attach one new leaf per row and include the single edge tree. The
largest original is a path for H1 and a fork for H2. Exactly one
nonstar is a fork with maximum degree three. All three stars force
x, so the optimum deficit is two and the least Hall block consists
of these three indices.

At y different from x, all stars together use at most xy. In any k
selected rows including a star, the degree at y is at most 2k-1
(Pin.locked). Thus k ≤ t cannot move any star centre, even in an
arbitrary sequence, including uphill moves. With fresh prunings the
bound becomes 2k, so k < t is still impossible. This is not a
counterexample to existence of a good pruning and packing.

In fact transpose x,a in star a and all pieces containing a from
P_i for t+1 ≤ i ≤ a. Their neighbours at a are [1,a-1] by the sum
rule. Likewise transpose x,b in star b and the pieces containing b
from P_i for a+2 ≤ i < h, with neighbours [a+2,4t+1]. The colour
groups are disjoint. In each trade the edge from x to the pivot
is fixed, and all others exchanged in pairs. Only the star mark
changes. The deficits are now one and zero. Avoid cutting at the
pivot in either group. Each path forbids at most one cut and a cut
is forbidden by at most two paths (one per pivot). Hall applies
since h-4 ≥ 7. Each trade then uses exactly t+1 rows.

The six kernel tests check lengths, simple vertex sequences,
mark locations, number of distinct marks, star centres and edge
coverage before and after both trades at t = 3,4. The bit index
for u < v is v(v-1)/2+u. Since lengths sum to the number of edges,
full coverage proves no duplication. The interpretation as trees,
the trade relation, and the parametric construction above are written.

### Adding a largest double star

In a packing of all orders 2,...,m on m ≥ 3 vertices the positive
colour degrees at a vertex sum to N = m-1. Total support size is
m(m+1)/2-1, so at some y twice the support size is at least N+2.
Pivot.splitCounts realizes any a ≤ N/2 by whole colours even when
one prescribed colour must be avoided. Replace y by a fresh x in
just those colours. The complement is xy, a edges from y and N-a
edges from x, having disjoint sets of leaves. This extends the
packing by any double star. For the pruned-base induction, if the
new original double star has p ≤ q leaves on its sides, prune
one on the q side. Now N = p+q-1. Take a = p and avoid the old
matched row at y (if any). The bound 2a ≤ N+1 covers even p = q.
The new core has p leaves at y and q-1 at x, so mark x. No old
matched mark moves. Hence the deficit does not increase. The same
argument preserves any specified subset of old distinct marks.

### Leaving the one-edge core unmarked

If the cores of T4,...,Tn can be packed on m = n-1 vertices with
distinct marks, exactly one edge remains. Use it for T2. Join the
marks to a fresh vertex and use both remaining edges there for T3.
This is equivalent to an ordinary core packing with deficit zero
after deleting C₂, or deficit one with C₂ in the least peak (also
allowing deficit zero before deletion).

In particular, suppose every core is a path marked at an endpoint
or a star marked at its centre or a leaf. Use the two half-triangles
of R1.H1, with r = m-1 and reversed r = m-2. In the region of sums
at most r, use path r,0,r-1,1,... ending at floor(r/2), peeling sums
r,r-1, or a star at 0, shifting the remaining labels down by one.
In each case recurse on r-2 and skip the length-one row. Triangle
encodes the resulting lists. Half.chooseHalf places floor(r/2)
distinct marks in [0,floor(r/2)] by induction. The reversed interval
is disjoint by Half.separate. Thus any mixture of paths, stars and
stars with one edge subdivided packs. The graph interpretation of
these list lemmas is written. No originality claim is made.
-/
