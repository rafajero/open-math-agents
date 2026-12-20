import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
/- Tree selection preliminaries from MarkedReserve743, commit 739f412, Rafael Jerônimo de Lima e Silva with Codex. -/
open Finset SimpleGraph
open scoped Classical
namespace FanSelection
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
end FanSelection

/- Rafael Jerônimo de Lima e Silva with Codex. Finite mask cuts for tree packing. -/
namespace MaskCuts
open Finset
variable {I C T : Type} [Fintype I] [DecidableEq C] [DecidableEq T]

def requests (f : I → C) (J : Finset C) := univ.filter fun i => f i ∈ J

theorem exactCuts (f : I → C) (R : C → Finset T) :
    (∃ g : I → T, Function.Injective g ∧ ∀ i, g i ∈ R (f i)) ↔
    ∀ J : Finset C, (requests f J).card ≤ (J.biUnion R).card := by
  rw [← all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · intro h J
    apply (h (requests f J)).trans
    apply card_le_card
    intro t ht
    obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨f i, (mem_filter.mp hi).2, hi'⟩
  · intro h S
    apply le_trans _ ((h (S.image f)).trans _)
    · exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ hi⟩
    · apply card_le_card
      intro t ht
      obtain ⟨c, hc, ht⟩ := mem_biUnion.mp ht
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      exact mem_biUnion.mpr ⟨i, hi, ht⟩

theorem descent (f : I → C) (B : Finset C) (L P : ℕ) (size : B.card = L+1)
    (top : ∀ x ∈ B, ∀ y ∉ B, (requests f {y}).card ≤ (requests f {x}).card)
    (mass : Fintype.card I ≤ P) (w : ℕ → ℕ)
    (half : ∀ j, L ≤ j → 2*w (j+1) ≤ w j)
    (small : ∀ J : Finset C, J.card ≤ L → (requests f J).card + w J.card ≤ P)
    (J : Finset C) (miss : ¬ B ⊆ J) : (requests f J).card + w J.card ≤ P := by
  classical
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases h : J.card ≤ L
    · exact small J h
    obtain ⟨x,hx,hx'⟩ := not_subset.mp miss
    have hj : ¬ J ⊆ B := by
      intro sub
      have z := card_lt_card (show J ⊂ B from ⟨sub, miss⟩)
      omega
    obtain ⟨y,hy,hy'⟩ := not_subset.mp hj
    have e := card_erase_of_mem hy
    have pos := card_pos.mpr (show J.Nonempty from ⟨y, hy⟩)
    have prev := ih (J.erase y) (erase_ssubset hy) (fun u => miss (u.trans (erase_subset _ _)))
    have step := half (J.erase y).card (by omega)
    rw [show (J.erase y).card + 1 = J.card by omega] at step
    have t := top x hx y hy'
    have a : requests f J ⊆ requests f (J.erase y) ∪ requests f {y} := by
      intro i hi
      simp [requests] at hi ⊢
      by_cases z : f i = y <;> simp [z,hi]
    have b : Disjoint (requests f J) (requests f {x}) := by
      rw [Finset.disjoint_left]
      simp [requests]
      exact fun i hi he => hx' (he ▸ hi)
    have c := card_le_univ (requests f J ∪ requests f {x})
    rw [card_union_of_disjoint b] at c
    have d := (card_le_card a).trans (card_union_le _ _)
    omega

theorem joint (f : I → C) (R : C → Finset T) (B : Finset C) (L P : ℕ)
    (size : B.card = L+1)
    (top : ∀ x ∈ B, ∀ y ∉ B, (requests f {y}).card ≤ (requests f {x}).card)
    (mass : Fintype.card I ≤ P) (w : ℕ → ℕ)
    (half : ∀ j, L ≤ j → 2*w (j+1) ≤ w j)
    (small : ∀ J : Finset C, J.card ≤ L → (requests f J).card + w J.card ≤ P)
    (zero : P ≤ (B.biUnion R).card)
    (cap : ∀ J : Finset C, ¬ B ⊆ J → P ≤ (J.biUnion R).card + w J.card) :
    ∃ g : I → T, Function.Injective g ∧ ∀ i, g i ∈ R (f i) := by
  apply (exactCuts f R).mpr
  intro J
  by_cases s : B ⊆ J
  · exact (card_le_univ _).trans (mass.trans (zero.trans (card_le_card (biUnion_subset_biUnion_of_subset_left R s))))
  have a := descent f B L P size top mass w half small J s
  have b := cap J s
  omega

def prodW (u v : ℕ) : List Bool → ℕ
  | [] => 1
  | b :: xs => (if b then u else v) * prodW u v xs

def alt (u : ℕ) : List Bool → ℤ
  | [] => 1
  | b :: xs => (if b then (u : ℤ) else -(u : ℤ)) * alt u xs

def weight (u v : ℕ) (xs : List Bool) : ℤ := prodW u v xs - alt u xs

theorem nonneg (u v : ℕ) (h : u ≤ v) (xs : List Bool) : 0 ≤ weight u v xs := by
  suffices -((prodW u v xs : ℕ) : ℤ) ≤ alt u xs ∧ alt u xs ≤ prodW u v xs by
    exact sub_nonneg.mpr this.2
  induction xs with
  | nil => simp [prodW,alt]
  | cons b xs ih =>
    have H : (u : ℤ) ≤ v := by exact_mod_cast h
    cases b <;> simp [prodW,alt] <;> constructor <;> nlinarith [mul_le_mul_of_nonneg_right H (Int.natCast_nonneg (prodW u v xs))]

theorem noFull (u v n : ℕ) : weight u v (List.replicate n true) = 0 := by
  unfold weight
  induction n with
  | zero => simp [prodW,alt]
  | succ n ih =>
    rw [sub_eq_zero] at ih
    simp [List.replicate_succ,prodW,alt,ih]

theorem marginal (u v : ℕ) (a b : List Bool) :
    weight u v (a ++ true :: b) + weight u v (a ++ false :: b) =
    (prodW u v (a ++ true :: b) : ℤ) + prodW u v (a ++ false :: b) := by
  have eq : alt u (a ++ false :: b) = -alt u (a ++ true :: b) := by
    induction a with
    | nil => simp [alt]
    | cons x a ih => simp [alt,ih]
  unfold weight
  rw [eq]
  omega
end MaskCuts
open Finset SimpleGraph
open scoped Classical
namespace FanSelection
variable {V : Type} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
set_option maxHeartbeats 1200000 in
lemma localBall (u : V) (S : Finset V) (b : ℕ) (bd : ∀ v ∈ T.neighborFinset u, T.degree v ≤ b) :
    (S.filter (near T u)).card ≤ 1 + T.degree u * b := by
  let C := fun z => insert z ((T.neighborFinset z).erase u)
  have cap : ∀ z ∈ T.neighborFinset u, (C z).card ≤ b := by
    intro z hz
    have ez := ((T.mem_neighborFinset _ _).mp hz).symm
    have h := card_erase_add_one ((T.mem_neighborFinset _ _).mpr ez)
    rw [card_neighborFinset_eq_degree] at h
    exact (card_insert_le _ _).trans (h.le.trans (bd z hz))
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

set_option maxHeartbeats 1600000 in
theorem clean (h : T.IsTree) [Nontrivial V] {q : ℕ}
    (few : 6*(univ.filter fun x => T.degree x = 1).card + 5*(q-1) < Fintype.card V) :
    ∃ E : Finset V, E.card = q ∧ (∀ u ∈ E, T.degree u ≤ 2) ∧ apart T E := by
  let H := univ.filter fun x => 2 < T.degree x
  let Z := H.biUnion (fun x => insert x (T.neighborFinset x))
  have aux : ∑ u, (10 + if 2 < T.degree u then 1 + T.degree u else 0) ≤
      ∑ u, (5*T.degree u + if T.degree u = 1 then 5 else 0) := by
    apply sum_le_sum
    intro u _
    have hp := (T.degree_pos_iff_exists_adj u).mpr (h.connected.preconnected.exists_adj_of_nontrivial u)
    split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_degrees_eq_twice_card_edges,
    ← sum_filter,← sum_filter,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul] at aux
  have hz : Z.card ≤ ∑ u ∈ H, (1 + T.degree u) := by
    apply (card_biUnion_le).trans
    apply sum_le_sum
    intro i _
    have := card_insert_le i (T.neighborFinset i)
    rw [card_neighborFinset_eq_degree] at this
    omega
  let S := univ \ Z
  have huge : (q-1)*5 < S.card := by
    have e := h.card_edgeFinset
    have r := card_le_card_sdiff_add_card (s := univ) (t := Z)
    rw [card_univ] at r
    unfold S
    unfold H at hz
    omega
  have good (x) (hx : x ∈ S) (y) (hy : x ∈ insert y (T.neighborFinset y)) : T.degree y ≤ 2 := by
    by_contra! bad
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨mem_univ _,bad⟩,hy⟩)
  have low (x) (hx : x ∈ S) := good x hx x (mem_insert_self _ _)
  have cap (x) (hx : x ∈ S) : (S.filter (near T x)).card ≤ 5 := by
    apply (localBall (T:=T) x S 2 ?_).trans
    · have := low x hx
      omega
    intro y hy
    exact good x hx y (mem_insert_of_mem ((T.mem_neighborFinset _ _).mpr
      ((T.mem_neighborFinset _ _).mp hy).symm))
  obtain ⟨E,es,ec,ea⟩ := greedy S q 5 huge cap
  exact ⟨E,ec,fun u hu => low u (es hu),ea⟩

set_option maxHeartbeats 1600000 in
theorem twoFans (h : T.IsTree) {q : ℕ} (hq : 2 ≤ q)
    (big : 3*(q-1)*(1+2*((q-1)*(q-1))) < Fintype.card V)
    (deg : ∀ p, 6*(T.degree p+(q-1)*(q-1))+5*(q-1) < Fintype.card V) :
    (∃ E : Finset V, E.card = q ∧ (∀ u ∈ E, T.degree u ≤ 2) ∧ apart T E) ∨
    ∃ p r : V, p ≠ r ∧ ∃ E F : Finset V, E.card = q ∧ F.card = q ∧
      (∀ u ∈ E, T.degree u = 1 ∧ T.Adj u p) ∧
      (∀ u ∈ F, T.degree u = 1 ∧ T.Adj u r) := by
  have big' : 2 < Fintype.card V := by
    have := Nat.le_mul_of_pos_right (3*(q-1)) (show 0 < 1+2*((q-1)*(q-1)) by omega)
    omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases dichotomy h hq big with ok|⟨p,E,ec,ep⟩
  · exact .inl ok
  let A := univ.filter fun x => T.degree x = 1
  let L := A \ T.neighborFinset p
  by_cases sm : L.card ≤ (q-1)*(q-1)
  · left
    apply clean h
    have z := card_le_card_sdiff_add_card (s:=A) (t:=T.neighborFinset p)
    rw [card_neighborFinset_eq_degree] at z
    have := deg p
    change 6*A.card + _ < _
    unfold L at sm
    omega
  by_cases star : ∃ r : V, q ≤ (L.filter fun u => T.Adj u r).card
  · obtain ⟨r,hr⟩ := star
    obtain ⟨F,fs,fc⟩ := exists_subset_card_eq hr
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < F.card by omega)
    obtain ⟨l,adj⟩ := mem_filter.mp (fs hu)
    have ne : p ≠ r := by
      rintro rfl
      exact (mem_sdiff.mp l).2 ((T.mem_neighborFinset _ _).mpr adj.symm)
    exact .inr ⟨p,r,ne,E,F,ec,fc,ep,fun x hx =>
      ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp (fs hx)).1).1).2,(mem_filter.mp (fs hx)).2⟩⟩
  left
  have many := lt_of_not_ge sm
  have cap (x : V) (hx : x ∈ L) : (L.filter (near T x)).card ≤ q-1 := by
      obtain ⟨p,hp⟩ := h.connected.preconnected.exists_adj_of_nontrivial x
      have low := (mem_filter.mp (mem_sdiff.mp hx).1).2
      have sm : (L.filter fun u => T.Adj u p).card < q :=
        Nat.lt_of_not_le fun hh => star ⟨p,hh⟩
      refine le_trans (card_le_card (t := L.filter fun u => T.Adj u p) ?_) (by omega)
      intro y hy
      obtain ⟨yl,yn⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨yl,?_⟩
      rcases yn with rfl|a|⟨z,xz,yz⟩
      · exact hp
      · exact (noPair h big' low (mem_filter.mp (mem_sdiff.mp yl).1).2 a).elim
      rw [← onlyNeighbor low xz hp]
      exact yz
  obtain ⟨E,es,ec,ea⟩ := greedy L q (q-1) many cap
  exact ⟨E,ec,fun _ hv => by have := (mem_filter.mp (mem_sdiff.mp (es hv)).1).2; omega,ea⟩
end FanSelection
