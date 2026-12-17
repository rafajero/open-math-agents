import CommonCovers
import ErdosDisp
import ModuleTest
import Kempe
import Mathlib.Combinatorics.SimpleGraph.Paths
/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


/-- DR02 with an arbitrary, possibly nonuniform, incidence total. -/
def budget (t l u p : ℤ) := (t - 2*p - 1)*l + p*(p+1)*u
def penalty (p e : ℤ) := (e-p)*(e-(p+1))

theorem penaltyPos (e p : ℤ) : 0 ≤ penalty p e := by
  unfold penalty
  by_cases a : e ≤ p
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact mul_nonneg (by omega) (by omega)

theorem penaltyZero (e p : ℤ) : penalty p e = 0 ↔ e = p ∨ e = p+1 := by
  unfold penalty
  rw [mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem penaltyGap (e p : ℤ) (a : e ≠ p) (b : e ≠ p+1) : 2 ≤ penalty p e := by
  unfold penalty
  by_cases i : e < p
  · nlinarith [show e ≤ p-1 by omega]
  nlinarith [show p+2 ≤ e by omega]

theorem optimum {u l t : ℤ} (a : p*u ≤ l) (b : l ≤ (p+1)*u) (q : ℤ) :
    budget t l u p ≤ budget t l u q := by
  unfold budget
  by_cases i : q ≤ p
  · by_cases h : q = p
    · subst q;exact le_rfl
    have j : 0 ≤ 2*l-(p+q+1)*u := by nlinarith [show q+1 ≤ p by omega]
    nlinarith [mul_nonneg (sub_nonneg.mpr i) j]
  have j : 0 ≤ (p+q+1)*u-2*l := by nlinarith [show p+1 ≤ q by omega]
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge i)) j]

theorem best {u l t : ℤ} (h : 0 < u) (q : ℤ) :
    budget t l u (l/u) ≤ budget t l u q := by
  have j := Int.emod_add_mul_ediv l u
  have v := Int.emod_nonneg l h.ne'
  have w := Int.emod_lt_of_pos l h
  exact optimum (by nlinarith) (by nlinarith) q

/-- Two fixed selections sharing a common envelope. -/
theorem bid (a b g p : ℤ) (pos : 1 ≤ p) (i : a ≤ g) (j : b ≤ g) (v : g ≤ a+b) :
    (g-a)+(g-b) ≤ penalty p a + a*(g-a) + (penalty p b + b*(g-b)) := by
  have ga := penaltyPos g p
  unfold penalty at ga ⊢
  by_cases h : g ≤ 2*p
  · nlinarith [mul_nonneg (show 0 ≤ 2*p-g by omega) (show 0 ≤ 2*g-a-b by omega),
      ga]
  nlinarith [sq_nonneg (g-p-1),mul_nonneg (show 0 ≤ g-2*p by omega)
    (show 0 ≤ a+b-g by omega),show 1 ≤ p*p by nlinarith]


#print axioms penaltyPos
#print axioms penaltyZero
#print axioms penaltyGap
#print axioms optimum
#print axioms best
#print axioms bid
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


/-- A row may be compared against a larger envelope in another row. -/
def across (I : Finset α) (A B : α → Finset β) : ℤ :=
  ∑ i ∈ I, ∑ j ∈ I, ((A i \ B j).card : ℤ)

def mass (I : Finset α) (A : α → Finset β) : ℤ := ∑ i ∈ I, ((A i).card : ℤ)

theorem columns (I : Finset α) (sub : ∀ i ∈ I, A₀ i ⊆ U₀) :
    (∑ x ∈ U₀, loadAt I A₀ x) = mass I A₀ := by
  unfold loadAt mass
  simp_rw [← sum_boole (R:=ℤ)]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have k : U₀.filter (fun x => x ∈ A₀ i) = A₀ i := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun a => ⟨sub _ hi a,a⟩⟩
  rw [sum_boole,k]

theorem horizontal (I : Finset α) (sub : ∀ i ∈ I, A₀ i ⊆ U₀) (B : α → Finset β) :
    across I A₀ B = ∑ x ∈ U₀, loadAt I A₀ x * ((I.card : ℤ) - loadAt I B x) := by
  have hs : across I A₀ B = ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ U₀,
      if x ∈ A₀ i then (if x ∈ B j then 0 else (1:ℤ)) else 0 := by
    refine sum_congr rfl fun i a => sum_congr rfl fun j _ => ?_
    have v : U₀.filter (fun x => x ∈ A₀ i ∧ x ∉ B j) = A₀ i \ B j := by
      ext x
      simp only [mem_filter,mem_sdiff]
      exact ⟨And.right,fun l => ⟨sub _ a l.1,l⟩⟩
    rw [← v,← sum_boole]
    refine sum_congr rfl fun x _ => ?_
    by_cases k : x ∈ A₀ i <;> by_cases l : x ∈ B j <;> simp [k,l]
  rw [hs,sum_comm_cycle]
  refine sum_congr rfl fun x _ => ?_
  have h : (∑ j ∈ I, if x ∈ B j then 0 else (1:ℤ)) =
      (I.card : ℤ) - loadAt I B x := by
    simp_rw [← ite_not (x ∈ B _)]
    rw [sum_boole,loadAt]
    have := card_filter_add_card_filter_not (s := I) (fun i => x ∈ B i)
    omega
  simp_rw [sum_ite_irrel,h,sum_const_zero]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

def loss (p a g : ℤ) := penalty p a + a*(g-a)

theorem account (I : Finset α) (sub : ∀ i ∈ I, A₀ i ⊆ U₀) (B : α → Finset β) (p : ℤ) :
    budget I.card (mass I A₀) U₀.card p - across I A₀ B =
      ∑ x ∈ U₀, loss p (loadAt I A₀ x) (loadAt I B x) := by
  have e (x : β) : loss p (loadAt I A₀ x) (loadAt I B x) =
      (((I.card : ℤ)-2*p-1)*loadAt I A₀ x + p*(p+1)) -
        loadAt I A₀ x * ((I.card : ℤ) - loadAt I B x) := by
    unfold loss penalty
    grind
  simp_rw [e]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,columns I sub,sum_const,nsmul_eq_mul,
    horizontal I sub B]
  unfold budget
  grind


#print axioms columns
#print axioms horizontal
#print axioms account
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


def joinedRows (A B : α → Finset β) (i : α) := A i ∪ B i

theorem monotoneLoad (s : ∀ i ∈ I₀, A₀ i ⊆ B₀ i) (x : β) :
    loadAt I₀ A₀ x ≤ loadAt I₀ B₀ x := by
  unfold loadAt
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨j,m⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨j,s i j m⟩

theorem joinLoad (I : Finset α) (A B : α → Finset β) (x : β) :
    loadAt I (joinedRows A B) x ≤ loadAt I A x + loadAt I B x := by
  classical
  have e : (I.filter fun i => x ∈ joinedRows A B i) =
      (I.filter fun i => x ∈ A i) ∪ (I.filter fun i => x ∈ B i) := by
    ext i
    simp only [mem_filter,mem_union,joinedRows]
    tauto
  unfold loadAt
  rw [e,← Int.natCast_add]
  exact Int.ofNat_le.mpr (card_union_le _ _)

theorem pairLoss (pos : 1 ≤ p) (I : Finset α) (A B : α → Finset β) (x : β) :
    let g := loadAt I (joinedRows A B) x
    let a := loadAt I A x
    let b := loadAt I B x
    (g-a)+(g-b) ≤ loss p a g + loss p b g :=
  bid _ _ _ p pos (monotoneLoad (fun _ _ => subset_union_left) x)
    (monotoneLoad (fun _ _ => subset_union_right) x) (joinLoad I A B x)

theorem paired (pos : 1 ≤ p) (sub : ∀ i ∈ I₀, A₀ i ⊆ U₀) (sub' : ∀ i ∈ I₀, B₀ i ⊆ U₀)
    (same : mass I₀ A₀ = mass I₀ B₀)
    (l : r ≤ across I₀ A₀ (joinedRows A₀ B₀))
    (l' : r ≤ across I₀ B₀ (joinedRows A₀ B₀)) :
    r + (mass I₀ (joinedRows A₀ B₀) - mass I₀ A₀) ≤
      budget I₀.card (mass I₀ A₀) U₀.card p := by
  have j : ∀ i ∈ I₀, joinedRows A₀ B₀ i ⊆ U₀ :=
    fun i hi => union_subset (sub i hi) (sub' i hi)
  have w := sum_le_sum (s:=U₀) fun x _ => pairLoss pos I₀ A₀ B₀ x
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,columns _ j,
    columns _ sub,columns _ sub',← account _ sub,← account _ sub',← same] at w
  omega


#print axioms monotoneLoad
#print axioms joinLoad
#print axioms pairLoss
#print axioms paired
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


def need (L : Finset (Finset V)) : ℤ :=
  ∑ Q ∈ L, ∑ T ∈ L, ((T \ Q).card : ℤ)

def top (L : Finset (Finset V)) (U : Finset V) (n : ℕ) (p : ℤ) :=
  budget L.card ((L.card : ℤ)*n) U.card p

def omitCore (F : Finset V → Finset V) (D : Finset V) (Q : Finset V) := F Q \ D

/-- Only individual distance screens. Even an envelope made from other
choices in the same rows is allowed in the second argument of across. -/
structure Screen (W : Finset V) (L : Finset (Finset V)) (U : Finset V)
    (F : Finset V → Finset V) (n : ℕ) : Prop where
  size : ∀ Q ∈ L, (F Q).card = n
  sub : ∀ Q ∈ L, F Q ⊆ U
  inP : ∀ Q ∈ L, F Q ⊆ common G W Q
  test : ∀ Q ∈ L, ∀ T ∈ L, (T \ Q).card ≤ (F Q \ common G W T).card

theorem screenOf (tri : ∀ Q ∈ L, Q ∈ triangles G W)
    (pk : ∀ Q ∈ L, F Q ∈ feasible G W Q) (fixed : ∀ Q ∈ L, D ⊆ F Q)
    (sub : ∀ Q ∈ L, F Q \ D ⊆ U) :
    Screen G W L U (omitCore F D) (5-D.card) := by
  refine ⟨?_,sub,?_,?_⟩
  · intro Q q
    obtain ⟨g,w⟩ := witnessOf G (pk Q q)
    rw [omitCore,card_sdiff_of_subset (fixed _ q),w.count]
  · intro Q q
    obtain ⟨g,w⟩ := witnessOf G (pk Q q)
    exact sdiff_subset.trans w.inside
  intro Q q T t
  obtain ⟨g,w⟩ := witnessOf G (pk Q q)
  obtain ⟨v,a⟩ := witnessOf G (pk T t)
  apply (costDistances G (costOfWitness G w) w.count T (tri T t)).trans
  apply card_le_card
  intro x i
  obtain ⟨j,k⟩ := mem_sdiff.mp i
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨j,fun l => k (a.inside (fixed T t l))⟩,k⟩

theorem screenMass (s : Screen G W L U F n) : mass L F = (L.card : ℤ)*n := by
  unfold mass
  rw [sum_congr rfl (g:=fun _ => (n:ℤ)) (fun Q q => by rw [s.size Q q]),
    sum_const,nsmul_eq_mul]

theorem below (s : Screen G W L U F n) (v : ∀ T ∈ L, Y₀ T ⊆ common G W T) :
    need L ≤ across L F Y₀ := by
  refine sum_le_sum fun Q q => sum_le_sum fun T t => Int.ofNat_le.mpr ?_
  exact (s.test Q q T t).trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) (v T t)))

theorem double (s : Screen G W L U F n) (v : Screen G W L U F' n) (pos : 1 ≤ p) :
    need L + (mass L (joinedRows F F') - (L.card : ℤ)*n) ≤ top L U n p := by
  have k (T) (t : T ∈ L) : joinedRows F F' T ⊆ common G W T :=
    union_subset (s.inP T t) (v.inP T t)
  have l := paired pos s.sub v.sub ((screenMass G s).trans (screenMass G v).symm)
    (below G s k) (below G v k)
  rw [screenMass G s] at l
  exact l


#print axioms screenOf
#print axioms screenMass
#print axioms below
#print axioms double
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


def drift (L : Finset (Finset V)) (U : Finset V) (F : Finset V → Finset V)
    (p : ℤ) := ∑ x ∈ U, penalty p (loadAt L F x)

theorem exactSlack (s : Screen G W L U F n) (p : ℤ) :
    top L U n p - need L = drift L U F p + (across L F F - need L) := by
  have a := account L s.sub F p
  rw [screenMass G s] at a
  simp only [loss,sub_self,mul_zero,add_zero] at a
  unfold top drift
  omega

theorem edgeSlack (s : Screen G W L U F n) (a : Q ∈ L) (b : T ∈ L) :
    ((T \ Q).card : ℤ) ≤ diff F Q T :=
  Int.ofNat_le.mpr ((s.test Q a T b).trans
    (card_le_card (sdiff_subset_sdiff (Subset.refl _) (s.inP T b))))

theorem sharp (s : Screen G W L U F n) (p : ℤ) :
    need L ≤ top L U n p ∧
    (need L = top L U n p ↔
      (∀ Q ∈ L, ∀ T ∈ L, diff F Q T = ((T \ Q).card : ℤ)) ∧
      ∀ x ∈ U, loadAt L F x = p ∨ loadAt L F x = p+1) := by
  have lo := below G s s.inP
  have d : 0 ≤ drift L U F p := sum_nonneg fun _ _ => penaltyPos _ _
  have e := exactSlack G s p
  have l : need L = across L F F ↔
      ∀ Q ∈ L, ∀ T ∈ L, diff F Q T = ((T \ Q).card : ℤ) := by
    unfold need across
    change _ = (∑ i ∈ L, ∑ j ∈ L, diff F i j) ↔ _
    rw [sum_eq_sum_iff_of_le (fun _ i => sum_le_sum (fun _ j => edgeSlack G s i j))]
    apply forall_congr'
    intro Q
    apply forall_congr'
    intro i
    rw [sum_eq_sum_iff_of_le (fun _ j => edgeSlack G s i j)]
    exact forall_congr' fun _ => forall_congr' fun _ => eq_comm
  have eq : drift L U F p = 0 ↔ ∀ x ∈ U, loadAt L F x = p ∨ loadAt L F x = p+1 := by
    unfold drift
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => penaltyPos _ _)]
    simp_rw [penaltyZero]
  rw [← l,← eq]
  omega

theorem near (s : Screen G W L U F n) (p : ℤ) :
    let bad := U.filter fun x => loadAt L F x ≠ p ∧ loadAt L F x ≠ p+1
    2*(bad.card : ℤ) + (across L F F - need L) ≤ top L U n p - need L := by
  intro bad
  rw [exactSlack G s]
  refine add_le_add ?_ le_rfl
  have l : (∑ _x ∈ bad, (2:ℤ)) ≤ ∑ x ∈ bad, penalty p (loadAt L F x) := by
    exact sum_le_sum fun _ i => penaltyGap _ _ (mem_filter.mp i).2.1 (mem_filter.mp i).2.2
  rw [sum_const,nsmul_eq_mul,mul_comm] at l
  exact l.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => penaltyPos _ _))


#print axioms exactSlack
#print axioms edgeSlack
#print axioms sharp
#print axioms near
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


def Twice (W : Finset V) (L : Finset (Finset V)) (h : V)
    (F F' : Finset V → Finset V) : Prop :=
  ∀ Q ∈ L, F Q ∈ pins G W Q h ∧ F' Q ∈ pins G W Q h ∧
    (2 ≤ (pins G W Q h).card → F Q ≠ F' Q)

theorem chooseTwice (ok : Ready G W h L) :
    ∃ F F', Twice G W L h F F' := by
  classical
  have k (Q) (q : Q ∈ L) : ∃ B C, B ∈ pins G W Q h ∧ C ∈ pins G W Q h ∧
      (2 ≤ (pins G W Q h).card → B ≠ C) := by
    by_cases w : 2 ≤ (pins G W Q h).card
    · obtain ⟨B,i,C,j,v⟩ := one_lt_card.mp w
      exact ⟨B,C,i,j,fun _ => v⟩
    obtain ⟨B,i⟩ := ok _ q
    exact ⟨B,B,i,i,fun l => (w l).elim⟩
  choose! F F' m using k
  exact ⟨F,F',m⟩

omit [Fintype V] in
theorem recover (d : D ⊆ A) (l : D ⊆ B) (eq : A \ D = B \ D) : A = B := by
  calc
    A = (A \ D) ∪ D := (sdiff_union_of_subset d).symm
    _ = B := by rw [eq,sdiff_union_of_subset l]

theorem countTwice (s : Screen G W J U (omitCore F D) n)
    (v : Screen G W J U (omitCore F' D) n) (a : Twice G W L h F F')
    (j : J ⊆ L) (d : ∀ Q ∈ J, D ⊆ F Q ∧ D ⊆ F' Q) :
    ((multiple G W h J).card : ℤ) ≤
      mass J (joinedRows (omitCore F D) (omitCore F' D)) - (J.card : ℤ)*n := by
  let A := omitCore F D
  let B := omitCore F' D
  have b (Q) (i : Q ∈ J) :
      (if 2 ≤ (pins G W Q h).card then (1:ℤ) else 0) ≤
        ((joinedRows A B Q).card : ℤ) - n := by
    have k : A Q ⊆ joinedRows A B Q := subset_union_left
    have l := card_le_card k
    have x : (A Q).card = n := s.size Q i
    have y : (B Q).card = n := v.size Q i
    split
    · rename_i m
      by_contra! z
      have r := eq_of_subset_of_card_le k (by omega)
      have o : B Q ⊆ joinedRows A B Q := subset_union_right
      have t := eq_of_subset_of_card_le o (by omega)
      exact (a _ (j i)).2.2 m (recover (d Q i).1 (d Q i).2 (r.trans t.symm))
    omega
  have k := sum_le_sum b
  rw [sum_boole,sum_sub_distrib,sum_const,nsmul_eq_mul] at k
  exact k

theorem fullBound (tri : ∀ Q ∈ L, Q ∈ triangles G W)
    (a : Twice G W L h F F') (j : J ⊆ L)
    (d : ∀ Q ∈ J, D ⊆ F Q ∧ D ⊆ F' Q)
    (u : ∀ Q ∈ J, F Q \ D ⊆ U ∧ F' Q \ D ⊆ U) (pos : 1 ≤ p) :
    need J + (multiple G W h J).card ≤ top J U (5-D.card) p := by
  have t := fun Q (i : Q ∈ J) => tri Q (j i)
  have s := screenOf G t (fun Q i => (mem_filter.mp (a Q (j i)).1).1)
    (fun Q i => (d Q i).1) (fun Q i => (u Q i).1)
  have v := screenOf G t (fun Q i => (mem_filter.mp (a Q (j i)).2.1).1)
    (fun Q i => (d Q i).2) (fun Q i => (u Q i).2)
  exact (add_le_add le_rfl (countTwice G s v a j d)).trans (double G s v pos)


#print axioms chooseTwice
#print axioms recover
#print axioms countTwice
#print axioms fullBound
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


/-- Complete all four triples in both orientations, then check the
distance of the whole five-set. This does not query the exact list of Q. -/
noncomputable def blocks (W : Finset V) (h b u : V) (f : V → Fin 5)
    (S : Finset (Fin 5)) (L : Finset (Finset V)) (Q : Finset V) := by
  classical
  let J := powersetCard 3 (region G W h L)
  exact (powersetCard 4 ((common G W Q).erase h)).filter fun A =>
    powersetCard 3 A ⊆ pruned G W h b u f S J Q ∩ pruned G W h u b f S J Q ∧
    Distances G W Q (insert h A)

noncomputable def domain (W : Finset V) (h b u : V) (f : V → Fin 5)
    (S : Finset (Fin 5)) (L J : Finset (Finset V)) :=
  J.biUnion fun Q => (blocks G W h b u f S L Q).biUnion id

variable (d : Scene G W h b u f S L)
include d

theorem complete (q : Q ∈ L) (p : B ∈ pins G W Q h) :
    B.erase h ∈ blocks G W h b u f S L Q := by
  classical
  let J := powersetCard 3 (region G W h L)
  obtain ⟨o,n⟩ := wing G q p
  obtain ⟨i,l⟩ := mem_filter.mp p
  obtain ⟨g,w⟩ := witnessOf G i
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase h w.inside,n⟩,?_,?_⟩
  · intro A a
    obtain ⟨k,v⟩ := mem_powersetCard.mp a
    have j : A ∈ part J h B := mem_inter.mpr ⟨mem_powersetCard.mpr ⟨k.trans o,v⟩,a⟩
    have r := partRow G q p j
    exact mem_inter.mpr ⟨filtered G d (Subset.refl _) r,filtered G (pivot G d) (Subset.refl _) r⟩
  rw [insert_erase l]
  exact costDistances G (costOfWitness G w) w.count

theorem domainSub (j : J ⊆ L) (q : Q ∈ J) (p : B ∈ pins G W Q h) :
    B \ {h} ⊆ domain G W h b u f S L J := by
  intro x i
  exact mem_biUnion.mpr ⟨Q,q,mem_biUnion.mpr ⟨_,complete G d (j q) p,
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp i).2 (mem_singleton.mpr e),(mem_sdiff.mp i).1⟩⟩⟩

omit d in
theorem upperDomain : domain G W h b u f S L J ⊆ region G W h J := by
  classical
  intro x i
  obtain ⟨Q,q,m⟩ := mem_biUnion.mp i
  obtain ⟨A,a,r⟩ := mem_biUnion.mp m
  exact mem_biUnion.mpr ⟨Q,q,(mem_powersetCard.mp (mem_filter.mp a).1).1 r⟩

theorem coherent (ok : Ready G W h L) :
    ∃ F F', Twice G W L h F F' ∧ ∀ J ⊆ L, ∀ p : ℤ, 1 ≤ p →
      need J + (multiple G W h J).card ≤ top J (domain G W h b u f S L J) 4 p := by
  obtain ⟨F,F',a⟩ := chooseTwice G ok
  refine ⟨F,F',a,fun J j p i => ?_⟩
  have t := fun Q (m : Q ∈ L) => (triangleMem G).mpr (d.sd Q m).1
  have l := fullBound G (D:={h}) t a j
    (fun Q q => ⟨singleton_subset_iff.mpr (mem_filter.mp (a Q (j q)).1).2,
      singleton_subset_iff.mpr (mem_filter.mp (a Q (j q)).2.1).2⟩)
    (fun Q q => ⟨domainSub G d j q (a Q (j q)).1,domainSub G d j q (a Q (j q)).2.1⟩) i
  exact l


#print axioms complete
#print axioms domainSub
#print axioms upperDomain
#print axioms coherent
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


/-- Extra incidences in the ambient neighbourhood are charged
even if they never occur in another selected pin. -/
theorem lossNonneg {a g : ℤ} (p : ℤ) (v : 0 ≤ a) (m : a ≤ g) :
    0 ≤ loss p a g :=
  add_nonneg (penaltyPos a p) (mul_nonneg v (sub_nonneg.mpr m))

theorem costly {a g : ℤ} (p : ℤ) (ha : 0 ≤ a) (m : a < g) :
    p ≤ loss p a g := by
  unfold loss penalty
  nlinarith [sq_nonneg (a-p),mul_nonneg ha (show 0 ≤ g-1-a by omega)]

theorem smallSlack (s : Screen G W L U F n) (p : ℤ)
    (m : ∀ Q ∈ L, F Q ⊆ Y₀ Q) :
    let holes := U.filter fun x => loadAt L F x < loadAt L Y₀ x
    p * holes.card + (across L F Y₀ - need L) ≤ top L U n p - need L := by
  intro holes
  have l := account L s.sub Y₀ p
  rw [screenMass G s] at l
  have step : (∑ _x ∈ holes, p) ≤ ∑ x ∈ U, loss p (loadAt L F x) (loadAt L Y₀ x) := by
    refine le_trans (sum_le_sum (s:=holes) (g:=fun x => loss p (loadAt L F x) (loadAt L Y₀ x))
      fun x i => costly p (Int.natCast_nonneg _) (mem_filter.mp i).2) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
      lossNonneg p (Int.natCast_nonneg _) (monotoneLoad m x)
  rw [sum_const,nsmul_eq_mul,mul_comm,← l] at step
  unfold top
  omega

theorem saturated (s : Screen G W L U F n) (p : ℤ) (pos : 1 ≤ p)
    (low : top L U n p - need L < p) (q : Q ∈ L) :
    F Q = U ∩ common G W Q := by
  let Y := common G W
  have m : ∀ Q ∈ L, F Q ⊆ Y Q := s.inP
  have v : ∀ Q ∈ L, Y Q ⊆ common G W Q := fun _ _ => Subset.refl _
  have k := smallSlack G s p m
  let H := U.filter fun x => loadAt L F x < loadAt L Y x
  change p * (H.card : ℤ) + _ ≤ _ at k
  apply Subset.antisymm (subset_inter (s.sub _ q) (s.inP _ q))
  intro x i
  obtain ⟨j,a⟩ := mem_inter.mp i
  by_contra no
  have strict : (L.filter fun T => x ∈ F T) ⊂ (L.filter fun T => x ∈ Y T) := by
    refine ⟨fun T l => mem_filter.mpr ⟨(mem_filter.mp l).1,
      m _ (mem_filter.mp l).1 (mem_filter.mp l).2⟩,?_⟩
    intro l
    exact no (mem_filter.mp (l (mem_filter.mpr ⟨q,a⟩))).2
  have w : x ∈ H := mem_filter.mpr ⟨j,Int.ofNat_lt.mpr (card_lt_card strict)⟩
  have h := Int.ofNat_le.mpr (card_pos.mpr ⟨x,w⟩)
  have c := below G s v
  have r : (1:ℤ) ≤ H.card := h
  nlinarith


#print axioms lossNonneg
#print axioms costly
#print axioms smallSlack
#print axioms saturated
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


variable (d : Scene G W h b u f S L)
include d
theorem asScreen (j : J ⊆ L) (pk : ∀ Q ∈ L, F Q ∈ pins G W Q h) :
    Screen G W J (domain G W h b u f S L J) (omitCore F {h}) 4 :=
  screenOf G (D:={h}) (fun Q q => (triangleMem G).mpr (d.sd Q (j q)).1)
    (fun Q q => (mem_filter.mp (pk Q (j q))).1)
    (fun Q q => singleton_subset_iff.mpr (mem_filter.mp (pk Q (j q))).2)
    (fun _ q => domainSub G d j q (pk _ (j q)))

theorem rigid (j : J ⊆ L) (pos : 1 ≤ p)
    (low : top J (domain G W h b u f S L J) 4 p - need J < p)
    (q : Q ∈ J) (ok : Ready G W h L) (i : B ∈ pins G W Q h) :
    B \ {h} = domain G W h b u f S L J ∩ common G W Q := by
  classical
  obtain ⟨F,F',a⟩ := chooseTwice G ok
  let H := Function.update F Q B
  have pk : ∀ T ∈ L, H T ∈ pins G W T h := by
    intro T t
    by_cases e : T = Q
    · subst T
      simpa only [H,Function.update_self] using i
    simpa only [H,Function.update_of_ne e] using (a _ t).1
  have z := saturated G (asScreen G d j pk) p pos low q
  simpa only [omitCore,H,Function.update_self] using z

theorem noSecond (j : J ⊆ L) (pos : 1 ≤ p)
    (low : top J (domain G W h b u f S L J) 4 p - need J < p)
    (ok : Ready G W h L) : multiple G W h J = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro Q i
  obtain ⟨q,m⟩ := mem_filter.mp i
  obtain ⟨B,b,C,c,ne⟩ := one_lt_card.mp m
  exact ne (recover (singleton_subset_iff.mpr (mem_filter.mp b).2)
    (singleton_subset_iff.mpr (mem_filter.mp c).2)
    ((rigid G d j pos low q ok b).trans (rigid G d j pos low q ok c).symm))

theorem fixedPalette (rank : rk G W = 8) (j : J ⊆ L) (pos : 1 ≤ p)
    (low : top J (domain G W h b u f S L J) 4 p - need J < p)
    (ok : Ready G W h L) (q : Q ∈ J) (i : B ∈ pins G W Q h) :
    Frozen G W Q h B := by
  have z := noSecond G d j pos low ok
  have l : ¬ 2 ≤ (pins G W Q h).card := by
    intro m
    have k : Q ∈ multiple G W h J := mem_filter.mpr ⟨q,m⟩
    rw [z] at k
    exact notMem_empty _ k
  exact fixed G rank d.cap (d.sd Q (j q)).1
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr i) (by rw [card_singleton];omega)).symm


#print axioms asScreen
#print axioms rigid
#print axioms noSecond
#print axioms fixedPalette
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


variable (d : Scene G W h b u f S L)
include d

/-- Projection alone. Once complete blocks have passed the distance
test, dispersion cannot eliminate any combination of them. -/
theorem blockScreen (j : J ⊆ L)
    (pk : ∀ Q ∈ L, F Q ∈ blocks G W h b u f S L Q) :
    Screen G W J (domain G W h b u f S L J) F 4 := by
  classical
  have sub (Q) (q : Q ∈ J) := mem_powersetCard.mp (mem_filter.mp (pk Q (j q))).1
  refine ⟨fun Q q => (sub Q q).2,?_,fun Q q => (sub Q q).1.trans (erase_subset _ _),?_⟩
  · exact fun Q q x i => mem_biUnion.mpr ⟨Q,q,mem_biUnion.mpr ⟨F Q,pk Q (j q),i⟩⟩
  intro Q q T t
  have w := (mem_filter.mp (pk Q (j q))).2.2 T ((triangleMem G).mpr (d.sd T (j t)).1)
  refine w.trans (card_le_card ?_)
  intro x i
  obtain ⟨l,k⟩ := mem_sdiff.mp i
  refine mem_sdiff.mpr ⟨?_,k⟩
  rcases mem_insert.mp l with e|e
  · exact (k (e.symm ▸ anchorMem G d (j t))).elim
  exact e

theorem independent :
    (∀ Q ∈ L, (blocks G W h b u f S L Q).Nonempty) ↔
    ∃ F, (∀ Q ∈ L, F Q ∈ blocks G W h b u f S L Q) ∧
      ∀ J ⊆ L, (∀ p : ℤ, need J ≤ top J (domain G W h b u f S L J) 4 p) ∧
        ∀ F', (∀ Q ∈ L, F' Q ∈ blocks G W h b u f S L Q) → ∀ p : ℤ, 1 ≤ p →
          need J + (mass J (joinedRows F F') - (J.card : ℤ)*4) ≤
            top J (domain G W h b u f S L J) 4 p := by
  classical
  constructor
  · intro ok
    choose! F a using (fun Q q => show ∃ B, B ∈ blocks G W h b u f S L Q from ok Q q)
    exact ⟨F,a,fun J j => ⟨fun p => (sharp G (blockScreen G d j a) p).1,
      fun _ b _ pos => double G (blockScreen G d j a) (blockScreen G d j b) pos⟩⟩
  rintro ⟨F,i,_⟩
  exact fun _ t => ⟨_,i _ t⟩

/-- In a small-slack subfamily, the surplus fibre is explicit,
so the universal endpoint test can be run without a colouring. -/
theorem unavoidable (rank : rk G W = 8) (j : J ⊆ L) (pos : 1 ≤ p)
    (low : top J (domain G W h b u f S L J) 4 p - need J < p)
    (ok : Ready G W h L) (q : Q ∈ J) :
    Pass G W Q (common G W Q \ domain G W h b u f S L J) := by
  obtain ⟨B,pin⟩ := ok Q (j q)
  obtain ⟨a,l⟩ := mem_filter.mp pin
  obtain ⟨g,w⟩ := witnessOf G a
  have pg : Paint G W Q g := ⟨w.proper,w.size.le⟩
  have fr := fixedPalette G d rank j pos low ok q pin
  have z := rigid G d j pos low q ok pin
  apply testMono G rank (d.sd Q (j q)).1 d.cap pg (w.inside l) sdiff_subset
  · intro x i
    obtain ⟨u,v⟩ := mem_sdiff.mp i
    by_cases k : x = h
    · rw [k]
    exact (fr _ pg).2 _ u fun m => v (mem_inter.mp (z ▸ (show x ∈ B \ {h} from
      mem_sdiff.mpr ⟨m,fun n => k (mem_singleton.mp n)⟩))).1
  intro x i e
  refine mem_sdiff.mpr ⟨i,?_⟩
  intro m
  have xi : x ∈ B \ {h} := by rw [z];exact mem_inter.mpr ⟨m,i⟩
  exact (mem_sdiff.mp xi).2 (mem_singleton.mpr (Plateau.injective G w (mem_sdiff.mp xi).1 l e))


#print axioms blockScreen
#print axioms independent
#print axioms unavoidable
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


def Trigger (W : Finset V) (h b u : V) (f : V → Fin 5) (S : Finset (Fin 5))
    (L : Finset (Finset V)) (Q : Finset V) :=
  (∀ A ∈ blocks G W h b u f S L Q, ¬ Pass G W Q (common G W Q \ A)) ∨
  Gap G W Q h b u ∨ Gap G W Q h u b ∨ 0 < excess G W Q h

variable (d : Scene G W h b u f S L)
include d

theorem singletonPass (rank : rk G W = 8) (q : Q ∈ L) (e : pins G W Q h = {B}) :
    Pass G W Q (common G W Q \ B.erase h) := by
  have pin : B ∈ pins G W Q h := by rw [e];simp
  obtain ⟨i,l⟩ := mem_filter.mp pin
  obtain ⟨g,w⟩ := witnessOf G i
  have pg : Paint G W Q g := ⟨w.proper,w.size.le⟩
  have fr := fixed G rank d.cap (d.sd Q q).1 e
  apply testMono G rank (d.sd Q q).1 d.cap pg (w.inside l) sdiff_subset
  · intro x a
    obtain ⟨m,n⟩ := mem_sdiff.mp a
    by_cases z : x = h
    · exact congrArg g z
    exact (fr _ pg).2 _ m fun k => n (mem_erase.mpr ⟨z,k⟩)
  intro x i a
  exact mem_sdiff.mpr ⟨i,fun y => (mem_erase.mp y).1
    (Plateau.injective G w (mem_erase.mp y).2 l a)⟩

theorem triggerSecond (rank : rk G W = 8) (ok : Ready G W h L)
    (q : Q ∈ L) (t : Trigger G W h b u f S L Q) : 2 ≤ (pins G W Q h).card := by
  rcases t with k|k|k|k
  · obtain ⟨B,i⟩ := ok Q q
    by_contra! small
    have e := (eq_of_subset_of_card_le (singleton_subset_iff.mpr i)
      (by rw [card_singleton];omega)).symm
    exact k _ (complete G d q i) (singletonPass G d rank q e)
  · exact (mem_filter.mp (second G d rank q k)).2
  · exact (mem_filter.mp (second G (pivot G d) rank q k)).2
  have a : Credit G W Q h b u 1 := Or.inl k
  rcases realize G d rank q ok a with ⟨B,g,w,j,l⟩|⟨_,l⟩
  · obtain ⟨x,i⟩ := card_pos.mp l
    obtain ⟨C,c,m,_⟩ := replaceOne G (d.sd Q q).1 d.cap w j i
    exact one_lt_card.mpr ⟨C,c,B,mem_filter.mpr ⟨fromWitness G d.cap (d.sd Q q).1 w,j⟩,m⟩
  exact l

theorem subsetMultiple (rank : rk G W = 8) (ok : Ready G W h L) (j : J ⊆ L)
    (tr : ∀ Q ∈ J, Trigger G W h b u f S L Q) :
    J ⊆ multiple G W h L :=
  fun Q q => mem_filter.mpr ⟨j q,triggerSecond G d rank ok (j q) (tr Q q)⟩


#print axioms singletonPass
#print axioms triggerSecond
#print axioms subsetMultiple
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


theorem bestPositive {u l t : ℤ} (h : 0 < u) (q : ℤ) (pos : 1 ≤ q) :
    budget t l u (max 1 (l/u)) ≤ budget t l u q := by
  by_cases k : 1 ≤ l/u
  · rw [max_eq_right k]
    exact best h q
  rw [max_eq_left (le_of_not_ge k)]
  have i := Int.emod_add_mul_ediv l u
  have j := Int.emod_lt_of_pos l h
  have a : l ≤ u := by nlinarith [show l/u ≤ 0 by omega]
  unfold budget
  have z : 0 ≤ (1+q+1)*u - 2*l := by nlinarith
  nlinarith [mul_nonneg (show 0 ≤ q-1 by omega) z]

variable (d : Scene G W h b u f S L)
include d

theorem slackTest {K₀ : Finset (Finset V)} (rank : rk G W = 8) (j : J ⊆ L) (k : K₀ ⊆ J)
    (tr : ∀ Q ∈ K₀, Trigger G W h b u f S L Q) (pos : 1 ≤ p)
    (low : top J (domain G W h b u f S L J) 4 p - need J < K₀.card ∨
      (K₀.Nonempty ∧ top J (domain G W h b u f S L J) 4 p - need J < p)) :
    ∃ Q ∈ L, feasible G W Q = ∅ := by
  by_contra! no
  have ok := ready G d rank no
  obtain ⟨_,_,_,z⟩ := coherent G d ok
  have i := z J j p pos
  have sub : K₀ ⊆ multiple G W h J :=
    fun Q q => mem_filter.mpr ⟨k q,triggerSecond G d rank ok (j (k q)) (tr Q q)⟩
  have l := card_le_card sub
  rcases low with a|⟨b,a⟩
  · omega
  rw [noSecond G d j pos a ok,card_empty] at l
  have := card_pos.mpr b
  omega

theorem ceilings (rank : rk G W = 8) (big : 22 ≤ L.card) (j : J ⊆ L)
    (tr : ∀ Q ∈ J, Trigger G W h b u f S L Q)
    (low : ceilingSum G W h b u f S L (powersetCard 3 (region G W h L)) ≤ 87 + 3*J.card ∨
      ceilingSum G W h b u f S L (quiet G W h b u f S L) ≤ 65 + 2*J.card ∨
      ceilingSum G W h b u f S L
        (quiet G W h b u f S L ∩ quiet G W h u b f S L) ≤ 43 + J.card) :
    ∃ Q ∈ L, 6 ≤ rk G (W \ Q) := by
  by_cases ok : ∀ Q ∈ L, (feasible G W Q).Nonempty
  · exact adjusted G d rank big (card_le_card (subsetMultiple G d rank (ready G d rank ok) j tr)) low
  obtain ⟨Q,q,e⟩ := not_forall.mp ok |>.imp fun _ k => not_forall.mp k
  exact (alternative G rank d.cap (h:=h)
    (fun Q q => ⟨(d.sd Q q).1,anchorMem G d q⟩) big).mp (Or.inl ⟨Q,q,e⟩)

theorem jointFloor (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (fl : Floor G W (common G W {h,b}).card) (big : 22 ≤ L.card)
    (j : J ⊆ L) (tr : ∀ Q ∈ J, Trigger G W h b u f S L Q) :
    504 ≤ subtotal G W {h,b} u f ∧ subtotal G W {h,b} u f ≤ score G W {h,b} u f ∧
    88 + 3 * J.card ≤ total G W h L ∧
    66 + 2 * J.card ≤ reserve G W h b u f S L ∧
    66 + 2 * J.card ≤ reserve G W h u b f S L ∧
    44 + J.card ≤ refuge G W h b u f S L ∧
    ∀ I ⊆ L, ∀ p : ℤ, 1 ≤ p →
      need I + (multiple G W h I).card ≤ top I (domain G W h b u f S L I) 4 p := by
  obtain ⟨x,y,_⟩ := Mixed.simultaneous G d rank ns fl big
  obtain ⟨P,F,w⟩ := chooseSystem G (s:=5) (t:=3) rank ns (by decide)
  have ok := ready G d rank (fun Q i => ⟨_, truePass G w d.cap (d.sd Q i).1⟩)
  obtain ⟨_,_,_,z⟩ := coherent G d ok
  obtain ⟨t,a,b,c⟩ := stronger G d ok
  have k := card_le_card (subsetMultiple G d rank ok j tr)
  exact ⟨x,y,by omega,by omega,by omega,by omega,z⟩


#print axioms bestPositive
#print axioms slackTest
#print axioms ceilings
#print axioms jointFloor
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


variable {E : Finset V} {m : V → V}

/-- Replace all candidate carriers by one superset, without assuming
that this superset is stable. Only a necessary test survives. -/
noncomputable def allowed (W Q E : Finset V) := by
  classical
  exact (rest G W Q).filter fun x => ∀ z ∈ E, ¬ G.Adj z x

theorem hardMono (s : X ⊆ Y) : hard G W Q E X m ⊆ hard G W Q E Y m := by
  classical
  intro y i
  obtain ⟨l,j,k⟩ := mem_filter.mp i
  refine mem_filter.mpr ⟨l,j,fun z a b => ?_⟩
  obtain ⟨x,t,d,e⟩ := k z a b
  exact ⟨x,s t,d,e⟩

theorem outer (v : Pass G W Q E) (i : Miss G W Q m) :
    4 ≤ (hard G W Q E (allowed G W Q E) m).card := by
  classical
  obtain ⟨X,s,k,w⟩ := (testHard G).mp v
  have r : X ⊆ allowed G W Q E := by
    intro x a
    exact mem_filter.mpr ⟨s a,fun z b => k _ (mem_union_left _ b) _ (mem_union_right _ a)⟩
  exact (w m i).trans (card_le_card (hardMono G r))

def Few (W Q E : Finset V) : Prop :=
  ∃ m : V → V, Miss G W Q m ∧ (hard G W Q E (allowed G W Q E) m).card < 4

theorem failOuter (v : Few G W Q E) : ¬ Pass G W Q E := by
  obtain ⟨m,i,l⟩ := v
  exact fun a => (not_le_of_gt l) (outer G a i)

theorem oneMore (d : Scene G W h b u f S L) (rank : rk G W = 8)
    (q : Q ∈ L) (pin : B ∈ pins G W Q h)
    (v : Few G W Q (common G W Q \ B.erase h)) : 2 ≤ (pins G W Q h).card := by
  by_contra! low
  exact failOuter G v (singletonPass G d rank q
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr pin) (by rw [card_singleton];omega)).symm)

theorem reject (d : Scene G W h b u f S L) (rank : rk G W = 8)
    (q : Q ∈ L) (a : (common G W Q).card = 5) (v : Few G W Q {h}) :
    feasible G W Q = ∅ := by
  by_contra no
  obtain ⟨B,i⟩ := nonempty_iff_ne_empty.mpr no
  obtain ⟨g,w⟩ := witnessOf G i
  have e : B = common G W Q := eq_of_subset_of_card_le w.inside (by rw [w.count,a])
  have hc := anchorMem G d q
  have j : h ∈ B := e.symm ▸ hc
  have eq : common G W Q \ B.erase h = {h} := by
    rw [e]
    ext x
    simp only [mem_sdiff,mem_erase,mem_singleton]
    exact ⟨fun k => Classical.byContradiction fun l => k.2 ⟨l,k.1⟩,by rintro rfl;exact ⟨hc,fun k => k.1 rfl⟩⟩
  have low := oneMore G d rank q (mem_filter.mpr ⟨i,j⟩) (by rw [eq];exact v)
  have sub : pins G W Q h ⊆ {common G W Q} := by
    intro C c
    obtain ⟨_,y⟩ := witnessOf G (mem_filter.mp c).1
    exact mem_singleton.mpr (eq_of_subset_of_card_le y.inside (by rw [y.count,a]))
  have z := card_le_card sub
  rw [card_singleton] at z
  omega


#print axioms hardMono
#print axioms outer
#print axioms failOuter
#print axioms oneMore
#print axioms reject
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


theorem rejectAll (d : Scene G W h b u f S L) (rank : rk G W = 8) (q : Q ∈ L)
    (test : ∀ E ⊆ common G W Q, h ∈ E → E.card + 4 ≤ (common G W Q).card → Few G W Q E) :
    feasible G W Q = ∅ := by
  by_contra no
  obtain ⟨B,i⟩ := nonempty_iff_ne_empty.mpr no
  obtain ⟨g,w⟩ := witnessOf G i
  have t := (d.sd Q q).1
  have j := anchorMem G d q
  obtain ⟨C,u,k,_⟩ := repin G rank d.cap t j w.proper w.size.le
  let E := (common G W Q).filter fun x => g x = g h
  have a := volume G u k
  have p : Pass G W Q E := testMono G rank t d.cap ⟨w.proper,w.size.le⟩ j
    (filter_subset _ _) (fun _ m => (mem_filter.mp m).2) (fun _ m l => mem_filter.mpr ⟨m,l⟩)
  exact failOuter G (test E (filter_subset _ _) (mem_filter.mpr ⟨j,rfl⟩)
    (by unfold E;omega)) p

theorem chain (d : Scene G W h b u f S L) (rank : rk G W = 8) (j : J ⊆ L) (pos : 1 ≤ p)
    (low : top J (domain G W h b u f S L J) 4 p - need J < p)
    (ok : Ready G W h L) (q : Q ∈ J) (v : Paint G W Q g)
    (i : z ∈ common G W Q \ domain G W h b u f S L J) (ne : z ≠ h)
    {s : ℕ} (m : s ∈ (W \ Q).image g) (c : g h ≠ s) :
    g z = g h ∧ Relation.ReflTransGen (Kempe.Step G (W \ Q) g (g h) s) h z := by
  obtain ⟨B,pin⟩ := ok _ (j q)
  have fr := fixedPalette G d rank j pos low ok q pin
  obtain ⟨k,r⟩ := mem_sdiff.mp i
  have out : z ∉ B := fun l => r (domainSub G d j q pin
    (mem_sdiff.mpr ⟨l,fun e => ne (mem_singleton.mp e)⟩))
  exact ⟨(fr _ v).2 _ k out,surplusChain G fr v (mem_filter.mp pin).2 k out m c⟩


#print axioms rejectAll
#print axioms chain
end E628.Spread

/- Erdős 628 P71. Rafael Jerônimo (@rafajero) with Codex.
   Global dispersion and equality in the (6,3) branch. -/
namespace E628.Spread
open SumnerNeighbour Derived E628.Coherent
open E628.Plateau
open E628.Mixed
open E628.Global
open Finset E628.Shared E628.Block E628.Partners E628.Cross E628.Sync E628.Sieve E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W A B C D H I K M Q R S T U X Y Z : Finset V} {x y z u v h : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {L J : Finset (Finset V)} {n k : ℕ}
variable [Fintype V]
open E628.EdgeHull E628.ShortSide E628.SameRow E628.Trio E628.Turn
variable {f : V → Fin 5} {i j : Fin 5} {S : Finset (Fin 5)}
variable {b a : V} {g : V → ℕ} {k l : Fin 5}
variable {α β : Type*} [DecidableEq β] {I₀ : Finset α} {U₀ : Finset β}
variable {A₀ B₀ C₀ : α → Finset β} {p r : ℤ}
variable {F' Y₀ : Finset V → Finset V}


/-- Choose the two systems before quantifying over subfamilies and
cores. The primary system alone is sufficient for the first three bounds.
Only the multiplicity term requires common containment for both. -/
theorem allCores (d : Scene G W h b u f S L) (ok : Ready G W h L) :
    ∃ F F', Twice G W L h F F' ∧
      ∀ J ⊆ L, ∀ D U : Finset V, (∀ Q ∈ J, D ⊆ F Q) → (∀ Q ∈ J, F Q \ D ⊆ U) →
      (∀ Q ∈ J, ∀ T ∈ J, ((T \ Q).card : ℤ) ≤ diff (omitCore F D) Q T) ∧
      4*need J ≤ (U.card : ℤ)*((J.card : ℤ)*J.card) ∧
      (∀ p : ℤ, need J ≤ top J U (5-D.card) p) ∧
      ((∀ Q ∈ J, D ⊆ F' Q ∧ F' Q \ D ⊆ U) → ∀ p : ℤ, 1 ≤ p →
        need J + (multiple G W h J).card ≤ top J U (5-D.card) p) := by
  obtain ⟨F,F',a⟩ := chooseTwice G ok
  refine ⟨F,F',a,?_⟩
  intro J j D U c u
  have t := fun Q (q : Q ∈ L) => (triangleMem G).mpr (d.sd Q q).1
  have i := fun Q (q : Q ∈ J) => t Q (j q)
  have l := fun Q (q : Q ∈ J) => (mem_filter.mp (a Q (j q)).1).1
  exact ⟨Varredura.distancias G W D J F i l c, Varredura.dispersao G W D J F U i l c u,
    fun p => (sharp G (screenOf G i l c u) p).1,fun r _ pos => fullBound G t a j
      (fun _ q => ⟨c _ q,(r _ q).1⟩) (fun _ q => ⟨u _ q,(r _ q).2⟩) pos⟩


#print axioms allCores
end E628.Spread

