import MatchSlack
/- Exact cost of two simultaneous selections. P75, based on Spread.account, Spread.paired. -/
namespace E628.Window75
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Sieve E628.Saturate
open E628.Global E628.Shared E628.Spread E628.Coherent E628.Plateau E628.Mixed E628.Fibre
open E628.AllTurns
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W Q T B C A X U : Finset V} {h b u x y z : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {f : V → Fin 5} {S : Finset (Fin 5)} {J L I : Finset (Finset V)} {g : V → ℕ}
variable [Fintype V]
open Derived
variable {p r w m : ℤ} {F' : Finset V → Finset V}

def Tariff (p w m : ℤ) :=
  ∀ g : ℤ, w*g ≤ m*(g*g-(2*p+1)*g+2*p*(p+1))

theorem linearRate (pos : 1 ≤ p) : Tariff p (4*p+1) 5 := by
  intro g
  nlinarith [sq_nonneg (5*g-7*p-3),mul_nonneg (show 0 ≤ p-1 by omega)
    (show 0 ≤ p+9 by omega)]

theorem bestRate (d : ℤ) (a : d*(d-1) ≤ 2*p*(p+1)) (b : 2*p*(p+1) ≤ d*(d+1)) :
    Tariff p (d*d-(2*p+1)*d+2*p*(p+1)) d := by
  intro g
  have pos : 0 ≤ d := by nlinarith
  rcases lt_trichotomy g d with l|l|l
  · have s : d*g ≤ 2*p*(p+1) :=
      le_trans (mul_le_mul_of_nonneg_left (show g ≤ d-1 by omega) pos) a
    nlinarith only [mul_nonneg (show 0 ≤ d-g by omega) (sub_nonneg.mpr s)]
  · rw [l,mul_comm]
  have s : 2*p*(p+1) ≤ d*g :=
    le_trans b (mul_le_mul_of_nonneg_left (show d+1 ≤ g by omega) pos)
  nlinarith only [mul_nonneg (show 0 ≤ g-d by omega) (sub_nonneg.mpr s)]

theorem weightedBid (tar : Tariff p w m) (mp : 0 ≤ m) (a b g : ℤ)
    (i : a ≤ g) (j : b ≤ g) (v : g ≤ a+b) :
    w*((g-a)+(g-b)) ≤ m*(loss p a g + loss p b g) := by
  have t := tar g
  have l := mul_nonneg mp (penaltyPos g p)
  unfold Spread.loss penalty
  unfold penalty at l
  by_cases h : 0 ≤ m*(g-2*p-1)+w
  · nlinarith only [t,mul_nonneg h (show 0 ≤ a+b-g by omega)]
  nlinarith only [l,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h)
    (show 0 ≤ 2*g-a-b by omega)]

theorem pairedRate {n : ℕ} (s : Screen G W J U F n) (v : Screen G W J U F' n)
    (tar : Tariff p w m) (mp : 0 ≤ m) :
    w*(mass J (joinedRows F F') - (J.card : ℤ)*n) ≤ m*(top J U n p-need J) := by
  let A := joinedRows F F'
  have j : ∀ Q ∈ J, A Q ⊆ U := fun i hi => union_subset (s.sub i hi) (v.sub i hi)
  have k : ∀ Q ∈ J, A Q ⊆ common G W Q :=
    fun i hi => union_subset (s.inP i hi) (v.inP i hi)
  have o (x : V) (_i : x ∈ U) :=
    weightedBid tar mp (loadAt J F x) (loadAt J F' x) (loadAt J A x)
      (monotoneLoad (fun _ _ => subset_union_left) x)
      (monotoneLoad (fun _ _ => subset_union_right) x) (joinLoad J F F' x)
  have z := sum_le_sum o
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    columns _ j,columns _ s.sub,columns _ v.sub,← account _ s.sub,← account _ v.sub,
    screenMass G s,screenMass G v] at z
  unfold top
  change w*(mass J A - _) ≤ _
  nlinarith only [z,mul_le_mul_of_nonneg_left (below G s k) mp,
    mul_le_mul_of_nonneg_left (below G v k) mp]

theorem chargeMultiple (d : Scene G W h b u f S L) (j : J ⊆ L)
    (ok : Ready G W h L) (tar : Tariff p w m) (wp : 0 ≤ w) (mp : 0 ≤ m) :
    w*((multiple G W h J).card : ℤ) ≤ m*slack G W h b u f S L J p := by
  obtain ⟨A,B,t⟩ := chooseTwice G ok
  have a := asScreen G d j (F:=A) (fun _ i => (t _ i).1)
  have b' := asScreen G d j (F:=B) (fun _ i => (t _ i).2.1)
  have l := countTwice G a b' t j (fun _ q =>
    ⟨singleton_subset_iff.mpr (mem_filter.mp (t _ (j q)).1).2,
     singleton_subset_iff.mpr (mem_filter.mp (t _ (j q)).2.1).2⟩)
  exact (mul_le_mul_of_nonneg_left l wp).trans (pairedRate G a b' tar mp)

theorem scaledSlack (d : Scene G W h b u f S L) (j : J ⊆ L)
    (ok : Ready G W h L) (pos : 1 ≤ p) :
    (4*p+1)*((multiple G W h J).card : ℤ) ≤ 5*slack G W h b u f S L J p :=
  chargeMultiple G d j ok (linearRate pos) (by omega) (by decide)
#print axioms linearRate
#print axioms bestRate
#print axioms weightedBid
#print axioms pairedRate
#print axioms chargeMultiple
#print axioms scaledSlack
end E628.Window75
