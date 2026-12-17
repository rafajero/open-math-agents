import BestPaint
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
theorem fivePins (d : Scene G W h b u f S L) (sys : System G W 5 3 P F)
    (q : Q ∈ L) (z : (common G W Q).card = 5) :
    pins G W Q h = {common G W Q} := by
  have t := (d.sd Q q).1
  have e := eq_of_subset_of_card_le (sys.inside Q t) (by rw [sys.count Q t,z])
  apply Subset.antisymm
  · intro B a
    obtain ⟨v,w⟩ := witnessOf G (mem_filter.mp a).1
    exact mem_singleton.mpr (eq_of_subset_of_card_le w.inside (by rw [w.count,z]))
  exact singleton_subset_iff.mpr (mem_filter.mpr ⟨e ▸ truePass G sys d.cap t,anchorMem G d q⟩)

open scoped Classical in
theorem sumByRow (W : Finset V) (h b u : V) (f : V → Fin 5) (S : Finset (Fin 5))
    (L J : Finset (Finset V)) :
    ceilingSum G W h b u f S L J =
      ∑ Q ∈ L, (J.filter fun A => possible G W h b u f S A Q).card := by
  classical
  unfold ceilingSum ceilingAt
  simp_rw [card_filter]
  rw [sum_comm]

theorem fiveCapacity (d : Scene G W h b u f S L) (sys : System G W 5 3 P F)
    (all : ∀ Q ∈ L, (common G W Q).card = 5) :
    ceilingSum G W h b u f S L (powersetCard 3 (region G W h L)) = 4*L.card := by
  classical
  let U := powersetCard 3 (region G W h L)
  have r (Q) (q : Q ∈ L) : (U.filter fun A => possible G W h b u f S A Q).card ≤ 4 := by
    have s : U.filter (fun A => possible G W h b u f S A Q) ⊆
        powersetCard 3 ((common G W Q).erase h) := by
      intro A a
      obtain ⟨l,m⟩ := mem_filter.mp a
      obtain ⟨v,n⟩ := mem_powersetCard.mp l
      refine mem_powersetCard.mpr ⟨?_,n⟩
      intro x i
      have z := Sieve.location G d.cap d.sd d.ur d.hf d.n (v i)
      exact mem_erase.mpr ⟨z.2.2.2.1,m.1 i⟩
    have k := card_le_card s
    rw [card_powersetCard,card_erase_of_mem (anchorMem G d q),all Q q] at k
    exact k
  have l := priceAll G d sys (allCost G) (Subset.refl _)
  have u' := sum_le_sum r
  rw [← sumByRow,sum_const,smul_eq_mul,mul_comm] at u'
  exact le_antisymm u' ((Nat.le_add_right _ _).trans l)

theorem escape (d : Scene G W h b u f S L) (sys : System G W 5 3 P F)
    (all : ∀ Q ∈ L, (common G W Q).card = 5) :
    (markedRows G W h L P).card = 0 ∧ credits G W h L P = 0 ∧
      required G W h b u f S L = 1 := by
  have e := fiveCapacity G d sys all
  have a := headroom G d sys
  have b' : required G W h b u f S L ≤ 1 := by
    unfold required
    refine le_trans (min_le_left _ _) ?_
    rw [e]
    simp [threshold]
  omega

theorem weightedRow {n : ℕ} (d : Scene G W h b u f S L) (s : BaseCost G W h L J n)
    (q : Q ∈ L) (w : Witness G W Q B g) (i : h ∈ B) :
    n + (n-1) * max (bonus G W Q h g) (if 2 ≤ (pins G W Q h).card then 1 else 0)
      ≤ (row G W h L J Q).card := by
  have z := priceRow G d.cap (d.sd _ q).1 q w i s
  split
  · rename_i m
    rcases le_total 1 (bonus G W Q h g) with a|a
    · rwa [max_eq_left a]
    rw [max_eq_right a,mul_one]
    have l := twoPrice G s q m
    omega
  rwa [max_eq_left (Nat.zero_le _)]

noncomputable def fullCredits (W : Finset V) (h : V) (L : Finset (Finset V))
    (P : Finset V → V → ℕ) :=
  ∑ Q ∈ L, max (bonus G W Q h (P Q)) (if 2 ≤ (pins G W Q h).card then 1 else 0)

theorem weightedAll {n : ℕ} (d : Scene G W h b u f S L)
    (sys : System G W 5 3 P F) (s : BaseCost G W h L J n)
    (m : J ⊆ powersetCard 3 (region G W h L)) :
    n*L.card+(n-1)*fullCredits G W h L P ≤ ceilingSum G W h b u f S L J := by
  have r (Q) (q : Q ∈ L) : n + (n-1)*max (bonus G W Q h (P Q))
      (if 2 ≤ (pins G W Q h).card then 1 else 0) ≤ (row G W h L J Q).card := by
    obtain ⟨B,w,i⟩ := replaceLabel G (localize G sys (d.sd Q q).1) (anchorMem G d q)
    exact weightedRow G d s q w i
  have z := sum_le_sum r
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm,← mul_sum,← rowSum] at z
  exact z.trans (Mixed.upper G d m)

theorem precise (d : Scene G W h b u f S L) (sys : System G W 5 3 P F) :
    credits G W h L P ≤ fullCredits G W h L P ∧
    fullCredits G W h L P < required G W h b u f S L := by
  have v : quiet G W h b u f S L ⊆ powersetCard 3 (region G W h L) := filter_subset _ _
  have l := weightedAll G d sys (allCost G) (Subset.refl _)
  have m := weightedAll G d sys (oneCost G d) v
  have r := weightedAll G d sys (bothCost G d) (inter_subset_left.trans v)
  refine ⟨sum_le_sum (fun _ _ => le_max_left _ _),lt_min ?_ (lt_min ?_ ?_)⟩
  · exact lt_of_not_ge fun i => (not_lt_of_ge l) ((firstCredit).1.mpr i)
  · exact lt_of_not_ge fun i => (not_lt_of_ge m) ((firstCredit).2.1.mpr i)
  exact lt_of_not_ge fun i => (not_lt_of_ge (show 2*L.card+fullCredits G W h L P ≤ _ from
    by simpa using r)) ((firstCredit).2.2.mpr i)
#print axioms fivePins
#print axioms sumByRow
#print axioms fiveCapacity
#print axioms escape
#print axioms weightedRow
#print axioms weightedAll
#print axioms precise
end E628.Window75
