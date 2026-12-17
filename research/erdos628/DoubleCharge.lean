import OmitColumns
namespace E628.Faces76
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio E628.Turn E628.Sieve E628.Saturate
open E628.Global E628.Shared E628.Spread E628.Coherent E628.Plateau E628.Mixed E628.Fibre
open E628.AllTurns
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W Q T B C A X U : Finset V} {h b u x y z : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {f : V → Fin 5} {S : Finset (Fin 5)} {J L I : Finset (Finset V)} {g : V → ℕ}
open E628.Window75 Derived
variable [Fintype V] {p : ℤ}
theorem priceTwo (a g k : ℤ) (ha : 0 ≤ a) (hk : 0 ≤ k) (le : k ≤ 2)
    (room : a + k ≤ g) : p*k ≤ Spread.loss p a g := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · rw [mul_zero];exact lossNonneg p ha (by omega)
  · rw [mul_one];exact costly p ha (by omega)
  have t := penaltyPos (a+1) p
  unfold Spread.loss penalty
  unfold penalty at t
  nlinarith [mul_nonneg ha (show 0 ≤ g-a-2 by omega)]

theorem doubleSeat (s : Screen G W J U F 4) (sub : I ⊆ J)
    (v : Finset V → V) (l : ∀ Q ∈ I, v Q ∈ U ∩ common G W Q)
    (skip : ∀ Q ∈ I, v Q ∉ F Q) (few : ∀ x, (I.filter fun Q => v Q = x).card ≤ 2) :
    p*(I.card : ℤ) ≤ top J U 4 p - need J := by
  let R := fun Q => ({v Q} : Finset V)
  have su : ∀ Q ∈ I, R Q ⊆ U :=
    fun Q q => singleton_subset_iff.mpr (mem_inter.mp (l Q q)).1
  have one (x : V) : p*loadAt I R x ≤ Spread.loss p (loadAt J F x)
      (loadAt J (common G W) x) := by
    apply priceTwo _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    · simpa [loadAt,R,eq_comm] using (show ((I.filter fun Q => v Q = x).card : ℤ) ≤ 2
        from Int.ofNat_le.mpr (few x))
    let A := J.filter fun Q => x ∈ F Q
    let B := I.filter fun Q => x ∈ R Q
    have dj : Disjoint A B := by
      apply disjoint_left.mpr
      intro Q a b
      obtain ⟨q,k⟩ := mem_filter.mp b
      exact skip _ q ((mem_singleton.mp k) ▸ (mem_filter.mp a).2)
    have sb : A ∪ B ⊆ J.filter (fun Q => x ∈ common G W Q) := by
      intro Q a
      apply mem_filter.mpr
      rcases mem_union.mp a with t|t
      · obtain ⟨q,w⟩ := mem_filter.mp t
        exact ⟨q,s.inP _ q w⟩
      obtain ⟨q,w⟩ := mem_filter.mp t
      exact ⟨sub q,(mem_singleton.mp w).symm ▸ (mem_inter.mp (l _ q)).2⟩
    have a := card_le_card sb
    rw [card_union_of_disjoint dj] at a
    unfold loadAt
    exact_mod_cast a
  have a := sum_le_sum (s:=U) (fun x _ => one x)
  rw [← mul_sum,columns I su,← account J s.sub (common G W) p,screenMass G s] at a
  have m : Spread.mass I R = (I.card : ℤ) := by simp [Spread.mass,R]
  rw [m] at a
  have b := below G s (Y₀:=common G W) (fun _ _ => Subset.refl _)
  unfold top
  omega

theorem paySeats (d : Scene G W h b u f S L) (j : J ⊆ L) (ok : Ready G W h L)
    (sub : I ⊆ J) (v : Finset V → V)
    (l : ∀ Q ∈ I, v Q ∈ holes G W (domain G W h b u f S L J) h Q)
    (few : ∀ x, (I.filter fun Q => v Q = x).card ≤ 2) :
    p*(I.card : ℤ) ≤ slack G W h b u f S L J p := by
  classical
  obtain ⟨H,k,n⟩ := choosePins G ok (sub.trans j) v l
  exact doubleSeat G (asScreen G d j k) sub v (fun Q q => (mem_filter.mp (l Q q)).1)
    (fun Q q a => n Q q (mem_sdiff.mp a).1) few

theorem imageCost (d : Scene G W h b u f S L) (j : J ⊆ L) (ok : Ready G W h L)
    (pos : 1 ≤ p) (sub : I ⊆ J) (v : Finset V → V)
    (l : ∀ Q ∈ I, v Q ∈ holes G W (domain G W h b u f S L J) h Q) :
    p*((I.image v).card : ℤ) ≤ slack G W h b u f S L J p := by
  classical
  obtain ⟨H,k,n⟩ := choosePins G ok (sub.trans j) v l
  have s : I.image v ⊆ gaps G W J (domain G W h b u f S L J) (omitCore H {h}) := by
    intro x t
    obtain ⟨Q,q,rfl⟩ := mem_image.mp t
    obtain ⟨a,b⟩ := mem_inter.mp (mem_filter.mp (l Q q)).1
    exact omitted G d j k (sub q) b a (n Q q)
  exact (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (card_le_card s))
    (show 0 ≤ p by omega)).trans (payGaps G (asScreen G d j k) pos)
#print axioms priceTwo
#print axioms doubleSeat
#print axioms paySeats
#print axioms imageCost
end E628.Faces76
