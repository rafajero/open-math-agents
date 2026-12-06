import Sumner_Star110
import Mathlib.Combinatorics.Hall.Finite

namespace SumnerLocal.Round140
open Finset

/-- Hall's obstruction contains an entire rectangle of forbidden slot-site pairs. -/
theorem defect_matching {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
    (pool : I → Finset E) (N t : ℕ) (num : Fintype.card E = N)
    (base : ∀ i, N-t ≤ (pool i).card)
    (margin : ∀ v, N-t < v → v ≤ Fintype.card I →
      (∑ i, (pool i)ᶜ.card) < v*(N+1-v)) :
    ∃ f : I → E, Function.Injective f ∧ ∀ i, f i ∈ pool i := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' pool).mp
  intro A
  by_contra h
  push_neg at h
  have non : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := non
  have sub (j) (hj : j ∈ A) : pool j ⊆ A.biUnion pool :=
    fun _ hx => mem_biUnion.mpr ⟨j,hj,hx⟩
  have lo := card_le_card (sub i hi)
  have bi := base i
  have m := margin A.card (by omega) (card_le_univ _)
  have bnd (j) (hj : j ∈ A) : N+1-A.card ≤ (pool j)ᶜ.card := by
    have := card_le_card (sub j hj)
    rw [card_compl,num]
    omega
  have rect := sum_le_sum bnd
  have whole : ∑ j ∈ A, (pool j)ᶜ.card ≤ ∑ j, (pool j)ᶜ.card :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simp only [sum_const,nsmul_eq_mul] at rect
  exact (Nat.not_lt_of_ge (le_trans rect whole)) m

private theorem shift_cancel : ∀ z i j : Fin 7, z+i=z+j → i=j := by decide

/-- Each missing colour is hit at most once as a port goes through the seven shifts. -/
theorem two_port_loss (s : Finset (Fin 7)) (x y : Fin 7) :
    (univ.filter (fun b => x+b ∉ s ∨ y+b ∉ s)).card ≤ 2*sᶜ.card := by
  classical
  let bad (z : Fin 7) := univ.filter fun b => z+b ∉ s
  have one (z) : (bad z).card ≤ sᶜ.card := by
    have inj : Function.Injective (fun b : Fin 7 => z+b) := fun i j h => shift_cancel z i j h
    rw [← card_image_of_injective (bad z) inj]
    apply card_le_card
    intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    exact mem_compl.mpr (mem_filter.mp hb).2
  have eq : (univ.filter (fun b => x+b ∉ s ∨ y+b ∉ s)) = bad x ∪ bad y := by
    ext b
    simp [bad]
  rw [eq]
  have := card_union_le (bad x) (bad y)
  have := one x
  have := one y
  omega

def poolAt {E : Type*} [Fintype E] (S : E → Finset (Fin 7)) (x y b : Fin 7) :=
  univ.filter fun e => x+b ∈ S e ∧ y+b ∈ S e

theorem shift_sum {E : Type*} [Fintype E] [DecidableEq E]
    (S : E → Finset (Fin 7)) (x y : Fin 7) :
    (∑ b, (poolAt S x y b)ᶜ.card) ≤ 2*∑ e, (S e)ᶜ.card := by
  classical
  have row (b : Fin 7) : (poolAt S x y b)ᶜ.card =
      ∑ e, (if x+b ∉ S e ∨ y+b ∉ S e then 1 else 0 : ℕ) := by
    rw [sum_boole]
    congr 1
    ext e
    simp [poolAt,not_and_or]; tauto
  simp_rw [row]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e _
  rw [sum_boole]
  exact two_port_loss _ _ _

/-- End-to-end arbitrary-order allocation of disjoint inductive pool slots.
Two ports may coincide. S is the actual exterior-to-P adjacency list. -/
theorem large_two_port_allocation {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
    (S : E → Finset (Fin 7)) (x y : I → Fin 7) (N : ℕ)
    (num : Fintype.card E = N) (large : 32 ≤ N) (room : Fintype.card I + 7 ≤ N)
    (cut : (∑ e, (S e)ᶜ.card) ≤ 25) :
    ∃ b : Fin 7, ∃ f : I → E, Function.Injective f ∧
      ∀ i, x i+b ∈ S (f i) ∧ y i+b ∈ S (f i) := by
  classical
  let loss (b : Fin 7) := ∑ i, (poolAt S (x i) (y i) b)ᶜ.card
  have total : (∑ b, loss b) ≤ 50 * Fintype.card I := by
    dsimp [loss]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : I, (50:ℕ) := sum_le_sum (fun i _ => by
        have := shift_sum S (x i) (y i); omega)
      _ = _ := by simp [Nat.mul_comm]
  have seven : (univ : Finset (Fin 7)).card = 7 := by decide
  have ex : ∃ b, loss b < 8*(N-7) := by
    by_contra h
    push_neg at h
    have low := sum_le_sum (s:=univ) (fun b _ => h b)
    simp only [sum_const,nsmul_eq_mul,seven] at low
    change 7*(8*(N-7)) ≤ ∑ b, loss b at low
    have contra := le_trans low total
    omega
  obtain ⟨b,hb⟩ := ex
  have base (i : I) : N-25 ≤ (poolAt S (x i) (y i) b).card := by
    have rr : (poolAt S (x i) (y i) b)ᶜ.card ≤ ∑ e, (S e)ᶜ.card := by
      calc
        _ = ∑ e, (if x i+b ∉ S e ∨ y i+b ∉ S e then 1 else 0 : ℕ) := by
          rw [sum_boole]; congr 1; ext e; simp [poolAt,not_and_or]; tauto
        _ ≤ _ := sum_le_sum (fun e _ => by
          split_ifs with h
          · rcases h with h|h
            · exact card_pos.mpr ⟨_,mem_compl.mpr h⟩
            · exact card_pos.mpr ⟨_,mem_compl.mpr h⟩
          · exact Nat.zero_le _)
    rw [card_compl,num] at rr
    omega
  obtain ⟨f,inj,hf⟩ := defect_matching (fun i => poolAt S (x i) (y i) b) N 25 num base (by
    intro v hv hi
    have v8 : 8 ≤ v := by omega
    have rect : 8*(N-7) ≤ v*(N+1-v) := by
      have ident : (N+1-v) = (N-7-v)+8 := by omega
      have idN : N-7 = (N-7-v)+v := by omega
      rw [ident,Nat.mul_add]
      calc
        8*(N-7) = 8*(N-7-v)+v*8 := by omega
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ v8) _
    exact lt_of_lt_of_le hb rect)
  exact ⟨b,f,inj,fun i => (mem_filter.mp (hf i)).2⟩

/-- Once the slots touching heavy colours can be matched, all slots with
at least W candidates can be restored by Hall. -/
theorem extend_heavy {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (A : I → Finset E) (J : Finset I)
    (light : ∀ i ∉ J, Fintype.card I ≤ (A i).card)
    (chosen : J → E) (inj : Function.Injective chosen)
    (legal : ∀ j, chosen j ∈ A j.val) :
    ∃ f : I → E, Function.Injective f ∧ ∀ i, f i ∈ A i := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' A).mp
  intro T
  by_cases sub : T ⊆ J
  · let use (j : T) : E := chosen ⟨j.val,sub j.2⟩
    have useInj : Function.Injective use := by
      intro i j eq
      exact Subtype.ext (congrArg (fun v : J => v.val) (inj eq))
    have small : univ.image use ⊆ T.biUnion A := by
      intro e he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact mem_biUnion.mpr ⟨j.val,j.2,legal _⟩
    have h := card_le_card small
    simpa [card_image_of_injective _ useInj] using h
  · obtain ⟨i,hi,hj⟩ := not_subset.mp sub
    exact (card_le_univ T).trans ((light i hj).trans
      (card_le_card (fun _ he => mem_biUnion.mpr ⟨i,hi,he⟩)))

/-- Opposite pair cover prevents a completely missed boundary colour. -/
theorem no_dark {E : Type*} [Fintype E] (S : E → Finset (Fin 7))
    (cover : ∀ p y, (∃ e, p ∈ S e) ∨ ∃ z, z ≠ p ∧ z ∉ S y)
    (many : 13 ≤ Fintype.card E) (cut : (∑ e, (S e)ᶜ.card) ≤ 25) :
    ∀ p, ∃ e, p ∈ S e := by
  classical
  intro p
  by_contra h
  have coeff (e : E) : 2 ≤ (S e)ᶜ.card := by
    obtain ⟨z,ne,miss⟩ := (cover p e).resolve_left h
    have sub : ({z,p} : Finset (Fin 7)) ⊆ (S e)ᶜ := by
      intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact mem_compl.mpr miss
      · have eq := mem_singleton.mp hv
        exact mem_compl.mpr (fun hp => h ⟨e,eq ▸ hp⟩)
    have := card_le_card sub
    simpa [ne] using this
  have low := sum_le_sum (s:=univ) (fun e _ => coeff e)
  simp only [sum_const,card_univ,nsmul_eq_mul] at low
  have k : Fintype.card E * 2 ≤ 25 := le_trans low cut
  omega

set_option linter.hashCommand false
#print axioms defect_matching
#print axioms two_port_loss
#print axioms shift_sum
#print axioms large_two_port_allocation
#print axioms extend_heavy
#print axioms no_dark
end SumnerLocal.Round140
