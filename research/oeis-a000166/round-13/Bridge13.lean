import End
import Bits
namespace A000166.Quad
def FrontCover : Prop := covers 83160 (fun i j k l => (i,j,k,l) ∈ front)
def product17 (u : ℕ) :=
  5 ^ u.factorization 5 * 7 ^ u.factorization 7 * 13 ^ u.factorization 13 * 17 ^ u.factorization 17

theorem factor17 (u a : ℕ) (hu : 1 < u)
    (hs : numDerangements (3 * u ^ 2 + 1) = a ^ 2)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ u → p < 19) :
    u = product17 u := by
  have h2 := square_parameter_not_even u a hu hs
  obtain ⟨h3, h11⟩ := square_parameter_not_three_eleven u a hu hs
  have hsub : u.primeFactors ⊆ ({5, 7, 13, 17} : Finset ℕ) := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hlt := hsmall p prime hd
    have ht : ∀ q : Fin 19, q.val.Prime → q.val ∈ [2, 3, 5, 7, 11, 13, 17] := by decide
    have hc := ht ⟨p, hlt⟩ prime
    change p ∈ [2, 3, 5, 7, 11, 13, 17] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (h2 hd)
    · exact False.elim (h3 hd)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (h11 hd)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hf : u = 5 ^ u.factorization 5 * 7 ^ u.factorization 7 * 13 ^ u.factorization 13 * 17 ^ u.factorization 17 := by
    calc
      u = ∏ p ∈ u.primeFactors, p ^ u.factorization p :=
        Nat.prod_primeFactors_pow_factorization (by omega)
      _ = ∏ p ∈ ({5, 7, 13, 17} : Finset ℕ), p ^ u.factorization p := by
        apply Finset.prod_subset hsub
        intro p _ hnot
        have hz : u.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
        simp [hz]
      _ = _ := by simp [mul_assoc]
  exact hf

theorem candidate17 (i j k l a : ℕ) (hu : 1 < 5^i * 7^j * 13^k * 17^l)
    (hs : numDerangements (3 * (5^i * 7^j * 13^k * 17^l)^2 + 1) = a^2) :
    Candidate i j k l := by
  have hp (b e : ℕ) : (b ^ e) ^ 2 = (b ^ 2) ^ e := by
    rw [← pow_mul, Nat.mul_comm e 2, pow_mul]
  have hl := Nat.one_lt_pow (by decide : 2 ≠ 0) hu
  simp only [mul_pow,hp] at hl hs
  have ho : Odd (25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l) :=
    (((Odd.pow (by decide : Odd 25)).mul (Odd.pow (by decide : Odd 49))).mul
      (Odd.pow (by decide : Odd 169))).mul (Odd.pow (by decide : Odd 289))
  refine ⟨a, ?_, ((Odd.mul (by decide : Odd 3) ho).add_odd (by decide : Odd 1)), hs⟩
  change 1 < 25 ^ i * 49 ^ j * 169 ^ k * 289 ^ l at hl
  omega

theorem primeFromFront (cover : FrontCover) (u a : ℕ) (hu : 1 < u)
    (hs : numDerangements (3 * u ^ 2 + 1) = a ^ 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ 19 ≤ p := by
  by_contra! hsmall
  have hf := factor17 u a hu hs hsmall
  have h : numDerangements (3 * (product17 u) ^ 2 + 1) = a ^ 2 := by rw [← hf, hs]
  have ht : 1 < product17 u := hf ▸ hu
  unfold product17 at ht h
  have hc := candidate17 _ _ _ _ a ht h
  exact front_excludes _ _ _ _ (cover _ _ _ _ hc) hc

theorem iffFromFront (cover : FrontCover) (u : ℕ) (hu : 0 < u)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 17) :
    (∃ a : ℕ, numDerangements (3 * u ^ 2 + 1) = a ^ 2) ↔ u = 1 := by
  constructor
  · rintro ⟨a,ha⟩
    by_contra h
    obtain ⟨p,hp',hd,h19⟩ := primeFromFront cover u a (by omega) ha
    have := hp p hp' hd
    omega
  · rintro rfl
    exact ⟨3,by decide⟩

end A000166.Quad
