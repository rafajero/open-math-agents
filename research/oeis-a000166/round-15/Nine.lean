import A166Core

namespace A000166.Quad.R15

theorem oddSq8 (u : ℕ) (ho : Odd u) : u^2 % 8 = 1 := by
  have h : ∀ r : Fin 8, r.val % 2 = 1 → r.val ^ 2 % 8 = 1 := by decide
  rw [Nat.pow_mod]
  exact h ⟨u%8,Nat.mod_lt _ (by decide)⟩ (by
    change (u%8)%2 = 1
    rw [Nat.mod_mod_of_dvd u (by decide : 2 ∣ 8)]
    exact Nat.odd_iff.mp ho)

theorem reciprocal (m : ℕ) (h : m % 8 = 3) :
    jacobiSym (-133496) m =
    -(jacobiSym m 11 * jacobiSym m 37 * jacobiSym m 41) := by
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have hm : m % 4 = 3 := by omega
  have h1 : jacobiSym (-1) m = -1 := by
    rw [jacobiSym.at_neg_one ho,ZMod.χ₄_nat_three_mod_four hm]
  have h2 : jacobiSym 2 m = -1 := by
    rw [jacobiSym.at_two ho,ZMod.χ₈_nat_mod_eight,h]
    decide
  have h11 := jacobiSym.quadratic_reciprocity_three_mod_four (a:=11) (by decide) hm
  have h37 := jacobiSym.quadratic_reciprocity_one_mod_four (a:=37) (by decide) ho
  have h41 := jacobiSym.quadratic_reciprocity_one_mod_four (a:=41) (by decide) ho
  norm_num only [Nat.cast_ofNat] at h11 h37 h41
  rw [show (-133496:ℤ) = (-1)*2*2*2*11*37*41 by decide]
  simp only [jacobiSym.mul_left,h1,h2,h11,h37,h41]
  ring

theorem nonzeroSign (u m : ℕ) (hm : m+8=3*u^2) (q : ℕ)
    (hq : q = 11 ∨ q = 37 ∨ q = 41) :
    jacobiSym m q = 1 ∨ jacobiSym m q = -1 := by
  have hh : (m:ℤ) = 3*(u:ℤ)^2 - 8 := by
    have t : (m:ℤ)+8 = 3*(u:ℤ)^2 := by exact_mod_cast hm
    omega
  have eq : jacobiSym m q = jacobiSym (3*((u%q:ℕ):ℤ)^2-8) q := by
    apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    rw [hh]
    push_cast
    rfl
  rw [eq]
  have hp : 0 < q := by omega
  have table : ∀ r : Fin q, jacobiSym (3*(r.val:ℤ)^2-8) q = 1 ∨
      jacobiSym (3*(r.val:ℤ)^2-8) q = -1 := by
    rcases hq with rfl|rfl|rfl <;> decide +kernel
  exact table ⟨_,Nat.mod_lt u hp⟩

theorem offsetNine (u a m : ℕ) (ho : Odd u) (hm : m+8=3*u^2)
    (hs : numDerangements (3*u^2+1) = a^2) :
    jacobiSym m 11 * jacobiSym m 37 * jacobiSym m 41 = -1 := by
  have h8 := oddSq8 u ho
  have h : m % 8 = 3 := by omega
  have hm' : Odd m := Nat.odd_iff.mpr (by omega)
  have hn : jacobiSym (-133496) m ≠ -1 := by
    intro hj
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
    have tr := transfer m m (dvd_refl m) 9
    have hd : numDerangements 9 = 133496 := by decide +kernel
    rw [show m + 9 = 3*u^2+1 by omega, hs, hd, hm'.neg_one_pow, neg_one_mul] at tr
    refine ⟨(a : ZMod m), ?_⟩
    simpa only [Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_pow,← sq] using tr.symm
  rw [reciprocal m h] at hn
  rcases nonzeroSign u m hm 11 (by simp) with h11|h11 <;>
    rcases nonzeroSign u m hm 37 (by simp) with h37|h37 <;>
    rcases nonzeroSign u m hm 41 (by simp) with h41|h41 <;>
    simp [h11,h37,h41] at hn ⊢

end A000166.Quad.R15
