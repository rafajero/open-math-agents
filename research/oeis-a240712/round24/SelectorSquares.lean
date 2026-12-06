import Std

namespace A240712.Round24.SelectorSquares

/-- Exactly the R23/R24 cutoff: an input equal to the tested prime survives. -/
def kept (v : Nat) : Bool :=
  [2,3,5,7,11,13,17].all fun q => (v == q) || (v % q != 0)

private theorem shift_kept (z : Nat) (hz : 17 < z) : kept (z+510510) = kept z := by
  have divides : ∀ q ∈ [2,3,5,7,11,13,17], 510510 % q = 0 := by decide
  have small : ∀ q ∈ [2,3,5,7,11,13,17], q ≤ 17 := by decide
  have point (q : Nat) (mem : q ∈ [2,3,5,7,11,13,17]) :
      ((z+510510 == q) || ((z+510510)%q != 0)) = ((z == q) || (z%q != 0)) := by
    have hq := small q mem
    have e₁ : (z+510510 == q) = false := beq_eq_false_iff_ne.mpr (by omega)
    have e₂ : (z == q) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp [e₁,e₂,Nat.add_mod z 510510 q,divides q mem]
  apply Bool.eq_iff_iff.mpr
  simp only [kept, List.all_eq_true]
  constructor
  · intro h q hq; rw [←point q hq]; exact h q hq
  · intro h q hq; rw [point q hq]; exact h q hq

abbrev Cell (L : Nat) := Fin L × Fin 4 × Fin 4

def cells (L : Nat) : List (Cell L) :=
  (List.finRange L).flatMap fun k =>
    (List.finRange 4).flatMap fun i => (List.finRange 4).map fun j => (k,i,j)

def rightOffset (x k j : Nat) := x + 6*(k+3-j)

def retained {L : Nat} (n x : Nat) (c : Cell L) : Bool :=
  let (k,i,j) := c
  decide (1 ≤ i.val+j.val ∧ i.val+j.val ≤ 5) &&
    kept (x+6*(k.val+i.val)) && kept (2*n-rightOffset x k j)

/-- Total number of retained pair occurrences over the legal five diagonals. -/
def score (n x L : Nat) := ((cells L).filter (retained n x)).length

theorem shift_score {n y L : Nat} (large : 17 < y)
    (sep : y+510510+6*(L-1)+18 ≤ n) :
    score n (y+510510) L = score n y L := by
  unfold score
  apply congrArg List.length
  apply List.filter_congr
  rintro ⟨k,i,j⟩ _
  have hk := k.isLt
  have hj := j.isLt
  have left := shift_kept (y+6*(k.val+i.val)) (by omega)
  have right := shift_kept (2*n-rightOffset (y+510510) k j) (by
    unfold rightOffset
    omega)
  have l : y+510510+6*(k.val+i.val) = (y+6*(k.val+i.val))+510510 := by omega
  have r : 2*n-rightOffset y k j = (2*n-rightOffset (y+510510) k j)+510510 := by
    unfold rightOffset
    omega
  simp only [retained, l, left, r, right]

/-- Every R24 winner is earliest among equal scores of its own length in its block.
Dropping comparison to other lengths only enlarges the class addressed by the theorem. -/
def Earliest (n w b x L : Nat) : Prop :=
  ∀ y, b*w+6 ≤ y → y < x → score n y L ≠ score n x L

theorem relative_start_bound {n w b x L : Nat} (first : Earliest n w b x L)
    (sep : x+6*(L-1)+18 ≤ n) : x ≤ b*w+510527 := by
  by_cases h : b*w+510527 < x
  · let y := x-510510
    have e : y+510510 = x := by dsimp [y]; omega
    have per := shift_score (n:=n) (L:=L) (y:=y) (by dsimp [y]; omega) (by omega)
    rw [e] at per
    exact (first y (by dsimp [y]; omega) (by omega) per.symm).elim
  · omega

private def mult : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*mult k

private theorem mult_pos (c : Nat) : 0 < mult c := by
  induction c with
  | zero => decide
  | succ c ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem divides_mult {d c : Nat} (hd : 0 < d) (hc : d ≤ c) : d ∣ mult c := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases e : d=c+1
    · subst d; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

/-- At arbitrarily large square targets n=w*w, every right slot of every selected
chain is composite, including the first or truncated last start block. -/
theorem square_obstruction (lower : Nat) :
    ∃ w : Nat, lower < w ∧ ∀ b x L : Nat, b*w+6 ≤ x →
      x+6*(L-1)+18 ≤ w*w → L ≤ 4 → Earliest (w*w) w b x L →
      ∀ k : Fin L, ∀ j : Fin 4,
        let v := 2*(w*w)-rightOffset x k j
        1 < v.gcd w ∧ v.gcd w < v ∧ v.gcd w ∣ v := by
  let C := 510563
  let w := (lower+C+1)*mult C
  have hw : lower+C+1 ≤ w := Nat.le_mul_of_pos_right _ (mult_pos _)
  have hwC : 510563 < w := by dsimp [C] at hw; omega
  refine ⟨w, by omega, ?_⟩
  intro b x L low sep len first k j
  have hk := k.isLt
  have hj := j.isLt
  have bound := relative_start_bound first sep
  let d := x-b*w+6*(k.val+3-j.val)
  have lo : 6 ≤ d := by dsimp [d]; omega
  have hi : d ≤ C := by dsimp [d,C]; omega
  have dw : d ∣ w := Nat.dvd_mul_left_of_dvd (divides_mult (by omega) hi) _
  have off : rightOffset x k j = b*w+d := by dsimp [d,rightOffset]; omega
  have enough : rightOffset x k j ≤ w*w := by unfold rightOffset; omega
  let v := 2*(w*w)-rightOffset x k j
  have dv : d ∣ v := by
    dsimp [v]
    rw [off]
    exact Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd dw w) 2)
      (Nat.dvd_add (Nat.dvd_mul_left_of_dvd dw b) (Nat.dvd_refl _))
  have big : w < v := by
    have twice : 2*w ≤ w*w := Nat.mul_le_mul_right w (by omega)
    dsimp [v]
    omega
  have wp : 0 < w := by omega
  have dg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right v wp) (Nat.dvd_gcd dv dw)
  have upper := Nat.gcd_le_right v wp
  exact ⟨Nat.lt_of_lt_of_le (show 1 < d by omega) dg, Nat.lt_of_le_of_lt upper big, Nat.gcd_dvd_left v w⟩

#print axioms shift_score
#print axioms relative_start_bound
#print axioms square_obstruction

end A240712.Round24.SelectorSquares
