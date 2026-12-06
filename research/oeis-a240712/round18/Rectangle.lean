import Shared
namespace A240712.Round18
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- Row number h=0,...,4 corresponds to target T+6(h−2) (signed offset). -/
def active (u v h i : ℕ) : Bool :=
  let s := h+1
  i≤s && s-i<4 && u.testBit i && v.testBit (s-i)
def row (u v h : ℕ) := (List.range 4).filter (active u v h)
def goodRow (u v h : ℕ) : Bool :=
  let r := row u v h
  r.all (fun i => (!(h==1 || h==2 || h==3) || !r.contains (i+1)) &&
    (!(h==0 || h==2 || h==4) || !r.contains (i+2)))
def score (u v : ℕ) := ((List.range 5).map (fun h => (row u v h).length)).sum
theorem rectangle_bound : ∀ u v : Fin 16,
    ((List.range 5).all (goodRow u v) = true) → score u v ≤ 7 := by decide
theorem rectangle_attained : (List.range 5).all (goodRow 11 11) = true ∧
    score 11 11 = 7 := by decide
/-- The row-soundness premise only needs genuine ordered partitions at the
active positions. Setting bits from the actual primes provides such rows when
x+18 ≤ y. The bound transfers to the original target without a density premise. -/
theorem rectangle_forces {u v : Fin 16} {x y : ℕ}
    (sound : ∀ h<5, ∀ i ∈ row u v h, Round17.Part (x+y+6*(h+1)) (x+6*i))
    (many : 7<score u v) :
    Covered Nat.Prime 6 (x+y+18) ∨ Covered Nat.Prime 12 (x+y+18) := by
  by_contra hf
  have no6 : ¬ Covered Nat.Prime 6 (x+y+18) := fun hh => hf (Or.inl hh)
  have no12 : ¬ Covered Nat.Prime 12 (x+y+18) := fun hh => hf (Or.inr hh)
  have valid : (List.range 5).all (goodRow u v) = true := by
    apply List.all_eq_true.mpr
    intro h hh
    have hb := List.mem_range.mp hh
    unfold goodRow
    apply List.all_eq_true.mpr
    intro i hi
    have excludes (d : ℕ) (hn : ¬Covered Nat.Prime (6*d) (x+y+18))
        (offset : x+y+18+6*d=x+y+6*(h+1) ∨ x+y+18=x+y+6*(h+1) ∨
          x+y+18=x+y+6*(h+1)+6*d) : i+d ∉ row u v h := by
      intro hmore
      obtain ⟨q,hp,hq,ho,hs⟩ := sound h hb i hi
      obtain ⟨r,ha,hr,ho',hs'⟩ := sound h hb (i+d) hmore
      exact hn ⟨_,⟨_,_,_,_,hp,hq,ha,hr,ho,ho',hs,hs',by omega⟩,offset⟩
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff]
    by_cases a : h=1 ∨ h=2 ∨ h=3
    · have e := excludes 1 no6 (by omega)
      by_cases b : h=0 ∨ h=2 ∨ h=4
      · have f := excludes 2 no12 (by omega)
        simp_all
      · simp_all
    · have f := excludes 2 no12 (by omega)
      simp_all
  exact (Nat.not_lt_of_ge (rectangle_bound u v valid)) many
#print axioms rectangle_forces
#print axioms rectangle_bound
#print axioms rectangle_attained
end A240712.Round18
