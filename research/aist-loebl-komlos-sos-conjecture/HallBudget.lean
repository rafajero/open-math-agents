/- Erdős 580, OH12. Rafael Jerônimo de Lima e Silva with Codex.
Finite numerical core of the two-reserve argument. No graph or
probability assertion is made by these auxiliary statements. -/

namespace E580.OH12.Budget

/-- Number of options, including the initial representative. -/
def options (p t : Nat) : Nat := if p ≤ 3*t then 3 else 2

/-- A suffix with at most 2t occupied positions blocks k-1 disjoint
alternatives per active dependent. That price and the cost of constructing
the options have to hold for exactly the same k. -/
theorem simultaneous (p t z r : Nat) (hp : p ≤ z) (hr : r ≤ p)
    (blocked : (options p t - 1) * r ≤ 2*t) :
    2*r ≤ t+p ∧ 2*z + (options p t - 1)*p ≤ 3*(z+t) := by
  unfold options at *
  split at blocked <;> split <;> simp_all <;> omega

/-- One bound for the number of free rows minus twice the bad-list budget
in both tests. The initial test pays for t removed rows. The reconstruction
instead pays for m large connectors and r blocked dependent triples. -/
theorem bothMargins (a z t p m r vC vA sC sA err : Nat)
    (hp : p ≤ z) (hr : r ≤ p)
    (blocked : (options p t - 1) * r ≤ 2*t)
    (baseRows : a + 2*m + p ≤ vC + t + 3*z + err)
    (allRows : a + 2*m + p ≤ vA + 3*z + err)
    (baseLoss : sC ≤ t + err)
    (allLoss : sA ≤ t + m + r + err) :
    2*sC + a ≤ vC + 3*(z+t) + 3*err ∧
    2*sA + a ≤ vA + 3*(z+t) + 3*err ∧
    2*z + (options p t - 1)*p ≤ 3*(z+t) := by
  obtain ⟨one,two⟩ := simultaneous p t z r hp hr blocked
  exact ⟨by omega,by omega,two⟩

/-- Savings at later heavy columns, with J the first and largest demand. -/
theorem heavySupply (j J free : Nat) (large : 3 ≤ j) (first : j ≤ J)
    (supply : j + 2*(J-3) + 2*(j-3) + 12 ≤ free) : 5*j ≤ free := by
  omega

inductive Pays {I V : Type} (good : I → V → Prop) : List I → List V → Prop
  | nil : Pays good [] []
  | cons {i v is vs} : good i v → Pays good is vs → Pays good (i :: is) (v :: vs)

/-- An arbitrary collection of menus survives deferred payment, even
when all menus coincide. For each remaining demand the menu supplies
a point outside any list of fewer than b+2t excluded vertices. -/
theorem postpone {I V : Type} (good : I → V → Prop) (b t : Nat)
    (rich : ∀ i (D : List V), List.length D < b + 2*t → ∃ x, good i x ∧ x ∉ D)
    (rows : List I) (spent : List V) (room : rows.length + spent.length ≤ b + 2*t) :
    ∃ xs : List V, Pays good rows xs ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∉ spent := by
  induction rows generalizing spent with
  | nil => exact ⟨[], .nil, .nil, by simp⟩
  | cons i rows ih =>
    simp only [List.length_cons] at room
    obtain ⟨x,hx,unused⟩ := rich i spent (by omega)
    obtain ⟨xs,legal,distinct,dis⟩ := ih (x :: spent) (by simp only [List.length_cons]; omega)
    refine ⟨x :: xs, .cons hx legal, List.nodup_cons.mpr ⟨?_,distinct⟩, ?_⟩
    · intro h
      exact dis x h (by simp)
    · intro y h
      rcases List.mem_cons.mp h with rfl | hy
      · exact unused
      · exact fun h => dis y hy (List.mem_cons_of_mem _ h)

end E580.OH12.Budget
