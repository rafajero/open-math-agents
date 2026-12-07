import Std
namespace A240712.Round32750
/-- For two prime right endpoints separated by 12, hit means its
complement is prime, and safe means that complement has no prime 6-neighbour.
A double hit gives a homogeneous partition; an unsafe hit gives a mixed one. -/
theorem pair_capacity (x y u v : Bool)
    (noHom : ¬(x = true ∧ y = true))
    (sx : x = true → u = true) (sy : y = true → v = true) :
    x.toNat + y.toNat ≤ (u || v).toNat := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp_all
theorem sum_capacity (xs : List (Nat × Nat))
    (h : ∀ t ∈ xs, t.1 ≤ t.2) :
    (xs.map Prod.fst).sum ≤ (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h t (by simp)) (ih (fun v hv => h v (by simp [hv])))
#print axioms pair_capacity
#print axioms sum_capacity
end A240712.Round32750
