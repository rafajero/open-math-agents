/- Rafael Jerônimo de Lima e Silva and Codex, Burr REC14.
   An ordered list of common centers is split into a repair prefix and a
   remainder. The prefix is eligible like any other part before retention.
   A test may use a different sublist in each window. -/
namespace BurrREC14
variable {V : Type}

def vacancies (p : V → Bool) (l : List V) := (l.filter (fun x => !(p x))).length

theorem vacanciesLower (p a : V → Bool) (b : ∀ x, p x = true → a x = true)
    (l : List V) : vacancies a l ≤ vacancies p l := by
  unfold vacancies
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have h := b x
    cases ha : a x <;> cases hp : p x <;> simp [ha,hp] at h ⊢ <;> omega

theorem repairPrefix (l extra : List V) (d : Nat) (hd : d ≤ l.length)
    (p : V → Bool) :
    ∃ moves : List V, List.Sublist moves (l.filter p) ∧
      moves.length = d - vacancies p (l ++ extra) ∧
      d ≤ vacancies p (l ++ extra) + moves.length ∧
      ∀ (a w : V → Bool) (test : List V), (∀ x, p x = true → a x = true) →
        List.Sublist test (l ++ extra) →
        (moves.filter w).length ≤
          if vacancies a test < d then (l.filter w).length else 0 := by
  have split : (l.filter p).length + vacancies p l = l.length := by
    clear hd
    induction l with
    | nil => rfl
    | cons x xs ih =>
      unfold vacancies at *
      cases h : p x <;> simp [h] <;> omega
  have m : vacancies p l ≤ vacancies p (l ++ extra) := by
    unfold vacancies
    exact ((List.sublist_append_left l extra).filter _).length_le
  let moves := (l.filter p).take (d - vacancies p (l ++ extra))
  have len : moves.length = d - vacancies p (l ++ extra) := by
    unfold moves
    rw [List.length_take]
    omega
  have sub : List.Sublist moves (l.filter p) := List.take_sublist _ _
  refine ⟨moves, sub, len, by omega, ?_⟩
  intro a w test b ts
  have le : vacancies a test ≤ vacancies p (l ++ extra) :=
    Nat.le_trans (vacanciesLower p a b test) ((ts.filter _).length_le)
  split
  · exact ((sub.trans List.filter_sublist).filter w).length_le
  · have := List.length_filter_le w moves
    omega

theorem tightRoot (m normal : Nat) (p : 0 < m)
    (eq : 100*44*normal = 184*m) : 3*m < 100000*normal := by omega

theorem flowForcesOmission (m n : Nat) (pos : 2000000000 ≤ m)
    (rows : 184*m ≤ 100*(n+2)) (flow : 38*100000*n ≤ 44*m) : False := by
  omega
end BurrREC14
