/- Rafael Jerônimo de Lima e Silva with Codex. Burr REC14.
   The repair list counts repeated deletions conservatively. Each support
   lists distinct centers in the graph application. No probabilistic or
   critical graph hypotheses are asserted by this deterministic module. -/
namespace BurrREC14
variable {V : Type}

structure Group (V : Type) where
  seats : List V
  need : Nat
  enough : need ≤ seats.length

def free (p : V → Bool) (g : Group V) :=
  (g.seats.filter (fun v => !(p v))).length

def fixList (p : V → Bool) (g : Group V) :=
  (g.seats.filter p).take (g.need - free p g)

def cost (active window : V → Bool) (g : Group V) :=
  if free active g < g.need then min g.need (g.seats.filter window).length else 0

theorem splitCount (p : V → Bool) (l : List V) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    cases h : p v <;> simp [h] <;> omega

theorem freeMono (a p : V → Bool) (hp : ∀ x, p x = true → a x = true)
    (g : Group V) : free a g ≤ free p g := by
  unfold free
  suffices ∀ l : List V, (l.filter (fun v => !(a v))).length ≤
      (l.filter (fun v => !(p v))).length from this _
  intro l
  induction l with
  | nil => exact Nat.le_refl _
  | cons v l ih =>
    have h := hp v
    cases ha : a v <;> cases hb : p v <;> simp [ha,hb] at h ⊢ <;> omega

theorem repair (p : V → Bool) (g : Group V) :
    (fixList p g).length = g.need - free p g ∧
    g.need ≤ free p g + (fixList p g).length ∧
    ∀ v ∈ fixList p g, v ∈ g.seats ∧ p v = true := by
  have h := splitCount p g.seats
  have e := g.enough
  have t : (fixList p g).length = g.need - free p g := by
    unfold fixList free
    rw [List.length_take]
    omega
  refine ⟨t, by omega, ?_⟩
  intro v hv
  exact List.mem_filter.mp (List.take_subset _ _ hv)

theorem oneWindow (a p w : V → Bool) (hp : ∀ x, p x = true → a x = true)
    (g : Group V) : ((fixList p g).filter w).length ≤ cost a w g := by
  have c := freeMono a p hp g
  have r := (repair p g).1
  have b := List.length_filter_le w (fixList p g)
  have s : List.Sublist (fixList p g) g.seats :=
    (List.take_sublist _ _).trans List.filter_sublist
  have z := (s.filter w).length_le
  unfold cost
  split <;> omega

theorem allWindows (a p : V → Bool) (hp : ∀ x, p x = true → a x = true)
    (gs : List (Group V)) :
    ∃ moves : List V, (∀ g ∈ gs, List.Sublist (fixList p g) moves) ∧
      ∀ w : V → Bool, (moves.filter w).length ≤ (gs.map (cost a w)).sum := by
  induction gs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons g gs ih =>
    obtain ⟨l, h, b⟩ := ih
    refine ⟨fixList p g ++ l, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with hd | hd
      · subst d
        exact List.sublist_append_left _ _
      · exact (h d hd).trans (List.sublist_append_right _ _)
    · intro w
      rw [List.filter_append, List.length_append, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (oneWindow a p w hp g) (b w)

theorem rootLoad (m total slots : Nat) (pos : 0 < m)
    (partition : 44*total = 2*m) (touch : 184*m ≤ 100*44*slots) :
    3*m < 100000*slots := by
  omega

theorem staticCut (q : Nat) (h : 1 ≤ q) :
    44*q < 38*18*q := by omega

theorem markovMargin (mass : Nat) (cap : mass ≤ 5000) :
    9*1000000000 < 2*200000*(30000-mass) := by omega
end BurrREC14
