import Mathlib.Init

/-!
Erdős 743, AD92. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Extends the AD91 counting method with two simultaneous cycles of payments.
Uses the AD89 and ER10–11 grid bounds as geometric inputs. The verification
of the affine charts and the interpretation as IsPacking remain external.
-/

namespace E743.TwinCuts

/-- Collect the changed edges, one per row, leaving all other edges in place. -/
def interleave {E : Type} : List E → List (List E) → List E
  | a :: l, p :: ps => a :: (p ++ interleave l ps)
  | l, ps => l ++ ps.flatten

theorem collect {E : Type} (l : List E) (ps : List (List E)) :
    (interleave l ps).Perm (l ++ ps.flatten) := by
  induction l generalizing ps with
  | nil => cases ps <;> exact List.Perm.refl _
  | cons a l ih =>
    cases ps with
    | nil => exact List.Perm.refl _
    | cons p ps =>
      simp only [interleave, List.cons_append, List.flatten_cons]
      apply List.Perm.cons
      refine ((ih ps).append_left p).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm

/-- Simultaneous cycles can share the active row by partitioning it into
chunks. Their payment edges need not have the same pivot or cycle length. -/
theorem two_cycles {E : Type} (x y : E) (s t : List E) (p q : List (List E)) :
    (interleave (x :: s) p ++ interleave (y :: t) q).Perm
      (interleave (s ++ [x]) p ++ interleave (t ++ [y]) q) := by
  have one (a : E) (l : List E) (ps : List (List E)) :
      (interleave (a :: l) ps).Perm (interleave (l ++ [a]) ps) := by
    refine (collect _ _).trans (List.Perm.trans ?_ (collect _ _).symm)
    exact List.Perm.append_right _ (show ([a] ++ l).Perm (l ++ [a]) from List.perm_append_comm)
  exact (one x s p).append (one y t q)

/-- The middle choice has one cut on either side. -/
theorem center (a b c d : Nat) (ha : 2 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let x := a - 2
    let e := a + b - 1
    let y := a + b + c
    let h := a + b + c + d - 1
    x + 2 ≤ e ∧ e + 2 ≤ y ∧ y ≤ h ∧
    (x + 2, e - (x + 1), y - 1 - e, h - y + 1) = (a,b,c,d) := by
  dsimp
  simp only [Prod.mk.injEq]
  omega

/-- Reuse of AD91 preimages for an arbitrary list of resource tracks. -/
theorem preimages {α : Type} (f : Nat → α) (L : Nat)
    (mono : ∀ i j, i ≤ L → j ≤ L → f i = f j → i = j)
    (b : List α) :
    ∃ bad : List Nat, bad.length ≤ b.length ∧ ∀ i, i ≤ L → f i ∈ b → i ∈ bad := by
  induction b with
  | nil => exact ⟨[], by simp⟩
  | cons a b ih =>
    obtain ⟨u, hu, sub⟩ := ih
    by_cases h : ∃ j, j ≤ L ∧ f j = a
    · obtain ⟨j, hj, eq⟩ := h
      refine ⟨j :: u, by simpa using hu, ?_⟩
      intro i hi hf
      rcases List.mem_cons.mp hf with ha|hb
      · exact List.mem_cons.mpr (.inl (mono i j hi hj (ha.trans eq.symm)))
      · exact List.mem_cons.mpr (.inr (sub i hi hb))
    · refine ⟨u, by simp only [List.length_cons]; omega, ?_⟩
      intro i hi hf
      rcases List.mem_cons.mp hf with ha|hb
      · exact False.elim (h ⟨i, hi, ha⟩)
      · exact sub i hi hb

def Mobile {α : Type} (L : Nat) (fs : List (Nat → α)) : Prop :=
  ∀ f ∈ fs, ∀ i j, i ≤ L → j ≤ L → f i = f j → i = j

theorem tracks {α : Type} (L : Nat) (fs : List (Nat → α)) (cost : List α)
    (h : Mobile L fs) :
    ∃ bad : List Nat, bad.length ≤ fs.length * cost.length ∧
      ∀ i, i ≤ L → i ∉ bad → ∀ f ∈ fs, f i ∉ cost := by
  induction fs with
  | nil => exact ⟨[], by simp⟩
  | cons f fs ih =>
    obtain ⟨a,ha,sa⟩ := preimages f L (h f (by simp)) cost
    obtain ⟨b,hb,sb⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    refine ⟨a ++ b, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    intro i hi hfree g hg
    simp only [List.mem_append, not_or] at hfree
    rcases List.mem_cons.mp hg with rfl | inTail
    · exact fun hit => hfree.1 (sa i hi hit)
    · exact sb i hi hfree.2 g inTail

/-- The internal vetoes include all pairs of rows and all pairs of fees,
and at most one remaining vertical obstruction on the long side. -/
theorem simultaneous {α β : Type} (t : Nat) (ht : 1 ≤ t)
    (rows : List (Nat → α)) (fees : List (Nat → β))
    (r : List α) (s : List β) (intrinsic : List Nat)
    (hr : rows.length ≤ 7) (hs : fees.length ≤ 6)
    (br : r.length ≤ 7*t) (bs : s.length ≤ 7*t)
    (bi : intrinsic.length ≤ 21+15+1)
    (mr : Mobile (128*t) rows) (ms : Mobile (128*t) fees) :
    ∃ i, i ≤ 128*t ∧ i ∉ intrinsic ∧ (∀ f ∈ rows, f i ∉ r) ∧ (∀ f ∈ fees, f i ∉ s) := by
  obtain ⟨a,ha,sa⟩ := tracks _ _ r mr
  obtain ⟨b,hb,sb⟩ := tracks _ _ s ms
  have h₁ := Nat.le_trans ha (Nat.mul_le_mul hr br)
  have h₂ := Nat.le_trans hb (Nat.mul_le_mul hs bs)
  apply Classical.byContradiction
  intro h
  have sub : List.range (128*t+1) ⊆ intrinsic ++ a ++ b := by
    intro i hi
    have le := Nat.le_of_lt_succ (List.mem_range.mp hi)
    apply Classical.byContradiction
    intro no
    simp only [List.mem_append, not_or] at no
    exact h ⟨i, le, no.1.1, sa i le no.1.2, sb i le no.2⟩
  have len := List.Nodup.length_le_of_subset (List.nodup_range) sub
  simp only [List.length_range, List.length_append] at len
  omega

def Safe (m g k : Nat) : Prop :=
  (g ≤ k ∧ 2*k+g ≤ m) ∨ (k+g ≤ m ∧ m+g ≤ 2*k) ∨
  (m+g ≤ k ∧ 2*k+g ≤ 3*m) ∨ (k+g ≤ 2*m ∧ 3*m+g ≤ 2*k)

theorem windows (m g k : Nat) (big : 8*g < m)
    (inside : k+2*g < 2*m) : Safe m g k ∨ Safe m g (k+2*g) := by
  unfold Safe
  omega

theorem room (m t h : Nat) (ht : 1 ≤ t) (big : 524288*t ≤ 2*m)
    (size : 512*(h+1) ≤ 2*m) :
    let g := 8*(h+1)+16*(128*t)
    let T := 2*m-h-3
    8*g < m ∧ 793 ≤ T ∧ g/2+128*t+1 ≤ 31*T/3072 ∧
    28*t+3 < 31*T/3072 ∧ 896*t+2 ≤ m := by
  dsimp
  omega

theorem small (n t h : Nat) (ht : 1 ≤ t) (big : 524288*t ≤ n)
    (low : h ≤ 896*t+1) : 512*(h+1) ≤ n := by omega

theorem large (t S : Nat) (ht : 0 < t) (big : 896*t ≤ S) :
    384 ≤ S ∧ t ≤ S/384 ∧ 14*t ≤ S/64 ∧ 14*t ≤ 5*S/192 ∧
    14*t < 1 + S/48 := by omega

end E743.TwinCuts
