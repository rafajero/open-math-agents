import Mathlib.Init

/-!
Erdős 743, AD91. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Credits: AD88–90 and ER06–11, including the ER11 primary reservation.
These are local and selection lemmas. The affine path certificates,
their graph interpretation and the passage to IsPacking are external.
-/

namespace E743.MobileRelay

/-- The short row and the two donors exchange exactly the same edge multiset.
Here a, b, c stand for XD, XY, XZ. The lists hold the untouched edges. -/
theorem relay {E : Type} (a b c : E) (p q r : List E) :
    ((a :: p) ++ (b :: q) ++ (c :: r)).Perm ((b :: p) ++ (c :: q) ++ (a :: r)) := by
  have collect (x y z : E) :
      ((x :: p) ++ (y :: q) ++ (z :: r)).Perm (x :: y :: z :: (p ++ q ++ r)) := by
    simp only [List.cons_append, List.append_assoc]
    apply List.Perm.cons
    exact (List.perm_middle).trans (List.Perm.cons _ (by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_middle))
  apply (collect a b c).trans
  refine List.Perm.trans ?_ (collect b c a).symm
  exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))

/-- Even nonzero increments preserve injectivity after the two-to-one fold. -/
theorem fold_inj (m a b : Nat) (ha : a < 2*m) (hb : b < 2*m)
    (par : a % 2 = b % 2) (eq : min a (2*m-1-a) = min b (2*m-1-b)) :
    a = b := by omega

/-- The inner two quarter points use a doubled distance in the cone inequalities. -/
def Safe (m g k : Nat) : Prop :=
  (g ≤ k ∧ 2*k+g ≤ m) ∨ (k+g ≤ m ∧ m+g ≤ 2*k) ∨
  (m+g ≤ k ∧ 2*k+g ≤ 3*m) ∨ (k+g ≤ 2*m ∧ 3*m+g ≤ 2*k)

theorem quarters (m t h k : Nat) (ht : 0 < t) (large : 90000*t ≤ 2*m)
    (small : h ≤ 384*t+1) (inside : k+3400*t < 2*m) :
    Safe m (4*(h+1)+8*(16*t)) k ∨ Safe m (4*(h+1)+8*(16*t)) (k+3400*t) := by
  unfold Safe
  omega

theorem grid (m t h : Nat) (ht : 0 < t) (large : 90000*t ≤ 2*m)
    (small : h ≤ 384*t+1) :
    793 ≤ 2*m-h-3 ∧ 850*t + 16*t + 1 ≤ 248*(2*m-h-3)/(4*6144) ∧
    12*t+3 < 248*(2*m-h-3)/(4*6144) := by omega

/-- One inverse image per occupied resource on each injective track. -/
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

/-- Three varying sources, two varying payments and the two internal vetoes.
A missing donor can be represented by a repeated track. -/
theorem reserve {α β : Type} (t : Nat) (p q r : Nat → α) (u v : Nat → β)
    (lines : List α) (fees : List β) (internal : List Nat)
    (hr : lines.length < 3*t) (hf : fees.length ≤ 3*t) (hi : internal.length ≤ 2)
    (inj : ∀ f ∈ [p,q,r], ∀ i j, i ≤ 16*t → j ≤ 16*t → f i = f j → i = j)
    (pay : ∀ f ∈ [u,v], ∀ i j, i ≤ 16*t → j ≤ 16*t → f i = f j → i = j) :
    ∃ i, i ≤ 16*t ∧ i ∉ internal ∧ p i ∉ lines ∧ q i ∉ lines ∧ r i ∉ lines ∧
      u i ∉ fees ∧ v i ∉ fees := by
  obtain ⟨a,ha,sa⟩ := preimages p _ (inj p (by simp)) lines
  obtain ⟨b,hb,sb⟩ := preimages q _ (inj q (by simp)) lines
  obtain ⟨c,hc,sc⟩ := preimages r _ (inj r (by simp)) lines
  obtain ⟨d,hd,sd⟩ := preimages u _ (pay u (by simp)) fees
  obtain ⟨e,he,se⟩ := preimages v _ (pay v (by simp)) fees
  apply Classical.byContradiction
  intro h
  have sub : List.range (16*t+1) ⊆ internal ++ a ++ b ++ c ++ d ++ e := by
    intro i hmem
    have hle : i ≤ 16*t := Nat.le_of_lt_succ (List.mem_range.mp hmem)
    apply Classical.byContradiction
    intro no
    simp only [List.mem_append, not_or] at no
    exact h ⟨i, hle, no.1.1.1.1.1, fun w => no.1.1.1.1.2 (sa i hle w),
      fun w => no.1.1.1.2 (sb i hle w), fun w => no.1.1.2 (sc i hle w),
      fun w => no.1.2 (sd i hle w), fun w => no.2 (se i hle w)⟩
  have bad := List.Nodup.length_le_of_subset (List.nodup_range) sub
  simp only [List.length_range, List.length_append] at bad
  omega

theorem lists (t S d : Nat) (ht : 0 < t) (large : 384*t ≤ S) (pairs : 2*d ≤ t) :
    384 ≤ S ∧ d ≤ S/384 ∧ 6*t ≤ S/64 ∧ 6*t ≤ 5*S/192 ∧
    6*t < 1 + S/48 := by omega


/-- The two possible equations for a folded collision cannot both occur
on tracks of constant parity. Each admissible equation costs at most one cut. -/
theorem collision (m i j a b c d : Nat)
    (ha : a < 2*m) (hb : b < 2*m) (hc : c < 2*m) (hd : d < 2*m)
    (h₁ : a % 2 = c % 2) (h₂ : b % 2 = d % 2)
    (diff : a = b → c = d → i = j)
    (sumEq : a+b+1 = 2*m → c+d+1 = 2*m → i = j)
    (e : min a (2*m-1-a) = min b (2*m-1-b))
    (f : min c (2*m-1-c) = min d (2*m-1-d)) :
    i = j := by
  by_cases h : a % 2 = b % 2
  · exact diff (fold_inj m a b ha hb h e) (fold_inj m c d hc hd (by omega) f)
  · apply sumEq <;> omega

/-- After the primary is fixed, a full horizontal slice survives the remaining
typed costs. The three intrinsic exclusions are counted only in this slice. -/
theorem finish (t w : Nat) (hw : 12*t+3 < w)
    (bad : Nat → Prop) (a b c d x : List Nat)
    (size : a.length ≤ 3*t ∧ b.length ≤ 3*t ∧ c.length ≤ 3*t ∧
      d.length ≤ 3*t ∧ x.length ≤ 3)
    (hit : ∀ i, i < w → bad i → i ∈ a ++ b ++ c ++ d ++ x) :
    ∃ i, i < w ∧ ¬ bad i := by
  apply Classical.byContradiction
  intro h
  have sub : List.range w ⊆ a ++ b ++ c ++ d ++ x := by
    intro i hi
    have lt := List.mem_range.mp hi
    exact hit i lt (Classical.byContradiction fun no => h ⟨i, lt, no⟩)
  have badSize := List.Nodup.length_le_of_subset (List.nodup_range) sub
  simp only [List.length_range, List.length_append] at badSize
  omega

end E743.MobileRelay
