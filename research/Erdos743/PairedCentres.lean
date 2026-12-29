import Mathlib.Init

/-!
Erdős 743, AD93. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Short trees with two prescribed pairs of arms. The cut identities, a
common progression in the long chart and the typed selection are proved
here. AD89/91/92 and ER10/11 supply earlier ingredients. The geometric
certificates and the translation to IsPacking are external.
-/

namespace E743.PairedCentres

/-- Counts outside the central segment when the cut at the left comes first.
The whole segment [e,f] is to the right of both removed edges. -/
theorem leftTwo (a b c d p : Nat) (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) :
    let e := a + b + c - 1
    let f := e + p
    let h := a + b + c + d + p - 1
    let x := a - 2
    let y := a + b - 2
    x < y ∧ y + 1 < e ∧ f < h ∧
    (x + 2, y - x, e - y - 1, h - f, f - e) = (a,b,c,d,p) := by
  dsimp
  simp only [Prod.mk.injEq]
  omega

/-- One removed edge on each side. The restored mark extends the first block. -/
theorem opposite (a b c d p : Nat) (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) :
    let e := a + b - 1
    let f := e + p
    let h := a + b + c + d + p - 1
    let x := a - 2
    let y := f + c + 1
    x + 1 < e ∧ f + 1 < y ∧ y ≤ h ∧
    (x + 2, e - x - 1, y - f - 1, h - y + 1, f - e) = (a,b,c,d,p) := by
  dsimp
  simp only [Prod.mk.injEq]
  omega

/-- This orientation also permits a unit arm supplied by the restored mark. -/
theorem rightTwo (a b c d p : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) :
    let e := a - 1
    let f := e + p
    let h := a + b + c + d + p - 1
    let x := f + b + 1
    let y := x + c
    f + 1 < x ∧ x < y ∧ y ≤ h ∧
    (e + 1, x - f - 1, y - x, h - y + 1, f - e) = (a,b,c,d,p) := by
  dsimp
  simp only [Prod.mk.injEq]
  omega

/-- Two blocks are already adjacent to the two endpoints. When their
pair identifiers differ, the unique remaining block of each type is forced. -/
theorem partners (e f x y : Nat) (he : e ≤ 1) (hf : f ≤ 1)
    (hx : x ≤ 1) (hy : y ≤ 1) (distinct : e ≠ f) (two : e + f + x + y = 2) :
    (x = e ∧ y = f) ∨ (x = f ∧ y = e) := by
  omega

/-- Fix the rightmost multiple of four on the long side.
All short profiles of the given order have the same primary progression. -/
theorem commonBand (n t h : Nat) (ht : 0 < t)
    (large : 40000*t ≤ n) (short : 64*(h+1) ≤ n) :
    let T := n - h - 3
    let q := 4 * (5200*T / 24576)
    let k := n - 1 - q
    let G := 8*(h+1) + 16*(66*t)
    39000*t ≤ T ∧ 6144*h ≤ 100*T ∧ 256*G ≤ 39*n ∧
    39*n ≤ 256*k ∧ 256*k ≤ 44*n ∧ G ≤ k ∧ 2*k + G ≤ n/2 ∧
    24576*(76*t) ≤ 48*T ∧
    ∀ i, i ≤ 66*t →
      5152*T ≤ 6144*(q - 4*i) ∧ 6144*(q - 4*i) ≤ 5200*T ∧
      q - 4*i + (k + 4*i) = n-1 ∧ (q - 4*i) % 4 = 0 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals omega

theorem oddStart (n q : Nat) (even : n % 2 = 0) (four : q % 4 = 0)
    (lt : q < n) : (n - 1 - q) % 2 = 1 := by omega

/-- ER11 and ER10 are used before any short group spends flexible resources. -/
theorem firstStage (n t s : Nat) (ht : 0 < t) (large : 40000*t ≤ n)
    (hs : n < 64*s) :
    let z := s - 3
    384 ≤ z ∧ t ≤ z/384 ∧ 6*t ≤ z/64 ∧ 6*t ≤ 5*z/192 ∧ 6*t < 1 + z/48 := by
  dsimp
  omega

/-- The proof of AD91 preimages, with independent row and label types. -/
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

def Avoids {α β : Type} (fs : List (Nat → α)) (gs : List (Nat → β))
    (r : List α) (s : List β) (i : Nat) : Prop :=
  (∀ f ∈ fs, f i ∉ r) ∧ (∀ g ∈ gs, g i ∉ s)

theorem select {α β : Type} (L : Nat) (fs : List (Nat → α)) (gs : List (Nat → β))
    (r : List α) (s : List β) (bad : List Nat)
    (mf : Mobile L fs) (mg : Mobile L gs)
    (budget : fs.length * r.length + gs.length * s.length + bad.length ≤ L) :
    ∃ i, i ≤ L ∧ i ∉ bad ∧ Avoids fs gs r s i := by
  obtain ⟨a,ha,sa⟩ := tracks _ _ r mf
  obtain ⟨b,hb,sb⟩ := tracks _ _ s mg
  apply Classical.byContradiction
  intro h
  have sub : List.range (L+1) ⊆ bad ++ a ++ b := by
    intro i hi
    have le := Nat.le_of_lt_succ (List.mem_range.mp hi)
    apply Classical.byContradiction
    intro no
    simp only [List.mem_append, not_or] at no
    exact h ⟨i, le, no.1.1, sa i le no.1.2, sb i le no.2⟩
  have len := List.Nodup.length_le_of_subset (List.nodup_range) sub
  simp only [List.length_range, List.length_append] at len
  omega

/-- Select the short side once. For every admissible long chart supplied
afterwards, avoid both prior costs and the resources of the actual short side. -/
theorem adaptive {α β : Type} (t : Nat) (ht : 0 < t)
    (fs : List (Nat → α)) (gs : List (Nat → β)) (r : List α) (s : List β)
    (hf : fs.length ≤ 6) (hg : gs.length ≤ 5)
    (hr : r.length + fs.length ≤ 6*t) (hs : s.length + gs.length ≤ 6*t)
    (mf : Mobile (66*t) fs) (mg : Mobile (66*t) gs) :
    ∃ i, i ≤ 66*t ∧ Avoids fs gs r s i ∧
      ∀ (u : List (Nat → α)) (v : List (Nat → β)) (bad : List Nat),
      u.length ≤ 2 → v.length ≤ 2 → bad.length ≤ 6 →
      Mobile (76*t-1) u → Mobile (76*t-1) v →
      ∃ j, j ≤ 76*t-1 ∧ j ∉ bad ∧
        Avoids u v (r ++ fs.map (fun f => f i)) (s ++ gs.map (fun g => g i)) j := by
  have a := Nat.mul_le_mul hf (show r.length ≤ 6*t by omega)
  have b := Nat.mul_le_mul hg (show s.length ≤ 6*t by omega)
  obtain ⟨i, hi, _, good⟩ := select _ fs gs r s [] mf mg (by simp; omega)
  refine ⟨i, hi, good, ?_⟩
  intro u v bad hu hv hb mu mv
  apply select _ _ _ _ _ _ mu mv
  simp only [List.length_append, List.length_map]
  have c := Nat.mul_le_mul hu hr
  have d := Nat.mul_le_mul hv hs
  omega

end E743.PairedCentres
