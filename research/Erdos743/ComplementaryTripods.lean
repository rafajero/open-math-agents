import Mathlib.Init

/-!
Rafael Jerônimo de Lima e Silva with OpenAI Codex, Erdős 743, AD89.
Marked endpoint relay for two complementary orders. The Walecki
realization and the affine catalogue are external to these lemmas.
-/
namespace E743.Relay89

/-- Relabelling two attachment sites leaves every edge at the common leaf
assigned to a unique row, provided the original marks were bijective. -/
def swapMark (x y v : Nat) := if v = x then y else if v = y then x else v

theorem involution (x y v : Nat) : swapMark x y (swapMark x y v) = v := by
  unfold swapMark
  by_cases e : v = x <;> by_cases f : v = y <;> by_cases g : y = x <;> simp_all

theorem restore {I : Type} (f : I → Nat) (n x y : Nat) (hx : x < n) (hy : y < n)
    (unique : ∀ v, v < n → ∃ i, f i = v ∧ ∀ j, f j = v → j = i) :
    ∀ v, v < n → ∃ i, swapMark x y (f i) = v ∧ ∀ j, swapMark x y (f j) = v → j = i := by
  intro v hv
  obtain ⟨i, hi, h⟩ := unique (swapMark x y v) (by unfold swapMark; split; exact hy; split <;> assumption)
  refine ⟨i, by rw [hi, involution], ?_⟩
  intro j hj
  exact h j (by rw [← hj, involution])

def twiceDist (n t : Nat) := if t % 2 = 0 then t else n + 1 - t

theorem distinct (n b h t : Nat) (he : n % 2 = 0) (hb : 0 < b)
    (hl : b < h) (hu : 2 * h < n) (ht : t = h ∨ t = n - 1 - h) :
    twiceDist n b ≠ twiceDist n t := by
  unfold twiceDist
  split <;> split <;> omega

/-- Conditional on the coordinate alternatives of the two Walecki paths,
only six prescribed endpoint values can obstruct a mark transfer. -/
theorem six (n b h y x fixed inf special plus minus : Nat)
    (Q : Nat → Nat → Nat) (dist : Nat → Nat → Nat)
    (he : n % 2 = 0) (hb : 0 < b) (hl : b < h) (hu : 2 * h < n)
    (short : y = inf ∨ x = inf ∨ x = fixed ∨ dist x y = twiceDist n b)
    (exceptional : x = inf → y = special)
    (back : ∀ t, (t = h ∨ t = n - 1 - h) → Q x t = y →
      x = inf ∨ y = inf ∨ y = plus ∨ y = minus ∨ dist x y = twiceDist n t)
    (t : Nat) (ht : t = h ∨ t = n - 1 - h) (hit : Q x t = y) :
    y ∈ [inf, special, Q fixed h, Q fixed (n - 1 - h), plus, minus] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases short with a|a|a|a
  · exact Or.inl a
  · exact Or.inr (Or.inl (exceptional a))
  · subst x
    rcases ht with rfl|rfl
    · exact Or.inr (Or.inr (Or.inl hit.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hit.symm)))
  · rcases back t ht hit with u|u|u|u|u
    · exact Or.inr (Or.inl (exceptional u))
    · exact Or.inl u
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl u))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr u))))
    · exact False.elim (distinct n b h t he hb hl hu ht (a.symm.trans u))

theorem escape (L F : List Nat) (nd : L.Nodup) (room : F.length < L.length) :
    ∃ i ∈ L, i ∉ F := by
  induction L generalizing F with
  | nil => simp at room
  | cons x xs ih =>
    by_cases hit : x ∈ F
    · obtain ⟨hx,hxs⟩ := List.nodup_cons.mp nd
      have len : (F.erase x).length < xs.length := by
        rw [List.length_erase_of_mem hit]
        have pos := List.length_pos_of_mem hit
        rw [List.length_cons] at room
        omega
      obtain ⟨i,hi,free⟩ := ih (F.erase x) hxs len
      have ne : i ≠ x := fun e => hx (e ▸ hi)
      exact ⟨i,List.mem_cons_of_mem _ hi,fun h => free ((List.mem_erase_of_ne ne).mpr h)⟩
    · exact ⟨x,List.mem_cons_self,hit⟩

theorem choose (P L E : List Nat) (F : Nat → List Nat)
    (p : P.Nodup) (l : L.Nodup) (a : 8 ≤ P.length) (b : 8 ≤ L.length)
    (bad : E.length ≤ 7) (veto : ∀ i ∈ P, i ∉ E → (F i).length ≤ 7) :
    ∃ i ∈ P, i ∉ E ∧ ∃ j ∈ L, j ∉ F i := by
  obtain ⟨i,hi,ok⟩ := escape P E p (by omega)
  exact ⟨i,hi,ok,escape L (F i) l (Nat.lt_of_le_of_lt (veto i hi ok) (by omega))⟩

theorem bounds (n h : Nat) (he : n % 2 = 0) (big : 1590 ≤ n) (u : 2 * h < n) :
    793 ≤ n - h - 3 ∧ h ≤ n - h - 3+1 ∧ 1200 ≤ n - 3 := by omega

theorem grid (S : Nat) (hS : 793 ≤ S) : 8 ≤ (248 * S)/(4 * 6144) := by omega

end E743.Relay89

/-!
Erdős 743, AD90. Rafael Jerônimo de Lima e Silva with OpenAI Codex.
Conditional selection for a pair of complementary tripod orders, using the
AD89 and ER08 grids. The geometric hypotheses and the verification of the
affine cones are external to this module.
-/

namespace E743.Window90

theorem reverseArms (a b c : Nat) (hc : 1 ≤ c) :
    a + 1 + b + (c - 1) = a + b + c ∧ (a + 1 - 1, b, c - 1 + 1) = (a, b, c) := by
  exact ⟨by omega, by simp [Nat.sub_add_cancel hc]⟩

theorem band (m h t : Nat) (room : h + 27 ≤ m)
    (lo : h ≤ t + 7) (hi : t ≤ h + 6) :
    0 < m - (t + 16) ∧ m - (t + 16) + h + 7 ≤ m := by omega

theorem partition (x y z : Nat) :
    (3 + x) + (3 + x + y) + (3 + x + y + z) - 1 =
    8 + (x + y + x + z + y + x) := by omega

theorem bounds (n h : Nat) (big : 2242 ≤ n) (low : h ≤ 1049) :
    1190 ≤ n - h - 3 ∧ h + 27 ≤ n / 2 ∧ 12 ≤ 248 * (n - h - 3) / (4 * 6144) := by
  omega

theorem largePair (h : Nat) (high : 1050 ≤ h) :
    768 ≤ h - 2 ∧ 768 * (2 * 2 + 11) ≤ 11 * (h - 2) := by omega

/-- One of two disjoint windows survives a single vertical veto. -/
theorem windows (start veto : Nat) (good : Nat → Prop)
    (hit : ∀ k, 16 ≤ k → k ≤ start + 36 →
      ∃ j, j ≤ 4 ∧ good (k - 4 * j)) :
    ∃ i, i < 10 ∧ start + 4 * i ≠ veto ∧ good (start + 4 * i) := by
  obtain ⟨a, ha, ga⟩ := hit (start + 16) (by omega) (by omega)
  obtain ⟨b, hb, gb⟩ := hit (start + 36) (by omega) (by omega)
  by_cases h : start + 16 - 4 * a = veto
  · refine ⟨9 - b, by omega, by omega, ?_⟩
    rwa [show start + 4 * (9 - b) = start + 36 - 4 * b by omega]
  · refine ⟨4 - a, by omega, by omega, ?_⟩
    rwa [show start + 4 * (4 - a) = start + 16 - 4 * a by omega]

/-- Each obstruction can hit at most one cut index. -/
theorem escape (bad : Nat → Prop) (v : List Nat)
    (bound : v.length ≤ 11) (cover : ∀ j, j < 12 → bad j → j ∈ v) :
    ∃ j, j < 12 ∧ ¬bad j := by
  apply Classical.byContradiction
  intro h
  have sub : List.range 12 ⊆ v := by
    intro j hj
    have lt := List.mem_range.mp hj
    exact cover j lt (Classical.byContradiction fun e => h ⟨j, lt, e⟩)
  have hl := List.Nodup.length_le_of_subset (List.nodup_range) sub
  simp only [List.length_range] at hl
  omega

end E743.Window90
