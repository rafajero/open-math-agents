import Mathlib.Init

/-!
Erdős 743 AD94, Rafael Jerônimo de Lima e Silva with OpenAI Codex.
The independent supervisor supplied the infinity mark and prefix formula.
ER13.L2 and AD91 motivated the relay, ER14 motivated the moving blocks.
This file proves the local relay selection and global budget bounds.
The geometric forest construction and IsPacking are outside this file.
-/
namespace E743.OddRelay

def zig (i : Nat) : Int := if i % 2 = 0 then (i: Int) / 2 else -((i: Int) / 2) - 1

def slot (u r : Nat) : Nat := if 2*r ≤ u then u-2*r else 2*r-u-1

def sign (u : Nat) (r : Nat) : Int := if u % 2 = 1 then (r:Int) else -(r:Int)

def pay (u r : Nat) : Nat := if r % 2 = u % 2 then r-1 else r

def fold (n x : Nat) : Nat := min x (n-1-x)

def pick (u a i : Nat) : Nat :=
  if 2*i+2 < a then 2*i+1+u%2 else 2*i+2-u%2

def gap (a : Nat) : Nat := (a-1)/2

def offset (u a i : Nat) : Nat :=
  if u % 2 = 1 then i+1 else if 2*i+2 < a then i else i+1

theorem previous (u : Nat) (hu : 1 ≤ u) :
    zig (u-1) = zig u + sign u u := by
  unfold zig sign
  (repeat' split) <;> omega

theorem prefixSlot (u r : Nat) (hr : 1 ≤ r) (hu : r < u) :
    slot u r + 1 < u ∧ zig (slot u r) = zig u + sign u r := by
  unfold slot zig sign
  (repeat' split) <;> omega

theorem slotInjective (u r s : Nat) (h : slot u r = slot u s) : r = s := by
  unfold slot at h
  (repeat' split at h) <;> omega

theorem picked (u a i : Nat) (ha : 0 < a) (hi : i ≠ gap a)
    (hu : 2*i+2 < u) :
    let r := pick u a i
    0 < r ∧ r < u ∧
      ((r%2 = u%2 ∧ a < r) ∨ (r%2 ≠ u%2 ∧ r < a)) := by
  unfold gap at hi
  dsimp [pick]
  (repeat' split) <;> omega

theorem secondSlot (n u a r : Nat) (hn : n%2 = 0) (hu : u < n)
    (ha : 0 < a) (han : a < n) (hr : 0 < r) (hru : r < u)
    (leg : (r%2 = u%2 ∧ a < r) ∨ (r%2 ≠ u%2 ∧ r < a)) :
    let v := if r%2 = u%2 then r else n-r
    let b := if r%2 = u%2 then a else n-a
    0 < b ∧ b < v ∧ v < n ∧ fold n (v-1) = fold n (pay u r) ∧
      sign v v % (n:Int) = sign u r % (n:Int) ∧
      sign v b % (n:Int) = sign u a % (n:Int) := by
  have aux (v w : Int) (h : v = w ∨ v = w+n ∨ v = w-n) :
      v % (n:Int) = w % (n:Int) := by
    rcases h with h|h|h
    · rw [h]
    · rw [h, Int.add_emod_right]
    · rw [h, Int.sub_emod_right]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, aux _ _ ?_, aux _ _ ?_⟩
  all_goals try simp only [fold, pay, sign]
  all_goals (repeat' split) <;> omega

theorem distinctFees (n u r : Nat) (hn : n%2 = 0) (hu : u < n)
    (hr : 1 ≤ r) (hl : r < u) :
    fold n (slot u r) ≠ fold n (pay u r) := by
  unfold fold slot pay
  (repeat' split) <;> omega

theorem secondInjective (n u a i l : Nat) (hn : n%2 = 0) (hu : u < n)
    (hl : l ≠ gap a) (h : i < l) (hlu : 2*l+2 < u) :
    fold n (pay u (pick u a i)) ≠ fold n (pay u (pick u a l)) := by
  unfold gap at hl
  unfold fold pay pick
  (repeat' split) <;> omega

theorem shift (u a i : Nat) :
    (sign u (pick u a i) + 1) / 2 = sign u (offset u a i) := by
  unfold sign pick offset
  (repeat' split) <;> omega

theorem shiftStrict (u a i k : Nat) (h : i < k) :
    offset u a i < offset u a k ∧ offset u a k ≤ k+1 := by
  unfold offset
  (repeat' split) <;> omega

theorem budget (E p F n : Nat) (he : 0 < E) (hp : p ≤ 8*E)
    (hf : F ≤ 61*E) (hn : 6000*E ≤ n) :
    4*p + 3*(2*p+2) + 5*(4*F+3+31*E) + 20 < (n-4)/4 ∧ 8*F+6 < n := by
  omega

theorem counts (E t P H : Nat) (ht : t ≤ E) (hp : P ≤ 2*E+6*t)
    (h : H+2*t ≤ 4*P) :
    H ≤ 30*E ∧ t+H ≤ 31*E ∧ t+2*H ≤ 61*E := by
  omega

/-- The argument of preimages in AD93, restricted to a partial domain. -/
theorem cover (P : Nat → Prop) (g : Nat → Nat)
    (inj : ∀ i k, P i → P k → i < k → g i ≠ g k)
    (b : List Nat) :
    ∃ bad : List Nat, bad.length ≤ b.length ∧ ∀ i, P i → g i ∈ b → i ∈ bad := by
  induction b with
  | nil => exact ⟨[], by simp⟩
  | cons y ys ih =>
    obtain ⟨L, hL, prior⟩ := ih
    by_cases h : ∃ k, P k ∧ g k = y
    · obtain ⟨k,pk,hk⟩ := h
      refine ⟨k :: L, by simpa using hL, ?_⟩
      intro i hi mem
      rcases List.mem_cons.mp mem with eq|old
      · have eq' := eq.trans hk.symm
        have eqk : i = k := by
          by_cases hlt : i < k
          · exact False.elim (inj i k hi pk hlt eq')
          by_cases hgt : k < i
          · exact False.elim (inj k i pk hi hgt eq'.symm)
          omega
        exact List.mem_cons.mpr (.inl eqk)
      · exact List.mem_cons.mpr (.inr (prior i hi old))
    · refine ⟨L, by simp only [List.length_cons]; omega, ?_⟩
      intro i hi mem
      rcases List.mem_cons.mp mem with eq|old
      · exact False.elim (h ⟨i,hi,eq⟩)
      · exact prior i hi old

/-- Forbidden lines are expressed in signed offsets from X.
The first fee is charged via its two possible unfolded positions. -/
theorem relay (n u a F : Nat) (hn : n%2 = 0) (hu : u < n) (ha : 0 < a)
    (big : 8*F+6 ≤ u) (lines labels : List Nat)
    (hf : lines.length ≤ F) (hg : labels.length ≤ F) :
    ∃ i, i ≤ 4*F+1 ∧ i ≠ gap a ∧ offset u a i ∉ lines ∧
      fold n (slot u (pick u a i)) ∉ labels ∧
      fold n (pay u (pick u a i)) ∉ labels := by
  let P := fun i => i ≤ 4*F+1 ∧ i ≠ gap a
  let j := fun i => slot u (pick u a i)
  have key : ∀ i, P i → 0 < pick u a i ∧ pick u a i < u := by
    intro i hi
    have mi := picked u a i ha hi.2 (by have := hi.1; omega)
    exact ⟨mi.1,mi.2.1⟩
  have bound : ∀ i, P i → j i < n := by
    intro i hi
    have h := (prefixSlot u _ (key i hi).1 (key i hi).2).1
    unfold j
    omega
  have hj : ∀ i k, P i → P k → i < k → j i ≠ j k := by
    intro i k _ _ h eq
    have q := slotInjective u _ _ eq
    unfold pick at q
    (repeat' split at q) <;> omega
  obtain ⟨A,hA,ca⟩ := cover P (offset u a)
    (fun i k _ _ h => Nat.ne_of_lt (shiftStrict u a i k h).1) lines
  obtain ⟨B,hB,cb⟩ := cover P j hj labels
  obtain ⟨C,hC,cc⟩ := cover P (fun i => n-1-j i) (by
    intro i k hi hk h
    have lt := bound i hi
    have gt := bound k hk
    have := hj i k hi hk h
    omega) labels
  obtain ⟨D,hD,cd⟩ := cover P (fun i => fold n (pay u (pick u a i))) (by
    intro i k _ hk h
    exact secondInjective n u a i k hn hu hk.2 h (by have := hk.1; omega)) labels
  apply Classical.byContradiction
  intro no
  have sub : List.range (4*F+2) ⊆ gap a :: (A ++ B ++ C ++ D) := by
    intro i entry
    have lt := List.mem_range.mp entry
    apply Classical.byContradiction
    intro miss
    simp only [List.mem_cons, List.mem_append, not_or] at miss
    have pi : P i := ⟨by omega,miss.1⟩
    have off := fun h => miss.2.1.1.1 (ca i pi h)
    have first : fold n (j i) ∉ labels := by
      unfold fold
      rcases Nat.le_total (j i) (n-1-j i) with he|he
      · rw [Nat.min_eq_left he]
        exact fun h => miss.2.1.1.2 (cb i pi h)
      · rw [Nat.min_eq_right he]
        exact fun h => miss.2.1.2 (cc i pi h)
    exact no ⟨i,pi.1,pi.2,off,first,fun h => miss.2.2 (cd i pi h)⟩
  have len := List.Nodup.length_le_of_subset (List.nodup_range) sub
  simp only [List.length_range, List.length_cons, List.length_append] at len
  omega

end E743.OddRelay
