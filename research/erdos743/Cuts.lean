import Mathlib.Data.Nat.Basic

/-! Local verification of cuts and affine witnesses. Rafael Jerônimo de Lima
e Silva (@rafajero) with Codex. No global existence assumption. -/
namespace E743.Cuts

theorem three {I : Type} (p q : I → Prop)
    (hp : ∀ x y, p x → p y → x = y) (hq : ∀ x y, q x → q y → x = y)
    {x y z : I} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    (¬p x ∧ ¬q x) ∨ (¬p y ∧ ¬q y) ∨ (¬p z ∧ ¬q z) := by
  by_cases u : p x
  · have v : ¬p y := fun h => a (hp x y u h)
    by_cases w : q y
    · exact .inr (.inr ⟨fun h => b (hp x z u h),fun h => c (hq y z w h)⟩)
    exact .inr (.inl ⟨v,w⟩)
  by_cases w : q x
  · have v : ¬q y := fun h => a (hq x y w h)
    by_cases t : p y
    · exact .inr (.inr ⟨fun h => c (hp y z t h),fun h => b (hq x z w h)⟩)
    exact .inr (.inl ⟨t,v⟩)
  exact .inl ⟨u,w⟩

theorem star {A B : Type} {a x : A} {b c y : B} (h : b ≠ c)
    (u : x=a ∨ y=b) (v : x=a ∨ y=c) : x=a :=
  u.elim id fun e => v.elim id fun f => False.elim (h (e.symm.trans f))

theorem cross {A B : Type} {a b x : A} {c d y : B}
    (ab : a ≠ b) (cd : c ≠ d) (h : x=a ∨ y=c) (k : x=b ∨ y=d) :
    (x=a ∧ y=d) ∨ (x=b ∧ y=c) := by
  rcases h with u|v <;> rcases k with w|z
  · exact False.elim (ab (u.symm.trans w))
  · exact .inl ⟨u,z⟩
  · exact .inr ⟨w,v⟩
  · exact False.elim (cd (v.symm.trans z))

theorem pairEq (N x y : ℤ) (h : x < y) :
    min x (N-x) = min y (N-y) ↔ x+y=N := by omega

theorem shared (N L t : ℕ) (h : L ≤ N) (k : t ≤ N-L) :
    L ≤ N-t ∧ (N-t=L ↔ t=N-L) := by omega

theorem residual (m : ℕ) (c : Bool) (h : (if c then 4 else 5) ≤ m) :
    m - (if c then 4 else 5) = m-1-(if c then 3 else 4) := by
  cases c <;> simp <;> omega

def eval : List Int → List Nat → Int
  | x::xs, t::ts => x*t + eval xs ts
  | _,_ => 0

theorem coeff (xs : List Int) (ts : List Nat) (h : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ eval xs ts := by
  induction xs generalizing ts with
  | nil => cases ts <;> simp [eval]
  | cons x xs ih =>
    cases ts with
    | nil => simp [eval]
    | cons t ts =>
      exact Int.add_nonneg (Int.mul_nonneg (h x (by simp)) (by omega))
        (ih ts (fun y hy => h y (by simp [hy])))

theorem strict (xs : List Int) (ts : List Nat) (c : Int)
    (h : ∀ x ∈ xs, 0 ≤ x) (hc : 0 < c) : 0 < c + eval xs ts := by
  have := coeff xs ts h
  omega

theorem residue (xs : List Int) (ts : List Nat) (c g : Int)
    (h : ∀ x ∈ xs, g ∣ x) (hc : ¬g ∣ c) : c + eval xs ts ≠ 0 := by
  have d : g ∣ eval xs ts := by
    induction xs generalizing ts with
    | nil => cases ts <;> simp [eval]
    | cons x xs ih =>
      cases ts with
      | nil => simp [eval]
      | cons t ts =>
        exact Int.dvd_add (Int.dvd_mul_of_dvd_left (h x (by simp)))
          (ih ts (fun y hy => h y (by simp [hy])))
  intro e
  exact hc (by rw [show c = -eval xs ts by omega]; exact Int.dvd_neg.mpr d)

theorem claw (n r : ℤ) (h : 4 ≤ r) (p : r%2=0) (b : r < n) :
    (r-2)/2-r/2 = -1 ∧ -((r-3)/2)-1-r/2 = 1-r ∧
    (r-4)/2-r/2 = -2 ∧ -n < 1-r ∧ 1-r < -2 := by omega

end E743.Cuts
