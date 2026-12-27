/- Local lemmas for the Loebl–Komlós–Sós problem, HE14.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Problem formulation by @Rickxscz. Local estimates for k ≥ 10r−2, r ≥ 7,
   internal minimum degree ≥ k−r in the high-degree class.
   The row bound assumes coverage by the lost images and the pivot.
   The cycle lemmas assume distinct independent positions and accepted moves
   where relevant. No global embedding theorem is asserted.
   A list enumerates the vertices of a finite pool, counted by position. -/
namespace Loebl.HE14

def total {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

theorem totalAdd {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem totalBound {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem totalConst {α : Type} (xs : List α) (n : Nat) :
    total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

theorem totalMul {α : Type} (xs : List α) (f : α → Nat) (n : Nat) :
    total xs (fun x => f x * n) = total xs f * n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.add_mul] at *
    omega

theorem doubleSum {α : Type} (xs ys : List α) (f : α → α → Nat) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simpa [total] using (totalConst ys 0).symm
  | cons x xs ih =>
    change total ys (f x) + total xs (fun z => total ys (f z)) =
      total ys (fun y => f x y + total xs (fun z => f z y))
    rw [ih, totalAdd]

def bit (b : Bool) : Nat := if b then 1 else 0

theorem pairCapacity {α : Type} (xs : List α) (p : α → Nat) (u v : α → Bool)
    (r beta eta : Nat)
    (budget : total xs p + 2*beta + 3 ≤ 2*r)
    (hu : total xs (fun e => (2-p e)*bit (u e)) ≤ eta+beta+2)
    (hv : total xs (fun e => (2-p e)*bit (v e)) ≤ eta+beta+2) :
    total xs (fun e => bit (u e || v e)) ≤ r+eta+1 := by
  have h := totalBound xs (fun e => bit (u e || v e) * 2)
    (fun e => p e + ((2-p e)*bit (u e) + (2-p e)*bit (v e))) (by
      intro e _
      cases u e <;> cases v e <;> simp [bit] <;> omega)
  rw [totalMul, totalAdd, totalAdd] at h
  omega

theorem lightHub {α : Type} (xs : List α) (w : α → Nat) (miss : α → α → Bool)
    (cap extra : Nat) (ne : 0 < xs.length)
    (mass : xs.length ≤ total xs w)
    (rows : total xs (fun y => total xs (fun x => w x * bit (miss y x))) ≤
      xs.length * cap + xs.length * extra) :
    ∃ x ∈ xs, total xs (fun y => bit (miss y x)) ≤ cap + extra := by
  rw [doubleSum] at rows
  apply Classical.byContradiction
  intro no
  have h := totalBound xs (fun x => w x * (cap+extra+1))
    (fun x => total xs (fun y => w x * bit (miss y x))) (by
      intro x hx
      have hh : cap + extra < total xs (fun y => bit (miss y x)) := by
        exact Nat.lt_of_not_ge (fun hn => no ⟨x,hx,hn⟩)
      have e : total xs (fun y => w x * bit (miss y x)) =
          w x * total xs (fun y => bit (miss y x)) := by
        simpa only [Nat.mul_comm] using totalMul xs (fun y => bit (miss y x)) (w x)
      rw [e]
      exact Nat.mul_le_mul_left _ hh)
  rw [totalMul] at h
  have hh := Nat.mul_le_mul_right (cap+extra+1) mass
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hh
  omega

end Loebl.HE14

namespace Loebl.HE14

theorem rowBudget (a n d p l D b c eta : Int)
    (hl : 2*a+1-eta+c ≤ n) (hc : D-b-2 ≤ c)
    (hu : n ≤ 2*(a-d)+p+2+l-b-1) :
    2*d-p ≤ eta+(l-D)+2 := by omega

theorem hubMass {α : Type} (xs : List α) (p : α → Nat)
    (hp : total xs p ≤ xs.length) :
    xs.length ≤ total xs (fun x => 2-p x) := by
  have h := totalBound xs (fun _ => 2) (fun x => p x + (2-p x)) (by
    intro x _
    omega)
  rw [totalConst, totalAdd] at h
  omega

theorem pickFree {α : Type} (xs : List α) (u v w : α → Bool)
    (h : total xs (fun x => bit (u x)) + total xs (fun x => bit (v x)) +
      total xs (fun x => bit (w x)) < xs.length) :
    ∃ x ∈ xs, u x = false ∧ v x = false ∧ w x = false := by
  apply Classical.byContradiction
  intro no
  have hh := totalBound xs (fun _ => 1)
    (fun x => bit (u x) + bit (v x) + bit (w x)) (by
      intro x hx
      have bad : ¬(u x = false ∧ v x = false ∧ w x = false) :=
        fun e => no ⟨x,hx,e⟩
      cases h1 : u x <;> cases h2 : v x <;> cases h3 : w x <;>
        simp [bit, h1, h2, h3] at *)
  rw [totalConst, totalAdd, totalAdd] at hh
  omega

def src {α : Type} [DecidableEq α] (x y t z w : α) : α :=
  if w = x then z else if w = y then x else if w = t then y else if w = z then t else w

theorem cycleInverse {α : Type} [DecidableEq α] (x y t z w : α)
    (h1 : x ≠ y) (h2 : x ≠ t) (h3 : x ≠ z)
    (h4 : y ≠ t) (h5 : y ≠ z) (h6 : t ≠ z) :
    src x z t y (src x y t z w) = w := by
  by_cases a : w = x
  · simp [a, src, Ne.symm h3]
  by_cases b : w = y
  · simp [b, src, Ne.symm h1]
  by_cases c : w = t
  · simp [c, src, Ne.symm h2, Ne.symm h4, Ne.symm h1, h5, h4]
  by_cases d : w = z
  · simp [d, src, Ne.symm h3, Ne.symm h5, Ne.symm h6, Ne.symm h2, h6]
  simp [src, a, b, c, d]

theorem cycleInjective {α γ : Type} [DecidableEq α] (x y t z : α)
    (h1 : x ≠ y) (h2 : x ≠ t) (h3 : x ≠ z)
    (h4 : y ≠ t) (h5 : y ≠ z) (h6 : t ≠ z)
    (f : α → γ) (hf : Function.Injective f) :
    Function.Injective (fun w => f (src x y t z w)) := by
  intro a b eq
  have h := congrArg (src x z t y) (hf eq)
  simpa only [cycleInverse x y t z _ h1 h2 h3 h4 h5 h6] using h

theorem cycleClean {α γ : Type} [DecidableEq α] (x y t z : α)
    (f : α → γ) (adj : α → α → Prop) (edge : γ → γ → Prop)
    (acceptX : ∀ v, adj x v → edge (f z) (f v))
    (acceptY : ∀ v, adj y v → edge (f x) (f v))
    (acceptT : ∀ v, adj t v → edge (f y) (f v))
    (acceptZ : ∀ v, adj z v → edge (f t) (f v))
    (u v : α) (hu : u = x ∨ u = y ∨ u = t ∨ u = z)
    (hv : v ≠ x ∧ v ≠ y ∧ v ≠ t ∧ v ≠ z) (e : adj u v) :
    edge (f (src x y t z u)) (f (src x y t z v)) := by
  rw [show src x y t z v = v by simp [src, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]]
  unfold src
  split
  · subst u
    exact acceptX v e
  split
  · subst u
    exact acceptY v e
  split
  · subst u
    exact acceptT v e
  split
  · subst u
    exact acceptZ v e
  rcases hu with h | h | h | h <;> contradiction

end Loebl.HE14

namespace Loebl.HE14

set_option maxHeartbeats 6000000 in
theorem margins (r k l D h M a rho q S A t V b : Int)
    (hr : 7 ≤ r) (hk : 10*r-2 ≤ k)
    (hl : 13*l ≤ 10*r) (hd : 2 ≤ D) (hdl : D ≤ l)
    (hh : D ≤ 2*h) (hh' : 2*h ≤ D+1)
    (hm : M = k+1-l) (ha : a = rho-2) (hp : rho = r-l+h)
    (hq : q = 3*a+l) (hs : S = a+h) (hb : b = l-D)
    (hA : M ≤ 2*A) (hA' : 2*A ≤ M+1)
    (ht : 5*t ≤ 3*l+4) (ht' : 3*l ≤ 5*t) (hv : V = 4*a+l+1) :
    3 ≤ rho ∧ S < r ∧ 2*r ≤ A ∧ t+l ≤ 2*r ∧
    M+1-rho-(D-1) > 3*rho+3*l+1 ∧
    M-q-a ≥ A ∧ q+S+l+2*b+1 ≤ A ∧ 2*(q+S+b+a)+l ≤ 2*A ∧ M-q+1 > 2*a+3 ∧
    M-8*l+5*D-1 ≥ 4*S ∧
    2*(M-8*l+5*D-3)+l-1 ≥ 4*(q-1)+4*S ∧
    M-8*l+5*D-3 ≥ 2*(q-1)+1 ∧
    l+1+2*(b+1+V) < M ∧
    rho+l-3 ≤ M-rho-A+1-(q-1) ∧
    4*(rho+l-2) ≤ M ∧
    2*r ≤ M-8*l ∧ 2*q+4*S < M ∧
    5*(rho+q+2*r-1) ≤ 3*M ∧
    2*(rho+t-1) ≤ M ∧ 5*S ≤ M ∧
    V < M-q-rho+1-(t+l)-(b+1) ∧
    a+t+l ≤ M-q ∧ 4*S ≤ M := by
  subst V b S q a rho M
  repeat' apply And.intro
  all_goals first | omega | (by_cases hD : D = 2 <;> omega)

set_option maxHeartbeats 3500000 in
theorem forest (r k l D h M a rho q t V b n P A : Int)
    (hr : 7 ≤ r) (hk : 10*r-2 ≤ k)
    (hl : 13*l ≤ 10*r) (hd : 2 ≤ D) (hdl : D ≤ l)
    (hh : D ≤ 2*h) (hh' : 2*h ≤ D+1)
    (hm : M = k+1-l) (ha : a = rho-2) (hp : rho = r-l+h)
    (hq : q = 3*a+l) (hb : b = l-D)
    (ht : 5*t ≤ 3*l+4) (ht' : 3*l ≤ 5*t) (hv : V = 4*a+l+1)
    (hn : 5*n ≤ 4*M) (hP : 1 ≤ P) (hP' : P ≤ n-M+q-1)
    (hA : M ≤ 2*A) :
    4*P + 5*(b+1)+5*l+t ≤ n ∧
    2*P+t+l+a ≤ A ∧
    V < n-3*P-(t+l)-(b+1) := by
  repeat' apply And.intro
  all_goals omega

theorem manyLeaves (r k l : Int) (_hr : 7 ≤ r) (hk : 10*r-2 ≤ k)
    (hl : 10*r ≤ 13*l) (hu : l < r) :
    2*(r-l)-2 ≤ l ∧ 2*(3*l-2) < 16*(l+3-2*(r-l)) ∧
    2*l-2+32*(r-l-1) < k+1-l := by omega

theorem slots (M Q B j p b S l D W g : Int)
    (hb : b ≤ B) (hb' : 2*b ≤ l+1) (hm : j+p = Q-B)
    (hj : j = 0 ∨ j+B ≤ S) (hw : W = 0 ∨ b = 0)
    (h1 : 2*(M-8*l+5*D-3)+l-1 ≥ 4*Q+4*S)
    (h2 : M-8*l+5*D-3 ≥ 2*Q+1)
    (hg : l-1 ≤ 2*g) (h3 : W ≤ B) (h4 : 0 ≤ B) (_h5 : 0 ≤ W) :
    4*j+2*(p+1)+W ≤ M-B-8*l+5*D-1-2*b+g := by omega

theorem freeBudget (M Q B j p b S l D W K F : Int)
    (hb : b+W ≤ B) (hm : j+p = Q-B) (hj : j ≤ S)
    (hK : K ≤ 2*l-D+W+1)
    (hf : M-B-b-3*j-2*p-K-(l-D+1) ≤ F) :
    M-2*Q-S-l-2*(l-D)-2 ≤ F := by omega

theorem rotationSize (r k l D h M a q S b eta F : Int)
    (hr : 7 ≤ r) (hk : 10*r-2 ≤ k)
    (hl : 13*l ≤ 10*r) (_hd : 2 ≤ D) (hdl : D ≤ l)
    (hh : D ≤ 2*h) (hh' : 2*h ≤ D+1)
    (hm : M = k+1-l) (ha : a = r-l+h-2)
    (hq : q = 3*a+l) (hs : S = a+h) (hb : b = l-D)
    (he : 1 ≤ eta) (hf : M-2*(q-eta)-S-l-2*b-2 ≤ F) :
    F ≥ 2*r ∧ 2*a+D ≤ 2*r-2*b-3 ∧
    F-2*a-b ≥ r+10+2*b+2*eta ∧
    2*a+l-2+3+(2*eta+b+2) < F ∧
    2*a+6+(2*eta+l-2) < F ∧ 2*a+b+9+(r+eta+1) < F := by
  subst S q b a M
  omega

end Loebl.HE14
