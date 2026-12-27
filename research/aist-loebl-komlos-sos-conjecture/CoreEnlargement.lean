/- Loebl–Komlós–Sós, HE15. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Formulation by @Rickxscz. Local certificates only. The embedding is not asserted.
   The graph application supplies the cover, degree and incidence hypotheses.
   In the numerical bounds L is the shortfall from 10*r-2, D the maximum degree,
   b the excess beta, Q the deficit after enlargement. The old deficit is q-eta. -/
namespace Loebl.HE15

def mass {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem heavyTail {α : Type} (xs : List α) (w cost : α → Nat) (t : Nat)
    (cap : ∀ x ∈ xs, w x ≤ 2) :
    mass xs w ≤ 2*(xs.filter (fun x => decide (cost x < t))).length +
      mass xs (fun x => if cost x < t then 0 else w x) := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have h := cap x List.mem_cons_self
    have h' := ih fun y hy => cap y (List.mem_cons_of_mem _ hy)
    by_cases hx : cost x < t <;>
      simp [mass, hx] at h' ⊢ <;> omega

theorem tailCost {α : Type} (xs : List α) (w cost : α → Nat) (t : Nat) :
    mass xs (fun x => if cost x < t then 0 else w x) * t ≤
      mass xs (fun x => w x * cost x) := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass, List.map_cons, List.sum_cons, Nat.add_mul] at ih ⊢
    apply Nat.add_le_add _ ih
    split
    · simp
    · exact Nat.mul_le_mul_left _ (by omega)

theorem promote {α : Type} (xs : List α) (w cost : α → Nat) (a eta g : Nat)
    (cap : ∀ x ∈ xs, w x ≤ 2)
    (pool : 2*(a+1-eta) ≤ mass xs w)
    (limit : mass xs (fun x => w x * cost x) < 2*(a+2-eta-g)*(a+2-g)) :
    g ≤ (xs.filter (fun x => decide (cost x < a+2-g))).length := by
  have h := heavyTail xs w cost (a+2-g) cap
  have h' := tailCost xs w cost (a+2-g)
  by_cases good : g ≤ (xs.filter (fun x => decide (cost x < a+2-g))).length
  · exact good
  have hz : 2*(a+2-eta-g) ≤ mass xs (fun x => if cost x < a+2-g then 0 else w x) := by
    omega
  exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ hz) h')) limit)

theorem rowCharge (n a l children c eta D p loss : Int)
    (hn : 2*a+1-eta+c ≤ n) (hc : D-children-2 ≤ c)
    (cover : n ≤ 2*a-loss+p+l-children-1) :
    loss ≤ eta+(l-D)+p := by omega

theorem exteriorMass (a eta t children l d R C n W : Int)
    (hr : R = 3*a+l-eta-t-children) (ht : t+d ≤ a)
    (hd : d ≤ a) (hc : C ≤ 2*d+l-children-1)
    (hn : n ≤ C) (hw : 2*R ≤ W+2*n) :
    2*(a+1-eta) ≤ W := by omega

theorem unionBound (a r eta D h l b c n U : Int)
    (hd : 2 ≤ D) (hh : 2*h ≤ D+1) (ha : a = r-l+h-2)
    (hb : b = l-D) (hc : c = 0 ∨ c ≤ D-3)
    (_hmin : 2*a+1-eta ≤ n) (hbeta : 0 ≤ b)
    (hn : n = 0 ∨ n = 2*a+1-eta+c)
    (ht : U ≤ 2*a) (hu : 2*U ≤ n+2*(eta+b+2)) :
    2*U ≤ 2*r+eta := by omega

end Loebl.HE15
namespace Loebl.HE15

theorem choice (L eta b : Nat) :
    let g := L - (3*(eta+b))/2
    2*L ≤ 3*(eta+b)+2*g ∧ 2*L ≤ 3*(eta+b+g) ∧
    (0 < g → 2*g+3*(eta+b) ≤ 2*L+1) := by
  dsimp
  omega

theorem parameters (r L l D h a b eta g e : Int)
    (h1 : 21*l ≤ 16*r) (h2 : D ≤ 2*h) (_h3 : 2*h ≤ D+1)
    (hl : 2 ≤ D) (hb : b = l-D) (hb' : 0 ≤ b)
    (ha : a = r-l+h-2) (he : e = 10*r-1-L-l-(3*a+l)+eta)
    (hn : 1 ≤ eta) (hh : 1 ≤ g) (hg : 2*g+3*(eta+b) ≤ 2*L+1) :
    26*r ≤ 42*(a+2)+21*b ∧ e+2*a ≤ 9*r := by omega

theorem enlargedDegree (a g misses extra : Nat)
    (hg : 1 ≤ g) (hu : g ≤ a+1) (h : misses < a+2-g)
    (h' : extra ≤ g-1) : misses+extra ≤ a := by omega

theorem scaledRoom (r L a b eta g : Nat)
    (hL : 21*L ≤ 2*r) (ha : 26*r ≤ 42*(a+2)+21*b)
    (hn : 1 ≤ eta) (h : 2*g+3*(eta+b) ≤ 2*L+1) :
    g ≤ a+1 := by omega

end Loebl.HE15
namespace Loebl.HE15

theorem capacityGap (L r a e b eta g : Nat)
    (hL : 21*L ≤ 2*r) (ha : 26*r ≤ 42*(a+2)+21*b)
    (he : e+2*a ≤ 9*r) (hn : 1 ≤ eta) (hg : 1 ≤ g)
    (h : 2*g+3*(eta+b) ≤ 2*L+1) :
    (e+2*a) * (eta+b) + 2*r < 2*(a+2-eta-g) * (a+2-g) := by
  have hu : 22*r ≤ 21*(2*(a+2-eta-g)) := by omega
  have hv : 22*(a+2-g) > 21*(9*(eta+b)+2) := by omega
  have hr : 0 < r := by omega
  have h1 := Nat.mul_le_mul_right (eta+b) he
  have h2 := Nat.mul_lt_mul_of_pos_left hv hr
  have h3 := Nat.mul_le_mul_right (a+2-g) hu
  rw [Nat.mul_assoc 9, Nat.mul_comm r (eta+b)] at h1
  rw [Nat.mul_left_comm r 21, Nat.mul_left_comm r 22, Nat.mul_add r,
    Nat.mul_left_comm r 9, Nat.mul_comm r (eta+b), Nat.mul_comm r 2] at h2
  rw [Nat.mul_assoc 22, Nat.mul_assoc 21] at h3
  omega

end Loebl.HE15
namespace Loebl.HE15

set_option maxHeartbeats 6000000 in
theorem margins (L r k l D h M a rho q S A t V b Q : Int)
    (_hr : 7 ≤ r) (hk : k = 10*r-2-L) (hlow : 1 ≤ L) (hhigh : 21*L ≤ 2*r)
    (hl : 21*l ≤ 16*r) (hd : 2 ≤ D) (hdl : D ≤ l)
    (hh : D ≤ 2*h) (hh' : 2*h ≤ D+1)
    (hm : M = k+1-l) (ha : a = rho-2) (hp : rho = r-l+h)
    (hq : q = 3*a+l) (hs : S = a+h) (hb : b = l-D)
    (hA : M ≤ 2*A) (hA' : 2*A ≤ M+1)
    (hQ : Q ≤ q-1) (hgain : 2*L ≤ 3*(q-Q+b))
    (ht : 5*t ≤ 3*l+4) (ht' : 3*l ≤ 5*t) (hv : V = 4*a+l+1) :
    3 ≤ rho ∧ S < r ∧ 2*r ≤ A ∧ t+l ≤ 2*r ∧
    M+1-rho-(D-1) > 3*rho+3*l+1 ∧
    M-q-a ≥ A ∧ Q+S+l+2*b+2 ≤ A ∧ 2*(Q+1+S+b+a)+l ≤ 2*A ∧ M-q+1 > 2*a+3 ∧
    M-8*l+5*D-1 ≥ 4*S ∧
    2*(M-8*l+5*D-3)+l-1 ≥ 4*Q+4*S ∧
    M-8*l+5*D-3 ≥ 2*Q+1 ∧
    l+1+2*(b+1+V) < M ∧
    rho+l-3 ≤ M-rho-A+1-Q ∧
    4*(rho+l-2) ≤ M ∧
    2*r ≤ M-8*l ∧ 2*Q+4*S < M ∧
    5*(rho+Q+2*r) ≤ 3*M ∧
    (2*l ≤ r ∨ 100*(rho+Q+2*r) ≤ 59*M) ∧
    2*(rho+t-1) ≤ M ∧ 5*S ≤ M ∧
    V < M-q-rho+1-(t+l)-(b+1) ∧
    a+t+l ≤ M-q ∧ 4*S ≤ M := by
  subst V b S q a rho M
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 3500000 in
theorem forest (L r k l D h M a rho q t V b n P A Q : Int)
    (_hr : 7 ≤ r) (hk : k = 10*r-2-L) (hlow : 1 ≤ L) (hhigh : 21*L ≤ 2*r)
    (hl : 21*l ≤ 16*r) (hd : 2 ≤ D) (hdl : D ≤ l)
    (hh : D ≤ 2*h) (hh' : 2*h ≤ D+1)
    (hm : M = k+1-l) (ha : a = rho-2) (hp : rho = r-l+h)
    (hq : q = 3*a+l) (hb : b = l-D)
    (hQ : Q ≤ q-1) (hgain : 2*L ≤ 3*(q-Q+b))
    (ht : 5*t ≤ 3*l+4) (ht' : 3*l ≤ 5*t) (hv : V = 4*a+l+1)
    (hn : 5*n ≤ 4*M) (hn2 : 2*l ≤ r ∨ 200*n ≤ 159*M) (hP : 1 ≤ P) (hP' : P ≤ n-M+Q)
    (hA : M ≤ 2*A) :
    4*P + 5*(b+1)+5*l+t ≤ n ∧
    2*P+t+l+a ≤ A ∧
    V < n-3*P-(t+l)-(b+1) := by
  repeat' apply And.intro
  all_goals omega

theorem manyLeaves (L r k l : Int) (_hr : 7 ≤ r) (hk : k = 10*r-2-L) (hhigh : 21*L ≤ 2*r)
    (hl : 16*r ≤ 21*l) (hu : l < r) :
    2*(r-l)-2 ≤ l ∧ 2*(3*l-2) < 16*(l+3-2*(r-l)) ∧
    2*l-2+32*(r-l-1) < k+1-l := by omega

theorem rotationSize (L r k l D h M a q S b eta g F : Int)
    (_hr : 7 ≤ r) (hk : k = 10*r-2-L) (_hlow : 1 ≤ L) (hhigh : 21*L ≤ 2*r)
    (hl : 21*l ≤ 16*r) (hd : 2 ≤ D) (hdl : D ≤ l)
    (hh : D ≤ 2*h) (hh' : 2*h ≤ D+1)
    (hm : M = k+1-l) (ha : a = r-l+h-2)
    (hq : q = 3*a+l) (hs : S = a+h) (hb : b = l-D)
    (he : 1 ≤ eta) (_hg : 0 ≤ g) (hg2 : 2*L ≤ 3*(eta+b)+2*g) (hf : M-2*(q-eta-g)-S-l-2*b-2 ≤ F) :
    F ≥ 2*r+2*g ∧ 2*a+D ≤ 2*r-2*b-3 ∧

    2*a+l-2+3+(2*(eta+g)+b+2) < F ∧
    2*a+6+(2*(eta+g)+l-2) < F ∧ 2*(2*a+b+9+r+g)+eta < 2*F := by
  subst S q b a M
  omega

end Loebl.HE15
