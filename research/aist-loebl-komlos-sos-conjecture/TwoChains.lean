/-
Local placement lemmas for the Loebl–Komlós–Sós problem.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Problem formulation by @Rickxscz. These are auxiliary results only.
No proof of the general conjecture or of the entire embedding is claimed.

Let the pool E have M-Q vertices. Suppose p centers each have at least
ceil(M/2) neighbors there, f vertices are forbidden, f+p ≤ Q+S and
2Q+4S < M. We can order the centers into at most two paths with distinct
free connectors in E between consecutive centers. Indeed, start with
singletons. If three paths remain, choose one endpoint from each path.
With c paths, f+p-c vertices are forbidden or used. The lemma joinDense
finds a new connector for two of the endpoints. Join their paths, reversing
paths when needed, and repeat. The paths are disjoint in their centers.

In a tree, lay out the two lists on degree-two slots of a single parity
per interval. Skip one slot between lists. Release connectors at gaps.
If K segments remain, f+p+K ≤ ceil(M/2) suffices for the exterior tips
by greedy assignment. The arithmetic below records this budget and the
rotation margin for the dense-part method with 6k ≥ 65r-42.
The path argument here is written. The Lean declarations below formalize
the single join and numerical inequalities, not the iteration on paths.
-/
/- Loebl HE13. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   A common free neighbor for some pair of three endpoints.
   Lists model finite pools. Counts are by position, so no Nodup is needed. -/
namespace Loebl.HE13

def hits {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + hits p xs

theorem joinThree {α : Type} (pool : List α) (ban a b c : α → Bool)
    (h : pool.length + 2 * hits ban pool < hits a pool + hits b pool + hits c pool) :
    ∃ x ∈ pool, ban x = false ∧
      ((a x = true ∧ b x = true) ∨ (a x = true ∧ c x = true) ∨
       (b x = true ∧ c x = true)) := by
  induction pool with
  | nil => simp [hits] at h
  | cons y ys ih =>
    by_cases good : ban y = false ∧
        ((a y = true ∧ b y = true) ∨ (a y = true ∧ c y = true) ∨
         (b y = true ∧ c y = true))
    · exact ⟨y, List.mem_cons_self, good⟩
    have localBound : (if a y then 1 else 0) + (if b y then 1 else 0) +
        (if c y then 1 else 0) ≤ 1 + 2 * (if ban y then 1 else 0) := by
      cases ha : a y <;> cases hb : b y <;> cases hc : c y <;> cases hd : ban y <;>
        simp [ha, hb, hc, hd] at good ⊢
    simp only [List.length_cons, hits] at h
    obtain ⟨x, hx, hx'⟩ := ih (by omega)
    exact ⟨x, List.mem_cons_of_mem y hx, hx'⟩

theorem joinDense {α : Type} (pool : List α) (ban a b c : α → Bool)
    (M Q S : Nat) (size : pool.length + Q = M) (room : 2*Q + 4*S < M)
    (cost : hits ban pool ≤ Q + S)
    (ha : M ≤ 2 * hits a pool) (hb : M ≤ 2 * hits b pool) (hc : M ≤ 2 * hits c pool) :
    ∃ x ∈ pool, ban x = false ∧
      ((a x = true ∧ b x = true) ∨ (a x = true ∧ c x = true) ∨
       (b x = true ∧ c x = true)) :=
  joinThree pool ban a b c (by omega)

end Loebl.HE13


/- G-163 HE13. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Numerical certificates for the dense-part argument. -/
namespace Loebl.HE13

set_option maxHeartbeats 6000000 in
theorem margins (r k l D h M a rho q S A t V b : Int)
    (hr : 7 ≤ r) (hk : 65*r-42 ≤ 6*k)
    (hl : 25*l ≤ 19*r) (hd : 2 ≤ D) (hdl : D ≤ l)
    (hh : D ≤ 2*h) (hh' : 2*h ≤ D+1)
    (hm : M = k+1-l) (ha : a = rho-2) (hp : rho = r-l+h)
    (hq : q = 3*a+l) (hs : S = a+h) (hb : b = l-D)
    (hA : M ≤ 2*A) (hA' : 2*A ≤ M+1)
    (ht : 25*t ≤ 14*l+24) (ht' : 14*l ≤ 25*t) (hv : V = 4*a+l+1) :
    3 ≤ rho ∧ S < r ∧ 2*r ≤ A ∧ t+l ≤ 2*r ∧
    M+1-rho-(D-1) > 8*r-8 ∧
    M-q-a ≥ A ∧ q+S+l+b ≤ A ∧ M-q+1 > 2*a+3 ∧
    M-8*l+5*D-3 ≥ 2*(q-1)+2*S ∧
    M-8*l+5*D-3 ≥ 2*(q-1)+l ∧
    2*(2*l+V) < M ∧
    rho+l-3 ≤ M-rho-A+1-(q-1) ∧
    4*(rho+l-2) ≤ M ∧
    2*r ≤ M-8*l ∧ 2*q+4*S < M ∧
    25*(rho+q+2*r-1) ≤ 14*M ∧
    2*(rho+t-1) ≤ M ∧ 50*S ≤ 11*M ∧
    V < M-q-rho+1-(t+l)-(b+1) ∧
    a+t+l ≤ M-q ∧ 4*S ≤ M := by
  subst V b S q a rho M
  repeat' apply And.intro
  all_goals first | omega | (by_cases hD : D = 2 <;> omega)

set_option maxHeartbeats 3500000 in
theorem forest (r k l D h M a rho q t V b n P A : Int)
    (hr : 7 ≤ r) (hk : 65*r-42 ≤ 6*k)
    (hl : 25*l ≤ 19*r) (hd : 2 ≤ D) (hdl : D ≤ l)
    (hh : D ≤ 2*h) (hh' : 2*h ≤ D+1)
    (hm : M = k+1-l) (ha : a = rho-2) (hp : rho = r-l+h)
    (hq : q = 3*a+l) (hb : b = l-D)
    (ht : 25*t ≤ 14*l+24) (ht' : 14*l ≤ 25*t) (hv : V = 4*a+l+1)
    (hn : 50*n ≤ 39*M) (hP : 1 ≤ P) (hP' : P ≤ n-M+q-1)
    (hA : M ≤ 2*A) :
    4*P + 5*(b+1)+6*l+t ≤ n ∧
    2*P+t+l ≤ A ∧
    V < n-3*P-(t+l)-(b+1) := by
  repeat' apply And.intro
  all_goals omega

theorem manyLeaves (r k l : Int) (_hr : 7 ≤ r) (hk : 65*r-42 ≤ 6*k)
    (hl : 19*r ≤ 25*l) (hu : l < r) :
    2*(r-l)-2 ≤ l ∧ 2*(3*l-2) < 17*(l+3-2*(r-l)) ∧
    2*l-2+34*(r-l-1) < k+1-l := by omega

theorem spareSlot (M Q B j p b S l D U : Int)
    (hb : b ≤ B) (hb' : b ≤ l) (hm : j+p = Q-B)
    (hj : j = 0 ∨ j+B ≤ S)
    (hU : U = 0 ∨ (b = 0 ∧ U ≤ l))
    (h1 : 2*Q+2*S ≤ M-8*l+5*D-3)
    (h2 : 2*Q+l ≤ M-8*l+5*D-3)
    (h3 : U ≤ B) (h4 : 0 ≤ B) (h5 : 0 ≤ U) :
    4*j+2*(p+1) ≤ M-B-8*l+5*D-1-2*b-U := by omega

theorem residualTriple (M A Q S used u v w : Int)
    (h : 2*Q+4*S < M) (hA : M ≤ 2*A) (hu : A ≤ u+used)
    (hv : A ≤ v+used) (hw : A ≤ w+used) (hc : used ≤ Q+S) :
    M-Q-used < u+v+w := by omega

theorem chainBudget (Q B j p b S l D U K : Int)
    (hb : b ≤ B) (hpay : b+U ≤ B) (hm : j+p = Q-B) (hj : j ≤ S)
    (hK : K ≤ 2*l-D+U+1) :
    b+2*j+p ≤ Q+S ∧ b+2*j+p+K ≤ Q+S+2*l-D+1 := by omega

theorem rotation (r k l D h M a q S b eta F Z : Int)
    (_hr : 7 ≤ r) (hk : 65*r-42 ≤ 6*k)
    (hl : 25*l ≤ 19*r) (_hd : 2 ≤ D) (hdl : D ≤ l)
    (hh : D ≤ 2*h) (hh' : 2*h ≤ D+1)
    (hm : M = k+1-l) (ha : a = r-l+h-2)
    (hq : q = 3*a+l) (hs : S = a+h) (hb : b = l-D)
    (he : 1 ≤ eta) (hf : M-2*(q-eta)-S-l-2*b-3 ≤ F)
    (hz : Z = F-2*a-l-2) (hfail : F ≤ 4*a+l+1) :
    6*Z ≥ 11*r-6*l+18*b+12*eta+12 ∧
    12*eta ≤ r ∧ 2*(M-q+eta) ≤ 16*r-l ∧
    2*a+3 ≤ 2*r-l-b ∧ 2*a+D ≤ 2*r-3 ∧ Z > 0 := by
  subst S q b a M Z
  omega

end Loebl.HE13
/- Loebl HE13. Rafael Jerônimo de Lima e Silva with Codex.
   Positive quadratic margin in the rotation argument. -/
namespace Loebl.HE13

theorem quadratic (r l z : Int) (hr : 0 < r) (hl : 25*l ≤ 19*r)
    (hz : 12*z ≤ r) :
    18*(2*r-l)*l + 36*(2*r-l)*z + 18*z*(16*r-l) + 36*r*(2*r-l) <
    (11*r-6*l+12*z)*(11*r+12*z) := by
  let u := 19*r-25*l
  let v := r-12*z
  have hu : 0 ≤ u := by omega
  have hv : 0 ≤ v := by omega
  have eqn : 2500 * ((11*r-6*l+12*z)*(11*r+12*z) -
      (18*(2*r-l)*l + 36*(2*r-l)*z + 18*z*(16*r-l) + 36*r*(2*r-l))) =
      2742*(r*r)+4014*(r*u)+17850*(r*v)+57*(u*u)+2125*(v*v)+
      15*((u-5*v)*(u-5*v)) := by
    dsimp [u,v]
    grind
  have h1 := Int.mul_pos hr hr
  have h2 := Int.mul_nonneg (Int.le_of_lt hr) hu
  have h3 := Int.mul_nonneg (Int.le_of_lt hr) hv
  have h4 := Int.mul_nonneg hu hu
  have h5 := Int.mul_nonneg hv hv
  have h6 : 0 ≤ (u-5*v)*(u-5*v) := by
    rcases Int.le_total 0 (u-5*v) with h|h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  omega

end Loebl.HE13

